module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Trombetti, "A note on the series' of
   ordinal numbers", arXiv:2201.07345v1, https://arxiv.org/abs/2201.07345. Original paper
   copyright (c) 2022 Marco Trombetti, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07345.CountableOrdinals

import Mathlib.SetTheory.Ordinal.Exponential

/-!
# Counterexamples for the Three-Value Remainder Step in Lemma 2.1

This module formalizes genuine-carrier counterexamples for the intermediate remainder assertions
in the proof of Lemma 2.1 (, `main.tex`, lines 179–185) of Marco Trombetti,
*A note on the series' of ordinal numbers* (`arXiv:2201.07345v1`), documented in
`README.md#formalization-notes`:

* At line 179, the involution condition on $\varphi : \omega \cdot 2 \to \omega \cdot 2$ is
  printed as $\varphi \circ \varphi = \varphi$ rather than $\varphi \circ \varphi =
  \mathrm{id}_{\omega \cdot 2}$ (`no_bijection_idempotent_zero_to_omega0`).
* Using the intended involution `lem1Involution` ($\varphi(2n) = \omega + 2n$,
  $\varphi(\omega + 2n) = 2n$, $\varphi(\omega \varepsilon + 2n + 1) = \omega \varepsilon +
  2n + 1$), the claim at lines 181–185 that $\psi(\mathcal{S}_f) \in \{\mu_1, \mu_2, \mu_3\}$ for
  every bijection $f : \omega \cdot 2 \to \omega \cdot 2$ fails on `lem1CounterexampleSeries`
  ($\alpha_{2n} = 1$, $\alpha_{2n+1} = \omega$, $\alpha_{\omega+2n} = \omega^3$,
  $\alpha_{\omega+2n+1} = \omega^2$), where $\{\mu_1, \mu_2, \mu_3\} = \{\omega^2, \omega^4,
  \omega^3\}$ while an explicit bijection $f$ gives $\psi(\mathcal{S}_f) = \omega$
  (`lem1_remainder_notMem_triple`).
* Moreover, $M(\mathcal{S})$ on $\omega \cdot 2$ can be countably infinite
  (`exists_infinite_bijectiveRemainders_omega0_mul_two`). The sharp replacement is
  `countable_bijectiveRemainders_omega0_mul_two`, which preserves Lemma 2.1 verbatim.

## Main declarations

* `Papers.arxiv_2201_07345.no_bijection_idempotent_zero_to_omega0`: no bijection
  $\varphi : \omega \cdot 2 \to \omega \cdot 2$ with $\varphi(0) = \omega$ satisfies
  $\varphi \circ \varphi = \varphi$.
* `Papers.arxiv_2201_07345.lem1Involution`, `Papers.arxiv_2201_07345.lem1Involution_spec`,
  `Papers.arxiv_2201_07345.lem1Mu1`, `Papers.arxiv_2201_07345.lem1Mu2`,
  `Papers.arxiv_2201_07345.lem1Mu3`: the involution $\varphi$ and the three reference remainders
  $\mu_1, \mu_2, \mu_3$ of Lemma 2.1's proof.
* `Papers.arxiv_2201_07345.lem1CounterexampleSeries`,
  `Papers.arxiv_2201_07345.lem1_remainder_notMem_triple`: counterexample to
  $\psi(\mathcal{S}_f) \in \{\mu_1, \mu_2, \mu_3\}$.
* `Papers.arxiv_2201_07345.exists_infinite_bijectiveRemainders_omega0_mul_two`: witness on
  $\omega \cdot 2$ with $M(\mathcal{S})$ countably infinite.

## Source correspondence

* `main.tex` (`arXiv:2201.07345v1`), lines 179–185.

## Formalization Notes

Formalizes Item 1 of `README.md#formalization-notes`.
-/

public noncomputable section

namespace Papers.arxiv_2201_07345

open Function Order Set
open scoped Cardinal Ordinal

universe u

section Lem1RemainderCounterexample

/-- No bijection $\varphi : \omega \cdot 2 \to \omega \cdot 2$ mapping $0 \mapsto \omega$ can
satisfy the literal idempotence print $\varphi \circ \varphi = \varphi$ (`main.tex`, line 179);
the intended condition is the involution law $\varphi \circ \varphi = \mathrm{id}$. -/
theorem no_bijection_idempotent_zero_to_omega0 :
    ¬ ∃ φ : Set.Iio (ω * 2 : Ordinal.{u}) → Set.Iio (ω * 2 : Ordinal.{u}),
      Function.Bijective φ ∧ φ ∘ φ = φ ∧
        φ ⟨(0 : ℕ), Set.mem_Iio.mpr (natCast_lt_omega0_mul_two 0)⟩ =
          ⟨ω + (0 : ℕ), Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two 0)⟩ := by
  rintro ⟨φ, hφ_bij, hφ_idem, hφ0⟩
  let z0 : Set.Iio (ω * 2 : Ordinal.{u}) :=
    ⟨(0 : ℕ), Set.mem_Iio.mpr (natCast_lt_omega0_mul_two 0)⟩
  have hfix : φ (φ z0) = φ z0 := congrFun hφ_idem z0
  have heq : φ z0 = z0 := hφ_bij.injective hfix
  have hval : (φ z0).1 = 0 := by
    rw [heq]
    simp [z0]
  have hω : (φ z0).1 = ω := by
    rw [hφ0]
    simp
  exact Ordinal.omega0_ne_zero (hω.symm.trans hval)

private def lem1RawInvolution : (ℕ ⊕ ℕ) ≃ (ℕ ⊕ ℕ) where
  toFun s := match s with
    | Sum.inl n => if n % 2 = 0 then Sum.inr n else Sum.inl n
    | Sum.inr n => if n % 2 = 0 then Sum.inl n else Sum.inr n
  invFun s := match s with
    | Sum.inl n => if n % 2 = 0 then Sum.inr n else Sum.inl n
    | Sum.inr n => if n % 2 = 0 then Sum.inl n else Sum.inr n
  left_inv s := by
    cases s with
    | inl n => by_cases h : n % 2 = 0 <;> simp [h]
    | inr n => by_cases h : n % 2 = 0 <;> simp [h]
  right_inv s := by
    cases s with
    | inl n => by_cases h : n % 2 = 0 <;> simp [h]
    | inr n => by_cases h : n % 2 = 0 <;> simp [h]

/-- The parity-swapping involution $\varphi : \omega \cdot 2 \to \omega \cdot 2$ in the proof of
Lemma 2.1 (`main.tex`, line 179): $\varphi(2n) = \omega + 2n$, $\varphi(\omega + 2n) = 2n$, and
$\varphi(\omega \varepsilon + 2n + 1) = \omega \varepsilon + 2n + 1$. -/
def lem1Involution : Set.Iio (ω * 2 : Ordinal.{u}) → Set.Iio (ω * 2 : Ordinal.{u}) :=
  natSumNatEquivIioOmega0MulTwo.{u}.symm.trans
    (lem1RawInvolution.trans natSumNatEquivIioOmega0MulTwo.{u})

/-- `lem1Involution` is a bijection satisfying $\varphi \circ \varphi = \mathrm{id}$ and the three
index equations of `main.tex`, line 179. -/
theorem lem1Involution_spec :
    Function.Bijective lem1Involution.{u} ∧
      lem1Involution.{u} ∘ lem1Involution.{u} = id ∧
      (∀ n : ℕ, lem1Involution.{u} ⟨(2 * n : ℕ),
          Set.mem_Iio.mpr (natCast_lt_omega0_mul_two (2 * n))⟩ =
        ⟨ω + (2 * n : ℕ), Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two (2 * n))⟩) ∧
      (∀ n : ℕ, lem1Involution.{u} ⟨(2 * n + 1 : ℕ),
          Set.mem_Iio.mpr (natCast_lt_omega0_mul_two (2 * n + 1))⟩ =
        ⟨(2 * n + 1 : ℕ), Set.mem_Iio.mpr (natCast_lt_omega0_mul_two (2 * n + 1))⟩) ∧
      (∀ n : ℕ, lem1Involution.{u} ⟨ω + (2 * n + 1 : ℕ),
          Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two (2 * n + 1))⟩ =
        ⟨ω + (2 * n + 1 : ℕ), Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two (2 * n + 1))⟩) := by
  let eTwo := natSumNatEquivIioOmega0MulTwo.{u}
  refine ⟨(eTwo.symm.trans (lem1RawInvolution.trans eTwo)).bijective, ?_, ?_, ?_, ?_⟩
  · ext i
    dsimp only [Function.comp_apply, id_eq, lem1Involution, Equiv.trans_apply]
    rw [eTwo.symm_apply_apply]
    have hinv : lem1RawInvolution (lem1RawInvolution (eTwo.symm i)) = eTwo.symm i :=
      lem1RawInvolution.left_inv (eTwo.symm i)
    rw [hinv, eTwo.apply_symm_apply]
  · intro n
    have hinl : eTwo.symm ⟨(2 * n : ℕ), Set.mem_Iio.mpr (natCast_lt_omega0_mul_two (2 * n))⟩ =
        Sum.inl (2 * n) := by
      rw [← natSumNatEquivIioOmega0MulTwo_inl (2 * n), eTwo.symm_apply_apply]
    have heven : (2 * n) % 2 = 0 := by omega
    dsimp only [lem1Involution, Equiv.trans_apply]
    rw [hinl]
    simp [lem1RawInvolution, heven]
  · intro n
    have hinl : eTwo.symm ⟨(2 * n + 1 : ℕ),
        Set.mem_Iio.mpr (natCast_lt_omega0_mul_two (2 * n + 1))⟩ = Sum.inl (2 * n + 1) := by
      rw [← natSumNatEquivIioOmega0MulTwo_inl (2 * n + 1), eTwo.symm_apply_apply]
    dsimp only [lem1Involution, Equiv.trans_apply]
    rw [hinl]
    simp [lem1RawInvolution]
  · intro n
    have hinr : eTwo.symm ⟨ω + (2 * n + 1 : ℕ),
        Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two (2 * n + 1))⟩ = Sum.inr (2 * n + 1) := by
      rw [← natSumNatEquivIioOmega0MulTwo_inr (2 * n + 1), eTwo.symm_apply_apply]
    dsimp only [lem1Involution, Equiv.trans_apply]
    rw [hinr]
    simp [lem1RawInvolution]

/-- First-half remainder $\mu_1 = \psi(\mathcal{S}_1)$ in Lemma 2.1 (`main.tex`, line 179). -/
def lem1Mu1 (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) : Ordinal.{u} :=
  seriesRemainder fun i : Set.Iio (ω : Ordinal.{u}) ↦
    S ⟨i.1, Set.mem_Iio.mpr ((Set.mem_Iio.mp i.2).trans_le (Ordinal.mul_two ω ▸ le_self_add))⟩

/-- Second-half remainder $\mu_2 = \psi(\mathcal{S}_2)$ in Lemma 2.1 (`main.tex`, line 179). -/
def lem1Mu2 (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) : Ordinal.{u} :=
  seriesRemainder fun i : Set.Iio (ω : Ordinal.{u}) ↦
    S ⟨ω + i.1, Set.mem_Iio.mpr (by
      rw [Ordinal.mul_two]
      exact (add_lt_add_iff_left ω).mpr (Set.mem_Iio.mp i.2))⟩

/-- Interleaved remainder $\mu_3 = \psi(\mathcal{S}_3)$ in Lemma 2.1 (`main.tex`, line 179). -/
def lem1Mu3 (S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u}) : Ordinal.{u} :=
  seriesRemainder (S ∘ lem1Involution.{u})

private lemma natRemainder_eq_omega0_opow_succ {β : ℕ → Ordinal.{u}} {k : ℕ}
    (hle : ∀ n : ℕ, β n ≤ (ω : Ordinal.{u}) ^ (k : Ordinal.{u}))
    (hcof : ∀ M : ℕ, ∃ n ≥ M, (ω : Ordinal.{u}) ^ (k : Ordinal.{u}) ≤ β n) :
    natRemainder β = (ω : Ordinal.{u}) ^ ((k + 1 : ℕ) : Ordinal.{u}) := by
  have hopow : ((ω : Ordinal.{u}) ^ (k : Ordinal.{u})) * ω =
      (ω : Ordinal.{u}) ^ ((k + 1 : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add, Nat.cast_one, Ordinal.opow_add, Ordinal.opow_one]
  have htail : ∀ m : ℕ, (Ordinal.iSum fun n : ℕ ↦ β (m + n)) =
      (ω : Ordinal.{u}) ^ ((k + 1 : ℕ) : Ordinal.{u}) := by
    intro m
    apply le_antisymm
    · have hP : Ordinal.IsPrincipal (· + ·)
          ((ω : Ordinal.{u}) ^ ((k + 1 : ℕ) : Ordinal.{u})) :=
        Ordinal.isPrincipal_add_omega0_opow _
      refine PaperLib.Ordinal.iSum_nat_le_of_isPrincipal_add hP fun n ↦ ?_
      have hpos : (0 : Ordinal.{u}) < (ω : Ordinal.{u}) ^ (k : Ordinal.{u}) :=
        Ordinal.opow_pos _ Ordinal.omega0_pos
      have hlt : (ω : Ordinal.{u}) ^ (k : Ordinal.{u}) <
          (ω : Ordinal.{u}) ^ ((k + 1 : ℕ) : Ordinal.{u}) := by
        rw [← hopow]
        have hm := (Ordinal.isNormal_mul_right hpos).strictMono Ordinal.one_lt_omega0
        rwa [mul_one] at hm
      exact (hle (m + n)).trans_lt hlt
    · rw [← hopow]
      refine PaperLib.Ordinal.mul_omega0_le_iSum_nat fun M ↦ ?_
      obtain ⟨j, hjge, hj⟩ := hcof (m + M)
      refine ⟨j - m, by omega, ?_⟩
      have hadd : m + (j - m) = j := by omega
      rwa [hadd]
  obtain ⟨m₀, hm₀⟩ := exists_tail_eq_natRemainder β
  exact hm₀.symm.trans (htail m₀)

private lemma ord_natCast_lt {a b : ℕ} (h : a < b) : (a : Ordinal.{u}) < (b : Ordinal.{u}) :=
  Nat.cast_lt.mpr h

/-- Explicit $\omega \cdot 2$-series $\mathcal{S}$ refuting $\psi(\mathcal{S}_f) \in
\{\mu_1, \mu_2, \mu_3\}$ (`main.tex`, lines 181–185):
$\alpha_{2n} = 1$, $\alpha_{2n+1} = \omega$, $\alpha_{\omega+2n} = \omega^3$,
$\alpha_{\omega+2n+1} = \omega^2$. -/
def lem1CounterexampleSeries : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u} :=
  fun i ↦ match natSumNatEquivIioOmega0MulTwo.{u}.symm i with
    | Sum.inl n => if n % 2 = 0 then 1 else ω
    | Sum.inr n => if n % 2 = 0 then ω ^ (3 : Ordinal.{u}) else ω ^ (2 : Ordinal.{u})

/-- Counterexample to the three-value remainder claim in the proof of Lemma 2.1 (`main.tex`,
lines 181–185): for `lem1CounterexampleSeries`, we have $\mu_1 = \omega^2$, $\mu_2 = \omega^4$,
and $\mu_3 = \omega^3$, while an explicit bijection $f : \omega \cdot 2 \to \omega \cdot 2$
satisfies $\psi(\mathcal{S}_f) = \omega \notin \{\mu_1, \mu_2, \mu_3\}$. -/
theorem lem1_remainder_notMem_triple :
    let S := lem1CounterexampleSeries.{u}
    lem1Mu1 S = (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) ∧
      lem1Mu2 S = (ω : Ordinal.{u}) ^ (4 : Ordinal.{u}) ∧
      lem1Mu3 S = (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) ∧
      ∃ f : Set.Iio (ω * 2 : Ordinal.{u}) → Set.Iio (ω * 2 : Ordinal.{u}),
        Function.Bijective f ∧
          seriesRemainder (S ∘ f) = ω ∧
          seriesRemainder (S ∘ f) ∉ ({lem1Mu1 S, lem1Mu2 S, lem1Mu3 S} : Set Ordinal.{u}) := by
  intro S
  let eTwo := natSumNatEquivIioOmega0MulTwo.{u}
  have hpow_mono := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
  have h01 : (1 : Ordinal.{u}) ≤ ω := Ordinal.one_lt_omega0.le
  have hmu1 : lem1Mu1 S = (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
    rw [lem1Mu1, seriesRemainder_omega0_eq]
    have hβ : (fun n : ℕ ↦ S ⟨n, Set.mem_Iio.mpr ((Ordinal.natCast_lt_omega0 n).trans_le
        (Ordinal.mul_two ω ▸ le_self_add))⟩) =
        fun n : ℕ ↦ if n % 2 = 0 then (1 : Ordinal.{u}) else ω := by
      ext n
      rw [← natSumNatEquivIioOmega0MulTwo_inl n]
      dsimp only [S, lem1CounterexampleSeries]
      rw [Equiv.symm_apply_apply]
    rw [hβ]
    have heval := natRemainder_eq_omega0_opow_succ (k := 1)
      (β := fun n : ℕ ↦ if n % 2 = 0 then (1 : Ordinal.{u}) else ω)
      (fun n ↦ by
        simp only [Nat.cast_one, Ordinal.opow_one]
        split_ifs
        · exact h01
        · exact le_rfl)
      (fun M ↦ ⟨2 * M + 1, by omega, by simp⟩)
    exact heval
  have hmu2 : lem1Mu2 S = (ω : Ordinal.{u}) ^ (4 : Ordinal.{u}) := by
    rw [lem1Mu2, seriesRemainder_omega0_eq]
    have hβ : (fun n : ℕ ↦ S ⟨ω + n, Set.mem_Iio.mpr (by
        rw [Ordinal.mul_two]
        exact (add_lt_add_iff_left ω).mpr (Ordinal.natCast_lt_omega0 n))⟩) =
        fun n : ℕ ↦ if n % 2 = 0 then (ω : Ordinal.{u}) ^ (3 : Ordinal.{u})
          else (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
      ext n
      have hsub : (⟨ω + n, Set.mem_Iio.mpr (by
          rw [Ordinal.mul_two]
          exact (add_lt_add_iff_left ω).mpr (Ordinal.natCast_lt_omega0 n))⟩ :
          Set.Iio (ω * 2 : Ordinal.{u})) = eTwo (Sum.inr n) :=
        (natSumNatEquivIioOmega0MulTwo_inr n).symm
      rw [hsub]
      dsimp only [S, lem1CounterexampleSeries, eTwo]
      rw [Equiv.symm_apply_apply]
    rw [hβ]
    have h23 : (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) ≤ (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) :=
      (hpow_mono (ord_natCast_lt (a := 2) (b := 3) (by decide))).le
    have heval := natRemainder_eq_omega0_opow_succ (k := 3)
      (β := fun n : ℕ ↦ if n % 2 = 0 then (ω : Ordinal.{u}) ^ (3 : Ordinal.{u})
        else (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}))
      (fun n ↦ by
        have hc3 : ((3 : ℕ) : Ordinal.{u}) = 3 := rfl
        rw [hc3]
        split_ifs
        · exact le_rfl
        · exact h23)
      (fun M ↦ ⟨2 * M, by omega, by
        have heven : (2 * M) % 2 = 0 := by omega
        simp [heven]⟩)
    have hc4 : ((3 + 1 : ℕ) : Ordinal.{u}) = 4 := rfl
    rwa [hc4] at heval
  have hmu3 : lem1Mu3 S = (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) := by
    rw [lem1Mu3, seriesRemainder_omega0_mul_two_eq]
    have hβ : (fun n : ℕ ↦
        (S ∘ lem1Involution.{u}) ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩) =
        fun n : ℕ ↦ if n % 2 = 0 then (1 : Ordinal.{u})
          else (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
      ext n
      have hinr : eTwo.symm ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩ =
          Sum.inr n := by
        rw [← natSumNatEquivIioOmega0MulTwo_inr n, eTwo.symm_apply_apply]
      dsimp only [Function.comp_apply, lem1Involution, Equiv.trans_apply]
      rw [hinr]
      by_cases he : n % 2 = 0
      · dsimp only [lem1RawInvolution, Equiv.coe_fn_mk]
        simp only [he, ↓reduceIte]
        dsimp only [S, lem1CounterexampleSeries]
        rw [Equiv.symm_apply_apply]
        simp [he]
      · dsimp only [lem1RawInvolution, Equiv.coe_fn_mk]
        simp only [he, ↓reduceIte]
        dsimp only [S, lem1CounterexampleSeries]
        rw [Equiv.symm_apply_apply]
        simp [he]
    rw [hβ]
    have h02 : (1 : Ordinal.{u}) ≤ (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) := by
      rw [← Ordinal.opow_zero ω]
      exact (hpow_mono (ord_natCast_lt (a := 0) (b := 2) (by decide))).le
    have heval := natRemainder_eq_omega0_opow_succ (k := 2)
      (β := fun n : ℕ ↦ if n % 2 = 0 then (1 : Ordinal.{u})
        else (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}))
      (fun n ↦ by
        have hc2 : ((2 : ℕ) : Ordinal.{u}) = 2 := rfl
        rw [hc2]
        split_ifs
        · exact h02
        · exact le_rfl)
      (fun M ↦ ⟨2 * M + 1, by omega, by simp⟩)
    have hc3 : ((2 + 1 : ℕ) : Ordinal.{u}) = 3 := rfl
    rwa [hc3] at heval
  let fRaw : (ℕ ⊕ ℕ) ≃ (ℕ ⊕ ℕ) :=
    { toFun := fun s ↦ match s with
        | Sum.inr n => Sum.inl (2 * n)
        | Sum.inl k => if k % 2 = 0 then Sum.inl (k + 1) else Sum.inr (k / 2)
      invFun := fun t ↦ match t with
        | Sum.inl j => if j % 2 = 0 then Sum.inr (j / 2) else Sum.inl (j - 1)
        | Sum.inr n => Sum.inl (2 * n + 1)
      left_inv := fun s ↦ by
        cases s with
        | inr n =>
          have he : (2 * n) % 2 = 0 := by omega
          have hd : (2 * n) / 2 = n := by omega
          simp [he, hd]
        | inl k =>
          by_cases hk : k % 2 = 0
          · have ho : (k + 1) % 2 ≠ 0 := by omega
            simp [hk, ho]
          · have ho : (2 * (k / 2) + 1) = k := by omega
            simp [hk, ho]
      right_inv := fun t ↦ by
        cases t with
        | inl j =>
          by_cases hj : j % 2 = 0
          · have he : 2 * (j / 2) = j := by omega
            simp [hj, he]
          · have he : (j - 1) % 2 = 0 := by omega
            have hadd : j - 1 + 1 = j := by omega
            simp [hj, he, hadd]
        | inr n =>
          have hd : (2 * n + 1) / 2 = n := by omega
          simp [hd] }
  let f : Set.Iio (ω * 2 : Ordinal.{u}) ≃ Set.Iio (ω * 2 : Ordinal.{u}) :=
    eTwo.symm.trans (fRaw.trans eTwo)
  have hf_rem : seriesRemainder (S ∘ f) = ω := by
    rw [seriesRemainder_omega0_mul_two_eq]
    have hβ : (fun n : ℕ ↦
        (S ∘ f) ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩) =
        fun _ : ℕ ↦ (1 : Ordinal.{u}) := by
      ext n
      have hinr : eTwo.symm ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩ =
          Sum.inr n := by
        rw [← natSumNatEquivIioOmega0MulTwo_inr n, eTwo.symm_apply_apply]
      have he : (2 * n) % 2 = 0 := by omega
      dsimp only [Function.comp_apply, f, Equiv.trans_apply]
      rw [hinr]
      dsimp only [fRaw, Equiv.coe_fn_mk, S, lem1CounterexampleSeries, eTwo]
      rw [Equiv.symm_apply_apply]
      simp [he]
    rw [hβ]
    have heval := natRemainder_eq_omega0_opow_succ (k := 0)
      (β := fun _ : ℕ ↦ (1 : Ordinal.{u}))
      (fun _ ↦ by simp)
      (fun M ↦ ⟨M, le_rfl, by simp⟩)
    simpa using heval
  refine ⟨hmu1, hmu2, hmu3, f, f.bijective, hf_rem, ?_⟩
  rw [hf_rem, hmu1, hmu2, hmu3]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨?_, ?_, ?_⟩
  · have h12 : (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) < (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) :=
      hpow_mono (by exact_mod_cast (by decide : (1 : ℕ) < 2))
    rw [Ordinal.opow_one] at h12
    exact ne_of_lt h12
  · have h14 : (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) < (ω : Ordinal.{u}) ^ (4 : Ordinal.{u}) :=
      hpow_mono (by exact_mod_cast (by decide : (1 : ℕ) < 4))
    rw [Ordinal.opow_one] at h14
    exact ne_of_lt h14
  · have h13 : (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) < (ω : Ordinal.{u}) ^ (3 : Ordinal.{u}) :=
      hpow_mono (by exact_mod_cast (by decide : (1 : ℕ) < 3))
    rw [Ordinal.opow_one] at h13
    exact ne_of_lt h13

/-- Stronger counterexample for Lemma 2.1's proof: on $\lambda = \omega \cdot 2$, the set
$M(\mathcal{S})$ of bijective remainders need not even be finite — there exists $\mathcal{S}$ on
$\omega \cdot 2$ with $M(\mathcal{S})$ countably infinite. -/
theorem exists_infinite_bijectiveRemainders_omega0_mul_two :
    ∃ S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u},
      (bijectiveRemainders S).Infinite := by
  have hpairCard : #(ℕ × ℕ) = #ℕ := by simp
  obtain ⟨ePair⟩ : Nonempty ((ℕ × ℕ) ≃ ℕ) := Cardinal.eq.mp hpairCard
  let eTwo := natSumNatEquivIioOmega0MulTwo.{u}
  let S : Set.Iio (ω * 2 : Ordinal.{u}) → Ordinal.{u} := fun i ↦
    match eTwo.symm i with
    | Sum.inl k => (ω : Ordinal.{u}) ^ ((ePair.symm k).1 : Ordinal.{u})
    | Sum.inr _ => 0
  refine ⟨S, ?_⟩
  have hpow_mono := (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
  have hinj : Function.Injective
      (fun p : ℕ ↦ (ω : Ordinal.{u}) ^ ((p + 1 : ℕ) : Ordinal.{u})) := by
    intro p₁ p₂ h
    have hstrict : StrictMono
        (fun p : ℕ ↦ (ω : Ordinal.{u}) ^ ((p + 1 : ℕ) : Ordinal.{u})) :=
      fun a b hab ↦ hpow_mono (Nat.cast_lt.mpr (Nat.add_lt_add_right hab 1))
    exact hstrict.injective h
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨p, rfl⟩
  let K : Set (ℕ ⊕ ℕ) := (Set.range fun n : ℕ ↦ (Sum.inl (ePair (p, n)) : ℕ ⊕ ℕ))ᶜ
  have hK_inf : K.Infinite := by
    let ι : ℕ → ℕ ⊕ ℕ := Sum.inr
    refine (Set.infinite_range_of_injective Sum.inr_injective).mono ?_
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    cases hm
  have _ : Infinite K := hK_inf.to_subtype
  have _ : Countable K := inferInstance
  have hK_card : #K = ℵ₀ := le_antisymm Cardinal.mk_le_aleph0 (Cardinal.aleph0_le_mk K)
  obtain ⟨eK⟩ : Nonempty (ℕ ≃ K) := Cardinal.eq.mp (by rw [Cardinal.mk_nat, hK_card])
  let g₀ : (ℕ ⊕ ℕ) ≃ (ℕ ⊕ ℕ) :=
    { toFun := Sum.elim (fun n ↦ (eK n).1) (fun n ↦ Sum.inl (ePair (p, n)))
      invFun := fun s ↦
        by
          classical
          exact if hs : s ∈ Set.range (fun n : ℕ ↦ (Sum.inl (ePair (p, n)) : ℕ ⊕ ℕ))
            then Sum.inr hs.choose else Sum.inl (eK.symm ⟨s, hs⟩)
      left_inv := fun s ↦ by
        classical
        cases s with
        | inl n =>
          have hnot : (eK n).1 ∉ Set.range (fun m : ℕ ↦ (Sum.inl (ePair (p, m)) : ℕ ⊕ ℕ)) :=
            (eK n).2
          simp [hnot]
        | inr n =>
          have hmem : (Sum.inl (ePair (p, n)) : ℕ ⊕ ℕ) ∈
              Set.range (fun m : ℕ ↦ (Sum.inl (ePair (p, m)) : ℕ ⊕ ℕ)) := ⟨n, rfl⟩
          simp only [Sum.elim_inr, hmem, ↓reduceDIte]
          have h1 := Sum.inl.inj hmem.choose_spec
          have h2 := ePair.injective h1
          exact congrArg Sum.inr (congrArg Prod.snd h2)
      right_inv := fun s ↦ by
        classical
        by_cases hs : s ∈ Set.range (fun m : ℕ ↦ (Sum.inl (ePair (p, m)) : ℕ ⊕ ℕ))
        · simp only [hs, ↓reduceDIte, Sum.elim_inr]
          exact hs.choose_spec
        · simp [hs] }
  let f : Set.Iio (ω * 2 : Ordinal.{u}) ≃ Set.Iio (ω * 2 : Ordinal.{u}) :=
    eTwo.symm.trans (g₀.trans eTwo)
  rw [mem_bijectiveRemainders_iff]
  refine ⟨f, f.bijective, ?_⟩
  rw [seriesRemainder_omega0_mul_two_eq]
  have hβ : (fun n : ℕ ↦
      (S ∘ f) ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩) =
      fun _ : ℕ ↦ (ω : Ordinal.{u}) ^ (p : Ordinal.{u}) := by
    ext n
    have hinr : eTwo.symm ⟨ω + n, Set.mem_Iio.mpr (add_natCast_lt_omega0_mul_two n)⟩ =
        Sum.inr n := by
      rw [← natSumNatEquivIioOmega0MulTwo_inr n, eTwo.symm_apply_apply]
    dsimp only [Function.comp_apply, f, Equiv.trans_apply]
    rw [hinr]
    dsimp only [g₀, Equiv.coe_fn_mk, Sum.elim_inr, S]
    rw [eTwo.symm_apply_apply]
    dsimp only
    rw [ePair.symm_apply_apply]
  rw [hβ]
  exact (natRemainder_eq_omega0_opow_succ (k := p)
    (fun _ ↦ le_rfl) (fun M ↦ ⟨M, le_rfl, le_rfl⟩)).symm

end Lem1RemainderCounterexample

end Papers.arxiv_2201_07345
