module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.ZeroStructure

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Global Ordinal Enumeration of Purely Imaginary-Order Bessel $\nu$-Zeros

Global strictly increasing order-isomorphism enumeration of all positive real $\nu$-zeros of
$L_{i\nu}(x)$, $K_{i\nu}(x)$, $F_{i\nu}(x)$, and $G_{i\nu}(x)$ for every fixed $x > 0$ in
R. B. Paris, *On the $\nu$-zeros of the Bessel functions of purely imaginary order*
(`arXiv:2204.09306v1`):

1. **Nonvanishing of $K_0(x)$**: for every $x > 0$, `Real.besselKImag 0 x = Real.besselK 0 x > 0`,
   so $\nu = 0$ is never a zero of $K_{i\nu}(x)$ and the full real zero set splits cleanly into
   the positive zeros and their negatives.
2. **Unique ordinal enumeration**: for each of $L_{i\nu}(x)$, $K_{i\nu}(x)$, $F_{i\nu}(x)$, and
   $G_{i\nu}(x)$, the set of all positive $\nu$-zeros admits a unique order isomorphism
   `e : ℕ ≃o {ν : ℝ | 0 < ν ∧ f ν = 0}`.
3. **Asymptotic tail alignment and exact ordinal leading law**: after a fixed index shift
   `K₀, N₁ : ℕ`, `e (K₀ + j)` coincides identically with the exhaustive asymptotic branch sequence
   from `ZeroStructure.lean`, inheriting branch uniqueness, simplicity (`deriv ≠ 0`), parity
   symmetry, three-term Lambert $W$ asymptotic bounds (`zeroAsympApprox3`), $o(m_\pm^{-5})$
   remainder decay, and the unshifted ordinal leading asymptotic
   `(e n : ℝ) / (n * π / log n) → 1`.

## Main declarations

* `Papers.arxiv_2204_09306.besselKImag_zero_ne_zero`: nonvanishing of `Real.besselKImag 0 x`
  for `x > 0`.
* `Papers.arxiv_2204_09306.besselLImag_pos_zeros_orderIso`: unique order isomorphism enumerating
  all positive $\nu$-zeros of $L_{i\nu}(x)$, with shifted alignment to  and unshifted
  leading asymptotic.
* `Papers.arxiv_2204_09306.besselKImag_pos_zeros_orderIso`: unique order isomorphism enumerating
  all positive $\nu$-zeros of `Real.besselKImag · x`, full real zero-set decomposition
  `range e ∪ range (-e)`, shifted alignment to , and unshifted leading asymptotic.
* `Papers.arxiv_2204_09306.besselFImag_pos_zeros_orderIso`: unique order isomorphism enumerating
  all positive $\nu$-zeros of $F_{i\nu}(x)$, with shifted alignment to  and unshifted
  leading asymptotic.
* `Papers.arxiv_2204_09306.besselGImag_pos_zeros_orderIso`: unique order isomorphism enumerating
  all positive $\nu$-zeros of $G_{i\nu}(x)$, with shifted alignment to  and unshifted
  leading asymptotic.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Abstract (line 47) and Section 1 (lines 96–99): infinite strictly increasing real $\nu$-zero
    enumerations, symmetry $\pm \nu_n$, and leading asymptotic $\nu_n \sim \pi n / \log n$.
  - Section 2.1 and Section 3: `besselLImag_pos_zeros_orderIso`, `besselKImag_pos_zeros_orderIso`,
    `besselFImag_pos_zeros_orderIso`, `besselGImag_pos_zeros_orderIso`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Abstract order-isomorphism enumeration and asymptotic shift helpers -/

private lemma orderIso_nat_unique {α : Type*} [Preorder α] (e₁ e₂ : ℕ ≃o α) : e₁ = e₂ := by
  have h : ∀ n : ℕ, e₂.symm (e₁ n) = n := by
    let f : ℕ ≃o ℕ := e₁.trans e₂.symm
    have hge : ∀ n : ℕ, n ≤ f n := f.strictMono.id_le
    have hle : ∀ n : ℕ, f n ≤ n := fun n ↦ by
      have h1 := f.symm.strictMono.id_le (f n)
      simpa using h1
    exact fun n ↦ le_antisymm (hle n) (hge n)
  ext n
  simpa using congrArg e₂ (h n)

private lemma exists_least_of_finite_Icc {S U : Set ℝ}
    (hpos : ∀ t ∈ S, 0 < t) (hfin : ∀ R : ℝ, (S ∩ Icc 0 R).Finite)
    (hUS : U ⊆ S) (hne : U.Nonempty) :
    ∃ m ∈ U, ∀ u ∈ U, m ≤ u := by
  obtain ⟨u₀, hu₀⟩ := hne
  have hfinU : (U ∩ Icc 0 u₀).Finite :=
    (hfin u₀).subset fun t ht ↦ ⟨hUS ht.1, ht.2⟩
  let F : Finset ℝ := hfinU.toFinset
  have hFne : F.Nonempty := ⟨u₀, hfinU.mem_toFinset.mpr ⟨hu₀, (hpos u₀ (hUS hu₀)).le, le_rfl⟩⟩
  refine ⟨F.min' hFne, ?_, fun u hu ↦ ?_⟩
  · exact (hfinU.mem_toFinset.mp (F.min'_mem hFne)).1
  · by_cases hle : u ≤ u₀
    · exact F.min'_le u (hfinU.mem_toFinset.mpr ⟨hu, (hpos u (hUS hu)).le, hle⟩)
    · have hm_le : F.min' hFne ≤ u₀ :=
        (hfinU.mem_toFinset.mp (F.min'_mem hFne)).2.2
      exact hm_le.trans (le_of_not_ge hle)

private lemma exists_orderIso_pos_set {S : Set ℝ}
    (hpos : ∀ t ∈ S, 0 < t) (hinf : S.Infinite) (hfin : ∀ R : ℝ, (S ∩ Icc 0 R).Finite) :
    ∃ e : ℕ ≃o S, ∀ e' : ℕ ≃o S, e' = e := by
  have hfin_lt : ∀ a : S, {t ∈ S | t < (a : ℝ)}.Finite := fun a ↦
    (hfin (a : ℝ)).subset fun t ht ↦ ⟨ht.1, (hpos t ht.1).le, ht.2.le⟩
  let rank : S → ℕ := fun a ↦ (hfin_lt a).toFinset.card
  have hstrict : StrictMono rank := by
    intro a b hab
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(a : ℝ), (hfin_lt b).mem_toFinset.mpr ⟨a.2, hab⟩, ?_⟩
      simp [Set.Finite.mem_toFinset]
    · intro t ht
      rw [Set.Finite.mem_toFinset] at ht ⊢
      exact ⟨ht.1, lt_trans ht.2 hab⟩
  have hsurj : Function.Surjective rank := by
    intro n
    let U : Set ℝ := {t : ℝ | ∃ ht : t ∈ S, n ≤ rank ⟨t, ht⟩}
    have hUS : U ⊆ S := fun _ ⟨ht, _⟩ ↦ ht
    have hUne : U.Nonempty := by
      have hS_inf : Infinite S := hinf.to_subtype
      have hrange_inf : (Set.range rank).Infinite :=
        Set.infinite_range_of_injective hstrict.injective
      obtain ⟨k, ⟨a, rfl⟩, hk⟩ := hrange_inf.exists_notMem_finset (Finset.range n)
      rw [Finset.mem_range, not_lt] at hk
      exact ⟨(a : ℝ), a.2, hk⟩
    obtain ⟨m, ⟨hmS, hmn⟩, hmin⟩ := exists_least_of_finite_Icc hpos hfin hUS hUne
    refine ⟨⟨m, hmS⟩, le_antisymm ?_ hmn⟩
    classical
    let g : ℝ → ℕ := fun t ↦ if ht : t ∈ S then rank ⟨t, ht⟩ else 0
    have hmaps : Set.MapsTo g ((hfin_lt ⟨m, hmS⟩).toFinset : Set ℝ) (Finset.range n : Set ℕ) := by
      intro t ht
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ht
      simp only [Finset.mem_coe, Finset.mem_range, g, ht.1, ↓reduceDIte]
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (hmin t ⟨ht.1, hge⟩) ht.2
    have hinj : Set.InjOn g ((hfin_lt ⟨m, hmS⟩).toFinset : Set ℝ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ht₁ ht₂
      simp only [g, ht₁.1, ht₂.1, ↓reduceDIte] at heq
      exact congrArg Subtype.val (hstrict.injective heq)
    simpa [rank] using Finset.card_le_card_of_injOn g hmaps hinj
  let e : ℕ ≃o S := (StrictMono.orderIsoOfSurjective rank hstrict hsurj).symm
  exact ⟨e, fun e' ↦ orderIso_nat_unique e' e⟩

private lemma tendsto_add_left_atTop_nat (a : ℕ) :
    Tendsto (fun j : ℕ ↦ a + j) atTop atTop := by
  simpa [Nat.add_comm] using tendsto_add_atTop_nat a

private lemma tendsto_nat_mul_pi_div_log_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.pi / Real.log (n : ℝ)) atTop atTop := by
  have hsqrt : Tendsto (fun n : ℕ ↦ (Real.pi / 2) * Real.sqrt (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos Real.pi_pos)
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hsqrt
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
      rw [Real.log_pow]
      norm_num
    have h2 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hsq_pos
    linarith
  have hdiv : (n : ℝ) * Real.pi / (2 * Real.sqrt (n : ℝ)) ≤
      (n : ℝ) * Real.pi / Real.log (n : ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg hn_pos.le Real.pi_pos.le) hlog_pos hlog_le
  have heq : (Real.pi / 2) * Real.sqrt (n : ℝ) = (n : ℝ) * Real.pi / (2 * Real.sqrt (n : ℝ)) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    field_simp [hsq_pos.ne']
    nlinarith [hsq]
  rwa [heq]

private lemma tendsto_atTop_of_div_pi_mul_div_log {ν : ℕ → ℝ}
    (hpi : Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1)) :
    Tendsto ν atTop atTop := by
  have hhalf : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((n : ℝ) * Real.pi / Real.log (n : ℝ)))
      atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_nat_mul_pi_div_log_atTop
  refine tendsto_atTop_mono' atTop ?_ hhalf
  have hge : ∀ᶠ n : ℕ in atTop,
      (1 / 2 : ℝ) ≤ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ)) := by
    filter_upwards [hpi.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn
    exact le_of_lt hn
  have hgpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) * Real.pi / Real.log (n : ℝ) :=
    tendsto_nat_mul_pi_div_log_atTop.eventually_gt_atTop 0
  filter_upwards [hge, hgpos] with n hn hpos
  exact (le_div_iff₀ hpos).mp hn

private lemma exists_shift_orderIso_eq_tail {S : Set ℝ} (e : ℕ ≃o S)
    {N₀ : ℕ} {R_exh : ℝ} {ν : ℕ → ℝ}
    (hmem : ∀ n : ℕ, N₀ ≤ n → ν n ∈ S)
    (hmono : StrictMono (fun k : ℕ ↦ ν (N₀ + k)))
    (htend : Tendsto ν atTop atTop)
    (hexh : ∀ t ∈ S, R_exh ≤ t → ∃ n : ℕ, N₀ ≤ n ∧ t = ν n) :
    ∃ K₀ N₁ : ℕ, N₀ ≤ N₁ ∧ ∀ j : ℕ, (e (K₀ + j) : ℝ) = ν (N₁ + j) := by
  obtain ⟨k₁, hk₁⟩ :=
    ((htend.comp (tendsto_add_left_atTop_nat N₀)).eventually_ge_atTop R_exh).exists
  let N₁ : ℕ := N₀ + k₁
  have hN₀N₁ : N₀ ≤ N₁ := Nat.le_add_right N₀ k₁
  have hR_le : R_exh ≤ ν N₁ := hk₁
  let K₀ : ℕ := e.symm ⟨ν N₁, hmem N₁ hN₀N₁⟩
  refine ⟨K₀, N₁, hN₀N₁, ?_⟩
  intro j
  induction j with
  | zero =>
    simp [K₀]
  | succ j ih =>
    have hlt_step : ν (N₁ + j) < ν (N₁ + (j + 1)) := by
      have := hmono (show k₁ + j < k₁ + (j + 1) by omega)
      simpa [N₁, Nat.add_assoc] using this
    let a : S := e (K₀ + (j + 1))
    let b : S := ⟨ν (N₁ + (j + 1)), hmem (N₁ + (j + 1)) (by omega)⟩
    have hab : (a : ℝ) ≤ (b : ℝ) := by
      have hlt_sub : e (K₀ + j) < b := by
        change (e (K₀ + j) : ℝ) < (b : ℝ)
        rwa [ih]
      have hidx : K₀ + j < e.symm b := by
        simpa using e.symm.strictMono hlt_sub
      have hle_idx : K₀ + (j + 1) ≤ e.symm b := by omega
      have hle_sub : a ≤ b := by
        simpa [a] using e.monotone hle_idx
      exact hle_sub
    have hba : (b : ℝ) ≤ (a : ℝ) := by
      have hlt_a : ν (N₁ + j) < (a : ℝ) := by
        have h1 : (e (K₀ + j) : ℝ) < (a : ℝ) :=
          e.strictMono (show K₀ + j < K₀ + (j + 1) by omega)
        rwa [ih] at h1
      have hN₁_le : ν N₁ ≤ ν (N₁ + j) := by
        have := hmono.monotone (show k₁ ≤ k₁ + j by omega)
        simpa [N₁, Nat.add_assoc] using this
      obtain ⟨n, hn, ha_eq⟩ := hexh (a : ℝ) a.2 (hR_le.trans (hN₁_le.trans hlt_a.le))
      have hidx_lt : k₁ + j < n - N₀ := by
        by_contra hle
        push Not at hle
        have hle_val : ν n ≤ ν (N₁ + j) := by
          have := hmono.monotone hle
          rwa [Nat.add_sub_cancel' hn, ← Nat.add_assoc] at this
        linarith
      have hle_val : ν (N₁ + (j + 1)) ≤ ν n := by
        have := hmono.monotone (show k₁ + (j + 1) ≤ n - N₀ by omega)
        rwa [Nat.add_sub_cancel' hn, ← Nat.add_assoc] at this
      simpa [b, ha_eq] using hle_val
    exact le_antisymm hab hba

private lemma tendsto_add_div_add_nat (a b : ℕ) :
    Tendsto (fun j : ℕ ↦ ((a + j : ℕ) : ℝ) / ((b + j : ℕ) : ℝ)) atTop (𝓝 1) := by
  have ha : Tendsto (fun j : ℕ ↦ (a : ℝ) / (j : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  have hb : Tendsto (fun j : ℕ ↦ (b : ℝ) / (j : ℝ) + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add tendsto_const_nhds
  have hdiv : Tendsto (fun j : ℕ ↦ ((a : ℝ) / (j : ℝ) + 1) / ((b : ℝ) / (j : ℝ) + 1))
      atTop (𝓝 ((0 + 1) / (0 + 1))) := ha.div hb (by norm_num)
  rw [zero_add, div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj_ne : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
  push_cast
  field_simp [hj_ne]

private lemma tendsto_log_add_div_log_add_nat (a b : ℕ) :
    Tendsto (fun j : ℕ ↦ Real.log ((a + j : ℕ) : ℝ) / Real.log ((b + j : ℕ) : ℝ))
      atTop (𝓝 1) := by
  have hratio : Tendsto (fun j : ℕ ↦ Real.log (((a + j : ℕ) : ℝ) / ((b + j : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp (tendsto_add_div_add_nat a b)
    rw [Real.log_one] at h
    exact h
  have hlog_b : Tendsto (fun j : ℕ ↦ Real.log ((b + j : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_left_atTop_nat b))
  have hlim : Tendsto
      (fun j : ℕ ↦
        Real.log (((a + j : ℕ) : ℝ) / ((b + j : ℕ) : ℝ)) /
          Real.log ((b + j : ℕ) : ℝ) + 1)
      atTop (𝓝 (0 + 1)) := (hratio.div_atTop hlog_b).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have ha_pos : (0 : ℝ) < ((a + j : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + j by omega)
  have hb_gt1 : (1 : ℝ) < ((b + j : ℕ) : ℝ) := by exact_mod_cast (show 1 < b + j by omega)
  have hb_pos : (0 : ℝ) < ((b + j : ℕ) : ℝ) := by linarith
  have hlog_ne : Real.log ((b + j : ℕ) : ℝ) ≠ 0 := (Real.log_pos hb_gt1).ne'
  rw [Real.log_div ha_pos.ne' hb_pos.ne']
  field_simp [hlog_ne]
  ring

private lemma tendsto_shift_div_pi_mul_div_log {u ν : ℕ → ℝ} {K₀ N₁ : ℕ}
    (heq : ∀ j : ℕ, u (K₀ + j) = ν (N₁ + j))
    (hpi : Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ u n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat K₀]
  have h1 : Tendsto
      (fun j : ℕ ↦ ν (N₁ + j) / (((N₁ + j : ℕ) : ℝ) * Real.pi / Real.log ((N₁ + j : ℕ) : ℝ)))
      atTop (𝓝 1) := hpi.comp (tendsto_add_left_atTop_nat N₁)
  have hprod : Tendsto
      (fun j : ℕ ↦
        (ν (N₁ + j) / (((N₁ + j : ℕ) : ℝ) * Real.pi / Real.log ((N₁ + j : ℕ) : ℝ))) *
          (((N₁ + j : ℕ) : ℝ) / ((K₀ + j : ℕ) : ℝ)) *
          (Real.log ((K₀ + j : ℕ) : ℝ) / Real.log ((N₁ + j : ℕ) : ℝ)))
      atTop (𝓝 (1 * 1 * 1)) :=
    (h1.mul (tendsto_add_div_add_nat N₁ K₀)).mul (tendsto_log_add_div_log_add_nat K₀ N₁)
  rw [one_mul, one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with j hj
  have hN_gt1 : (1 : ℝ) < ((N₁ + j : ℕ) : ℝ) := by exact_mod_cast (show 1 < N₁ + j by omega)
  have hK_gt1 : (1 : ℝ) < ((K₀ + j : ℕ) : ℝ) := by exact_mod_cast (show 1 < K₀ + j by omega)
  have hN_ne : ((N₁ + j : ℕ) : ℝ) ≠ 0 := by linarith
  have hK_ne : ((K₀ + j : ℕ) : ℝ) ≠ 0 := by linarith
  have hlogN_ne : Real.log ((N₁ + j : ℕ) : ℝ) ≠ 0 := (Real.log_pos hN_gt1).ne'
  have hlogK_ne : Real.log ((K₀ + j : ℕ) : ℝ) ≠ 0 := (Real.log_pos hK_gt1).ne'
  rw [show j + K₀ = K₀ + j by omega, heq j]
  field_simp [hN_ne, hK_ne, hlogN_ne, hlogK_ne, Real.pi_pos.ne']

private lemma pos_zeros_orderIso_of_exhaustive {f : ℝ → ℝ}
    (hfin_Icc : ∀ R : ℝ, ({t : ℝ | 0 < t ∧ f t = 0} ∩ Icc 0 R).Finite)
    {N₀ : ℕ} {R_exh : ℝ} {ν : ℕ → ℝ}
    (hmem : ∀ n : ℕ, N₀ ≤ n → 0 < ν n ∧ f (ν n) = 0)
    (hmono : StrictMono (fun k : ℕ ↦ ν (N₀ + k)))
    (hexh : ∀ ν' : ℝ, R_exh ≤ ν' → f ν' = 0 → ∃ n : ℕ, N₀ ≤ n ∧ ν' = ν n)
    (hpi : Tendsto (fun n : ℕ ↦ ν n / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1)) :
    ∃ e : ℕ ≃o {t : ℝ | 0 < t ∧ f t = 0},
      (∀ e' : ℕ ≃o {t : ℝ | 0 < t ∧ f t = 0}, e' = e) ∧
      (∃ K₀ N₁ : ℕ, N₀ ≤ N₁ ∧ ∀ j : ℕ, (e (K₀ + j) : ℝ) = ν (N₁ + j)) ∧
      Tendsto (fun n : ℕ ↦ (e n : ℝ) / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  have hinf : {t : ℝ | 0 < t ∧ f t = 0}.Infinite := by
    refine (Set.infinite_range_of_injective hmono.injective).mono ?_
    rintro _ ⟨k, rfl⟩
    exact hmem (N₀ + k) (Nat.le_add_right N₀ k)
  obtain ⟨e, huniq⟩ := exists_orderIso_pos_set (S := {t : ℝ | 0 < t ∧ f t = 0})
    (fun _ ht ↦ ht.1) hinf hfin_Icc
  obtain ⟨K₀, N₁, hN₀N₁, heq⟩ := exists_shift_orderIso_eq_tail e hmem hmono
    (tendsto_atTop_of_div_pi_mul_div_log hpi) (fun t ht hR ↦ hexh t hR ht.2)
  exact ⟨e, huniq, ⟨K₀, N₁, hN₀N₁, heq⟩, tendsto_shift_div_pi_mul_div_log heq hpi⟩

private lemma branch_tail_transfer {f : ℝ → ℝ} {x C : ℝ} {N₀ K₀ N₁ : ℕ}
    (hN₀N₁ : N₀ ≤ N₁) {e : ℕ ≃o {t : ℝ | 0 < t ∧ f t = 0}} {ν : ℕ → ℝ}
    (heq : ∀ j : ℕ, (e (K₀ + j) : ℝ) = ν (N₁ + j))
    {shift : ℕ → ℝ} {A0 A1 A2 m : ℕ → ℝ}
    (hprop : ∀ n : ℕ, N₀ ≤ n →
      x / 2 < ν n ∧
      |phaseFn (ν n) x - shift n| < Real.pi / 2 ∧
      f (ν n) = 0 ∧
      f (-(ν n)) = 0 ∧
      deriv f (ν n) ≠ 0 ∧
      deriv f (-(ν n)) ≠ 0 ∧
      (∀ ν' : ℝ, x / 2 < ν' → |phaseFn ν' x - shift n| < Real.pi / 2 → f ν' = 0 → ν' = ν n) ∧
      |ν n - zeroAsympApprox3 (A0 n) (A1 n) (A2 n) x (m n)| ≤
        C / (asympBaseXi x (m n) ^ 7 * (1 + Real.log (phaseParam x * asympBaseXi x (m n)))) ∧
      |ν n - zeroAsympApprox3 (A0 n) (A1 n) (A2 n) x (m n)| ≤
        C * (Real.log (phaseParam x * m n)) ^ 6 / m n ^ 7)
    (hpow5 : Tendsto
      (fun n : ℕ ↦ m n ^ 5 * (ν n - zeroAsympApprox3 (A0 n) (A1 n) (A2 n) x (m n)))
      atTop (𝓝 0))
    (hxi : Tendsto
      (fun n : ℕ ↦ ν n / (m n / Real.log (phaseParam x * m n))) atTop (𝓝 1)) :
    (∀ j : ℕ,
      x / 2 < (e (K₀ + j) : ℝ) ∧
      |phaseFn (e (K₀ + j) : ℝ) x - shift (N₁ + j)| < Real.pi / 2 ∧
      f (-(e (K₀ + j) : ℝ)) = 0 ∧
      deriv f (e (K₀ + j) : ℝ) ≠ 0 ∧
      deriv f (-(e (K₀ + j) : ℝ)) ≠ 0 ∧
      (∀ ν' : ℝ, x / 2 < ν' →
        |phaseFn ν' x - shift (N₁ + j)| < Real.pi / 2 →
        f ν' = 0 → ν' = (e (K₀ + j) : ℝ)) ∧
      |(e (K₀ + j) : ℝ) - zeroAsympApprox3 (A0 (N₁ + j)) (A1 (N₁ + j)) (A2 (N₁ + j))
          x (m (N₁ + j))| ≤
        C / (asympBaseXi x (m (N₁ + j)) ^ 7 *
          (1 + Real.log (phaseParam x * asympBaseXi x (m (N₁ + j))))) ∧
      |(e (K₀ + j) : ℝ) - zeroAsympApprox3 (A0 (N₁ + j)) (A1 (N₁ + j)) (A2 (N₁ + j))
          x (m (N₁ + j))| ≤
        C * (Real.log (phaseParam x * m (N₁ + j))) ^ 6 / m (N₁ + j) ^ 7) ∧
    Tendsto
      (fun j : ℕ ↦ m (N₁ + j) ^ 5 *
        ((e (K₀ + j) : ℝ) -
          zeroAsympApprox3 (A0 (N₁ + j)) (A1 (N₁ + j)) (A2 (N₁ + j)) x (m (N₁ + j))))
      atTop (𝓝 0) ∧
    Tendsto
      (fun j : ℕ ↦
        (e (K₀ + j) : ℝ) / (m (N₁ + j) / Real.log (phaseParam x * m (N₁ + j))))
      atTop (𝓝 1) := by
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · obtain ⟨hx2, hph, _, hf_neg, hf', hf'_neg, huniq_j, hxi_bd, hlog_bd⟩ :=
      hprop (N₁ + j) (hN₀N₁.trans (Nat.le_add_right N₁ j))
    rw [heq j]
    exact ⟨hx2, hph, hf_neg, hf', hf'_neg, huniq_j, hxi_bd, hlog_bd⟩
  · exact (hpow5.comp (tendsto_add_left_atTop_nat N₁)).congr fun j ↦ by
      dsimp only [Function.comp_apply]
      rw [← heq j]
  · exact (hxi.comp (tendsto_add_left_atTop_nat N₁)).congr fun j ↦ by
      dsimp only [Function.comp_apply]
      rw [← heq j]

/-! ### Nonvanishing of $K_0(x)$ and global ordinal enumerations -/

/-- For every fixed $x > 0$, `Real.besselKImag 0 x = Real.besselK 0 x > 0`, so $\nu = 0$ is not a
zero of $K_{i\nu}(x)$. -/
theorem besselKImag_zero_ne_zero {x : ℝ} (hx : 0 < x) : Real.besselKImag 0 x ≠ 0 := by
  rw [Real.besselKImag_zero_left]
  exact (Real.besselK_pos 0 hx).ne'

/-- Global ordinal enumeration of all positive $\nu$-zeros of $L_{i\nu}(x)$ for fixed $x > 0$:
there exists a unique order isomorphism `e : ℕ ≃o {ν : ℝ | 0 < ν ∧ besselLImag ν x = 0}`, which
eventually coincides with a fixed shift of the exhaustive asymptotic branch sequence
and satisfies the exact unshifted leading asymptotic `(e n : ℝ) / (n * π / log n) → 1`. -/
theorem besselLImag_pos_zeros_orderIso {x : ℝ} (hx : 0 < x) :
    ∃ e : ℕ ≃o {ν : ℝ | 0 < ν ∧ besselLImag ν x = 0},
      (∀ e' : ℕ ≃o {ν : ℝ | 0 < ν ∧ besselLImag ν x = 0}, e' = e) ∧
      (∃ K₀ N₁ : ℕ, ∃ C ≥ (0 : ℝ),
        (∀ j : ℕ,
          x / 2 < (e (K₀ + j) : ℝ) ∧
          |phaseFn (e (K₀ + j) : ℝ) x - (((N₁ + j : ℕ) : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 ∧
          besselLImag (-(e (K₀ + j) : ℝ)) x = 0 ∧
          deriv (fun t ↦ besselLImag t x) (e (K₀ + j) : ℝ) ≠ 0 ∧
          deriv (fun t ↦ besselLImag t x) (-(e (K₀ + j) : ℝ)) ≠ 0 ∧
          (∀ ν' : ℝ, x / 2 < ν' →
            |phaseFn ν' x - (((N₁ + j : ℕ) : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 →
            besselLImag ν' x = 0 → ν' = (e (K₀ + j) : ℝ)) ∧
          |(e (K₀ + j) : ℝ) -
              zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
                (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
                (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mPlus (N₁ + j))| ≤
            C / (asympBaseXi x (mPlus (N₁ + j)) ^ 7 *
              (1 + Real.log (phaseParam x * asympBaseXi x (mPlus (N₁ + j))))) ∧
          |(e (K₀ + j) : ℝ) -
              zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
                (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
                (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mPlus (N₁ + j))| ≤
            C * (Real.log (phaseParam x * mPlus (N₁ + j))) ^ 6 / mPlus (N₁ + j) ^ 7) ∧
        Tendsto
          (fun j : ℕ ↦
            mPlus (N₁ + j) ^ 5 *
              ((e (K₀ + j) : ℝ) -
                zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
                  (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
                  (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mPlus (N₁ + j))))
          atTop (𝓝 0) ∧
        Tendsto
          (fun j : ℕ ↦
            (e (K₀ + j) : ℝ) / (mPlus (N₁ + j) / Real.log (phaseParam x * mPlus (N₁ + j))))
          atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ (e n : ℝ) / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, R_exh, _, ν, hprop, hmono, hexh, _, hpow5, hxi, hpi⟩ :=
    besselLImag_branch_zeros_exhaustive hx
  have hfin : ∀ R : ℝ, ({t : ℝ | 0 < t ∧ besselLImag t x = 0} ∩ Icc 0 R).Finite := fun R ↦
    (besselLImag_finite_zeros_Icc hx 0 R).subset fun t ⟨⟨ht_pos, hft⟩, ht_Icc⟩ ↦
      ⟨ht_Icc, ht_pos.ne', hft⟩
  have hmem : ∀ n : ℕ, N₀ ≤ n → 0 < ν n ∧ besselLImag (ν n) x = 0 := fun n hn ↦
    ⟨lt_trans (half_pos hx) (hprop n hn).1, (hprop n hn).2.2.1⟩
  obtain ⟨e, huniq, ⟨K₀, N₁, hN₀N₁, heq⟩, he_pi⟩ :=
    pos_zeros_orderIso_of_exhaustive hfin hmem hmono hexh hpi
  exact ⟨e, huniq, ⟨K₀, N₁, C, hC, branch_tail_transfer hN₀N₁ heq hprop hpow5 hxi⟩, he_pi⟩

/-- Global ordinal enumeration of all positive $\nu$-zeros of `Real.besselKImag · x` for fixed
$x > 0$: there exists a unique order isomorphism
`e : ℕ ≃o {ν : ℝ | 0 < ν ∧ Real.besselKImag ν x = 0}`, the full real zero set decomposes as
`Set.range (fun n ↦ (e n : ℝ)) ∪ Set.range (fun n ↦ -(e n : ℝ))`, `e` eventually coincides with a
fixed shift of the exhaustive branch sequence , and
`(e n : ℝ) / (n * π / log n) → 1`. -/
theorem besselKImag_pos_zeros_orderIso {x : ℝ} (hx : 0 < x) :
    ∃ e : ℕ ≃o {ν : ℝ | 0 < ν ∧ Real.besselKImag ν x = 0},
      (∀ e' : ℕ ≃o {ν : ℝ | 0 < ν ∧ Real.besselKImag ν x = 0}, e' = e) ∧
      {ν : ℝ | Real.besselKImag ν x = 0} =
        Set.range (fun n : ℕ ↦ (e n : ℝ)) ∪ Set.range (fun n : ℕ ↦ -(e n : ℝ)) ∧
      (∃ K₀ N₁ : ℕ, ∃ C ≥ (0 : ℝ),
        (∀ j : ℕ,
          x / 2 < (e (K₀ + j) : ℝ) ∧
          |phaseFn (e (K₀ + j) : ℝ) x - ((N₁ + j : ℕ) : ℝ) * Real.pi| < Real.pi / 2 ∧
          Real.besselKImag (-(e (K₀ + j) : ℝ)) x = 0 ∧
          deriv (fun t ↦ Real.besselKImag t x) (e (K₀ + j) : ℝ) ≠ 0 ∧
          deriv (fun t ↦ Real.besselKImag t x) (-(e (K₀ + j) : ℝ)) ≠ 0 ∧
          (∀ ν' : ℝ, x / 2 < ν' →
            |phaseFn ν' x - ((N₁ + j : ℕ) : ℝ) * Real.pi| < Real.pi / 2 →
            Real.besselKImag ν' x = 0 → ν' = (e (K₀ + j) : ℝ)) ∧
          |(e (K₀ + j) : ℝ) -
              zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
                (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
                (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus (N₁ + j))| ≤
            C / (asympBaseXi x (mMinus (N₁ + j)) ^ 7 *
              (1 + Real.log (phaseParam x * asympBaseXi x (mMinus (N₁ + j))))) ∧
          |(e (K₀ + j) : ℝ) -
              zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
                (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
                (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus (N₁ + j))| ≤
            C * (Real.log (phaseParam x * mMinus (N₁ + j))) ^ 6 / mMinus (N₁ + j) ^ 7) ∧
        Tendsto
          (fun j : ℕ ↦
            mMinus (N₁ + j) ^ 5 *
              ((e (K₀ + j) : ℝ) -
                zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (x ^ 2 / 4)))
                  (tanInvCoeffA1 (besselAsympCoeff · (x ^ 2 / 4)))
                  (tanInvCoeffA2 (besselAsympCoeff · (x ^ 2 / 4))) x (mMinus (N₁ + j))))
          atTop (𝓝 0) ∧
        Tendsto
          (fun j : ℕ ↦
            (e (K₀ + j) : ℝ) / (mMinus (N₁ + j) / Real.log (phaseParam x * mMinus (N₁ + j))))
          atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ (e n : ℝ) / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, R_exh, _, ν, hprop, hmono, hexh, _, hpow5, hxi, hpi⟩ :=
    besselKImag_branch_zeros_exhaustive hx
  have hfin : ∀ R : ℝ, ({t : ℝ | 0 < t ∧ Real.besselKImag t x = 0} ∩ Icc 0 R).Finite := fun R ↦
    (besselKImag_finite_zeros_Icc hx 0 R).subset fun t ⟨⟨_, hft⟩, ht_Icc⟩ ↦ ⟨ht_Icc, hft⟩
  have hmem : ∀ n : ℕ, N₀ ≤ n → 0 < ν n ∧ Real.besselKImag (ν n) x = 0 := fun n hn ↦
    ⟨lt_trans (half_pos hx) (hprop n hn).1, (hprop n hn).2.2.1⟩
  obtain ⟨e, huniq, ⟨K₀, N₁, hN₀N₁, heq⟩, he_pi⟩ :=
    pos_zeros_orderIso_of_exhaustive hfin hmem hmono hexh hpi
  have hdecomp : {ν : ℝ | Real.besselKImag ν x = 0} =
      Set.range (fun n : ℕ ↦ (e n : ℝ)) ∪ Set.range (fun n : ℕ ↦ -(e n : ℝ)) := by
    ext ν'
    constructor
    · intro hν'
      rcases lt_trichotomy ν' 0 with hneg | rfl | hpos
      · refine Or.inr ⟨e.symm ⟨-ν', neg_pos.mpr hneg, ?_⟩, ?_⟩
        · rwa [Real.besselKImag_neg_left]
        · simp
      · exact absurd hν' (besselKImag_zero_ne_zero hx)
      · exact Or.inl ⟨e.symm ⟨ν', hpos, hν'⟩, by simp⟩
    · rintro (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · exact (e n).2.2
      · rw [Set.mem_ofPred_eq, Real.besselKImag_neg_left]
        exact (e n).2.2
  exact ⟨e, huniq, hdecomp, ⟨K₀, N₁, C, hC, branch_tail_transfer hN₀N₁ heq hprop hpow5 hxi⟩, he_pi⟩

/-- Global ordinal enumeration of all positive $\nu$-zeros of $F_{i\nu}(x)$ for fixed $x > 0$:
there exists a unique order isomorphism `e : ℕ ≃o {ν : ℝ | 0 < ν ∧ besselFImag ν x = 0}`, which
eventually coincides with a fixed shift of the exhaustive asymptotic branch sequence
and satisfies the exact unshifted leading asymptotic `(e n : ℝ) / (n * π / log n) → 1`. -/
theorem besselFImag_pos_zeros_orderIso {x : ℝ} (hx : 0 < x) :
    ∃ e : ℕ ≃o {ν : ℝ | 0 < ν ∧ besselFImag ν x = 0},
      (∀ e' : ℕ ≃o {ν : ℝ | 0 < ν ∧ besselFImag ν x = 0}, e' = e) ∧
      (∃ K₀ N₁ : ℕ, ∃ C ≥ (0 : ℝ),
        (∀ j : ℕ,
          x / 2 < (e (K₀ + j) : ℝ) ∧
          |phaseFn (e (K₀ + j) : ℝ) x - (((N₁ + j : ℕ) : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 ∧
          besselFImag (-(e (K₀ + j) : ℝ)) x = 0 ∧
          deriv (fun t ↦ besselFImag t x) (e (K₀ + j) : ℝ) ≠ 0 ∧
          deriv (fun t ↦ besselFImag t x) (-(e (K₀ + j) : ℝ)) ≠ 0 ∧
          (∀ ν' : ℝ, x / 2 < ν' →
            |phaseFn ν' x - (((N₁ + j : ℕ) : ℝ) + 1 / 2) * Real.pi| < Real.pi / 2 →
            besselFImag ν' x = 0 → ν' = (e (K₀ + j) : ℝ)) ∧
          |(e (K₀ + j) : ℝ) -
              zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
                (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
                (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mPlus (N₁ + j))| ≤
            C / (asympBaseXi x (mPlus (N₁ + j)) ^ 7 *
              (1 + Real.log (phaseParam x * asympBaseXi x (mPlus (N₁ + j))))) ∧
          |(e (K₀ + j) : ℝ) -
              zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
                (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
                (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mPlus (N₁ + j))| ≤
            C * (Real.log (phaseParam x * mPlus (N₁ + j))) ^ 6 / mPlus (N₁ + j) ^ 7) ∧
        Tendsto
          (fun j : ℕ ↦
            mPlus (N₁ + j) ^ 5 *
              ((e (K₀ + j) : ℝ) -
                zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
                  (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
                  (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mPlus (N₁ + j))))
          atTop (𝓝 0) ∧
        Tendsto
          (fun j : ℕ ↦
            (e (K₀ + j) : ℝ) / (mPlus (N₁ + j) / Real.log (phaseParam x * mPlus (N₁ + j))))
          atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ (e n : ℝ) / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, R_exh, _, ν, hprop, hmono, hexh, _, hpow5, hxi, hpi⟩ :=
    besselFImag_branch_zeros_exhaustive hx
  have hfin : ∀ R : ℝ, ({t : ℝ | 0 < t ∧ besselFImag t x = 0} ∩ Icc 0 R).Finite := fun R ↦
    (besselFImag_finite_zeros_Icc hx 0 R).subset fun t ⟨⟨_, hft⟩, ht_Icc⟩ ↦ ⟨ht_Icc, hft⟩
  have hmem : ∀ n : ℕ, N₀ ≤ n → 0 < ν n ∧ besselFImag (ν n) x = 0 := fun n hn ↦
    ⟨lt_trans (half_pos hx) (hprop n hn).1, (hprop n hn).2.2.1⟩
  obtain ⟨e, huniq, ⟨K₀, N₁, hN₀N₁, heq⟩, he_pi⟩ :=
    pos_zeros_orderIso_of_exhaustive hfin hmem hmono hexh hpi
  exact ⟨e, huniq, ⟨K₀, N₁, C, hC, branch_tail_transfer hN₀N₁ heq hprop hpow5 hxi⟩, he_pi⟩

/-- Global ordinal enumeration of all positive $\nu$-zeros of $G_{i\nu}(x)$ for fixed $x > 0$:
there exists a unique order isomorphism `e : ℕ ≃o {ν : ℝ | 0 < ν ∧ besselGImag ν x = 0}`, which
eventually coincides with a fixed shift of the exhaustive asymptotic branch sequence
and satisfies the exact unshifted leading asymptotic `(e n : ℝ) / (n * π / log n) → 1`. -/
theorem besselGImag_pos_zeros_orderIso {x : ℝ} (hx : 0 < x) :
    ∃ e : ℕ ≃o {ν : ℝ | 0 < ν ∧ besselGImag ν x = 0},
      (∀ e' : ℕ ≃o {ν : ℝ | 0 < ν ∧ besselGImag ν x = 0}, e' = e) ∧
      (∃ K₀ N₁ : ℕ, ∃ C ≥ (0 : ℝ),
        (∀ j : ℕ,
          x / 2 < (e (K₀ + j) : ℝ) ∧
          |phaseFn (e (K₀ + j) : ℝ) x - ((N₁ + j : ℕ) : ℝ) * Real.pi| < Real.pi / 2 ∧
          besselGImag (-(e (K₀ + j) : ℝ)) x = 0 ∧
          deriv (fun t ↦ besselGImag t x) (e (K₀ + j) : ℝ) ≠ 0 ∧
          deriv (fun t ↦ besselGImag t x) (-(e (K₀ + j) : ℝ)) ≠ 0 ∧
          (∀ ν' : ℝ, x / 2 < ν' →
            |phaseFn ν' x - ((N₁ + j : ℕ) : ℝ) * Real.pi| < Real.pi / 2 →
            besselGImag ν' x = 0 → ν' = (e (K₀ + j) : ℝ)) ∧
          |(e (K₀ + j) : ℝ) -
              zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
                (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
                (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mMinus (N₁ + j))| ≤
            C / (asympBaseXi x (mMinus (N₁ + j)) ^ 7 *
              (1 + Real.log (phaseParam x * asympBaseXi x (mMinus (N₁ + j))))) ∧
          |(e (K₀ + j) : ℝ) -
              zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
                (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
                (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mMinus (N₁ + j))| ≤
            C * (Real.log (phaseParam x * mMinus (N₁ + j))) ^ 6 / mMinus (N₁ + j) ^ 7) ∧
        Tendsto
          (fun j : ℕ ↦
            mMinus (N₁ + j) ^ 5 *
              ((e (K₀ + j) : ℝ) -
                zeroAsympApprox3 (tanInvCoeffA0 (besselAsympCoeff · (-(x ^ 2 / 4))))
                  (tanInvCoeffA1 (besselAsympCoeff · (-(x ^ 2 / 4))))
                  (tanInvCoeffA2 (besselAsympCoeff · (-(x ^ 2 / 4)))) x (mMinus (N₁ + j))))
          atTop (𝓝 0) ∧
        Tendsto
          (fun j : ℕ ↦
            (e (K₀ + j) : ℝ) / (mMinus (N₁ + j) / Real.log (phaseParam x * mMinus (N₁ + j))))
          atTop (𝓝 1)) ∧
      Tendsto (fun n : ℕ ↦ (e n : ℝ) / ((n : ℝ) * Real.pi / Real.log (n : ℝ))) atTop (𝓝 1) := by
  obtain ⟨N₀, C, hC, R_exh, _, ν, hprop, hmono, hexh, _, hpow5, hxi, hpi⟩ :=
    besselGImag_branch_zeros_exhaustive hx
  have hfin : ∀ R : ℝ, ({t : ℝ | 0 < t ∧ besselGImag t x = 0} ∩ Icc 0 R).Finite := fun R ↦
    (besselGImag_finite_zeros_Icc hx 0 R).subset fun t ⟨⟨ht_pos, hft⟩, ht_Icc⟩ ↦
      ⟨ht_Icc, ht_pos.ne', hft⟩
  have hmem : ∀ n : ℕ, N₀ ≤ n → 0 < ν n ∧ besselGImag (ν n) x = 0 := fun n hn ↦
    ⟨lt_trans (half_pos hx) (hprop n hn).1, (hprop n hn).2.2.1⟩
  obtain ⟨e, huniq, ⟨K₀, N₁, hN₀N₁, heq⟩, he_pi⟩ :=
    pos_zeros_orderIso_of_exhaustive hfin hmem hmono hexh hpi
  exact ⟨e, huniq, ⟨K₀, N₁, C, hC, branch_tail_transfer hN₀N₁ heq hprop hpow5 hxi⟩, he_pi⟩

end Papers.arxiv_2204_09306

end
