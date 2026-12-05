module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryna Ilienko, Anastasiia Polishchuk, "On
   the convergence of Baum-Katz series for sums of linear 2-nd order autoregressive sequences of
   random variables", arXiv:2212.05509, https://arxiv.org/abs/2212.05509, DOI:
   https://doi.org/10.24144/2616-7700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import «Papers».arxiv_2212_05509.Recurrence

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Probability.Independence.InfinitePi
import «Papers».arxiv_2212_05509.BaumKatz
import «Papers».arxiv_2212_05509.Moments

/-!
# Baum--Katz Series Convergence for Second-Order Linear Autoregressive Sums

This module formalizes the linear second-order autoregressive model, its moving-average and
weighted partial-sum representations, the intermediate tail and moment bounds, the main theorem
(`theorem1`), the centered Gaussian AR(2) example, and a concrete non-vacuous realization.

## Main declarations

- `Papers.arxiv_2212_05509.ar2Seq`: linear 2nd-order autoregressive sequence `(\xi_k)`.
- `Papers.arxiv_2212_05509.ar2PartialSum`: partial sums `S_n = \sum_{k=1}^n \xi_k`.
- `Papers.arxiv_2212_05509.ar2Seq_eq_sum_ar2Rec`: moving-average representation
  `\xi_k = \sum_{l=1}^k u_{k-l} \theta_l`.
- `Papers.arxiv_2212_05509.ar2PartialSum_eq_sum_ar2RecPartialSum`: weighted sum representation
  `S_n = \sum_{k=1}^n u(n-k) \theta_k`.
- `Papers.arxiv_2212_05509.ar2PartialSum_iterated_hj_and_tail_bound`: iterated
  Hoffmann--Jørgensen tail inequality for symmetric AR(2) partial sums.
- `Papers.arxiv_2212_05509.ar2PartialSum_integral_rpow_le`: unified `r`-th moment bound
  `\mathbb{E}|S_n|^r \le C(r) \mathbb{E}|\theta|^r n^{\max(1,\, r/2)}`.
- `Papers.arxiv_2212_05509.theorem1`: main Baum--Katz convergence theorem (`\label{theorem1}`).
- `Papers.arxiv_2212_05509.example_gaussian_ar2`: centered Gaussian innovation example.
- `Papers.arxiv_2212_05509.ar2_gaussian_nonvacuous_realization`: concrete realization witness.

## Source correspondence

- `IlienkoPolishchuk2022.tex` (`arXiv:2212.05509`):
  - Model `\eqref{model}` (lines 59–61): `ar2Seq`, `ar2Seq_neg_one`, `ar2Seq_zero`, `ar2Seq_rec`.
  - Partial sums `S_n` (line 67): `ar2PartialSum`.
  - Moving-average and weighted sum identities (lines 109, 120): `ar2Seq_eq_sum_ar2Rec`,
    `ar2PartialSum_eq_sum_ar2RecPartialSum`.
  - Main theorem `\label{theorem1}` with `\eqref{coef_assump}` (lines 130–140): `theorem1`.
  - Intermediate tail & moment bounds `\eqref{HJ1}` (lines 260–308):
    `ar2PartialSum_iterated_hj_and_tail_bound`, `ar2PartialSum_integral_rpow_le`.
  - Gaussian AR(2) example (lines 313–315): `example_gaussian_ar2`.
-/

public section

namespace Papers.arxiv_2212_05509

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators Topology

/-! ### Linear second-order autoregressive sequence `(\xi_k)` and partial sums `S_n` -/

private def ar2SeqNat {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 0
  | 1, ω => θSeq 1 ω
  | k + 2, ω => a * ar2SeqNat a b θSeq (k + 1) ω + b * ar2SeqNat a b θSeq k ω + θSeq (k + 2) ω

/-- Linear second-order autoregressive sequence `(\xi_k)_{k \in \mathbb{Z}}` defined by
`\xi_{-1} = 0`, `\xi_0 = 0`, `\xi_k = a \xi_{k-1} + b \xi_{k-2} + \theta_k` for `k \ge 1`, and
`\xi_k = 0` for `k \le 0`. -/
def ar2Seq {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ) (k : ℤ) (ω : Ω) : ℝ :=
  if k ≤ 0 then 0 else ar2SeqNat a b θSeq k.toNat ω

private lemma ar2Seq_ofNat {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    ar2Seq a b θSeq k ω = ar2SeqNat a b θSeq k ω := by
  cases k <;> simp [ar2Seq, ar2SeqNat]

/-- Initial condition `\xi_{-1} = 0`. -/
@[simp]
theorem ar2Seq_neg_one {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ) (ω : Ω) :
    ar2Seq a b θSeq (-1) ω = 0 := by
  simp [ar2Seq]

/-- Initial condition `\xi_0 = 0`. -/
@[simp]
theorem ar2Seq_zero {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ) (ω : Ω) :
    ar2Seq a b θSeq 0 ω = 0 := by
  simp [ar2Seq]

/-- First value `\xi_1 = \theta_1`. -/
@[simp]
theorem ar2Seq_one {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ) (ω : Ω) :
    ar2Seq a b θSeq 1 ω = θSeq 1 ω := by
  simp [ar2Seq, ar2SeqNat]

/-- Autoregressive recurrence `\xi_k = a \xi_{k-1} + b \xi_{k-2} + \theta_k` for `k \ge 1`. -/
theorem ar2Seq_rec {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    ar2Seq a b θSeq k ω =
      a * ar2Seq a b θSeq ((k : ℤ) - 1) ω +
        b * ar2Seq a b θSeq ((k : ℤ) - 2) ω + θSeq k ω := by
  cases k with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [show ((0 + 1 : ℕ) : ℤ) - 1 = 0 from rfl,
        show ((0 + 1 : ℕ) : ℤ) - 2 = -1 from rfl]
      simp [ar2Seq, ar2SeqNat]
    | succ j =>
      have hk1 : ((j + 2 : ℕ) : ℤ) - 1 = (j + 1 : ℕ) := by push_cast; ring
      have hk2 : ((j + 2 : ℕ) : ℤ) - 2 = (j : ℕ) := by push_cast; ring
      rw [hk1, hk2, ar2Seq_ofNat, ar2Seq_ofNat, ar2Seq_ofNat]
      simp [ar2SeqNat]

/-- Measurability of `ar2Seq a b θSeq k` when each innovation `\theta_m` is measurable. -/
theorem measurable_ar2Seq {Ω : Type*} [MeasurableSpace Ω] (a b : ℝ) {θSeq : ℕ → Ω → ℝ}
    (hθSeq : ∀ k, Measurable (θSeq k)) (k : ℤ) : Measurable (ar2Seq a b θSeq k) := by
  have hnat : ∀ n : ℕ, Measurable (ar2SeqNat a b θSeq n) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => exact measurable_const
      | succ m =>
        cases m with
        | zero => exact hθSeq 1
        | succ j =>
          have hm1 : Measurable (ar2SeqNat a b θSeq (j + 1)) := ih (j + 1) (by omega)
          have hm2 : Measurable (ar2SeqNat a b θSeq j) := ih j (by omega)
          exact ((measurable_const.mul hm1).add (measurable_const.mul hm2)).add (hθSeq (j + 2))
  by_cases hk : k ≤ 0
  · have h0 : ar2Seq a b θSeq k = fun _ ↦ 0 := by ext ω; simp [ar2Seq, hk]
    rw [h0]; exact measurable_const
  · have heq : ar2Seq a b θSeq k = ar2SeqNat a b θSeq k.toNat := by ext ω; simp [ar2Seq, hk]
    rw [heq]; exact hnat k.toNat

/-- Moving-average expansion `\xi_k = \sum_{l=1}^k u_{k-l} \theta_l` for every `k \ge 1`. -/
theorem ar2Seq_eq_sum_ar2Rec {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (ω : Ω) :
    ar2Seq a b θSeq k ω =
      ∑ l ∈ Finset.Icc 1 k, ar2Rec a b ((k : ℤ) - (l : ℤ)) * θSeq l ω := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · omega
    · simp [Finset.Icc_self]
    · rw [ar2Seq_rec a b θSeq (by omega) ω]
      have hz1 : ((m + 2 : ℕ) : ℤ) - 1 = (m + 1 : ℕ) := by push_cast; ring
      have hz2 : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℕ) := by push_cast; ring
      rw [hz1, hz2, ih (m + 1) (by omega) (by omega)]
      have hsplit2 : ∑ l ∈ Finset.Icc 1 (m + 2),
            ar2Rec a b (((m + 2 : ℕ) : ℤ) - (l : ℤ)) * θSeq l ω =
          (∑ l ∈ Finset.Icc 1 (m + 1),
            ar2Rec a b (((m + 2 : ℕ) : ℤ) - (l : ℤ)) * θSeq l ω) + θSeq (m + 2) ω := by
        have hi : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hi, Finset.sum_insert (by simp), sub_self, ar2Rec_zero, one_mul, add_comm]
      rw [hsplit2]; congr 1
      have hm_eq : ar2Seq a b θSeq (m : ℕ) ω =
          ∑ l ∈ Finset.Icc 1 (m + 1), ar2Rec a b ((m : ℤ) - (l : ℤ)) * θSeq l ω := by
        have hi : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hi, Finset.sum_insert (by simp)]
        have hneg : (m : ℤ) - ((m + 1 : ℕ) : ℤ) = -1 := by push_cast; ring
        rw [hneg, ar2Rec_neg_one, zero_mul, zero_add]
        cases m with
        | zero => simp
        | succ r => exact ih (r + 1) (by omega) (by omega)
      rw [hm_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl_le : l ≤ m + 1 := (Finset.mem_Icc.mp hl).2
      have hdiff_nat : ((m + 2 : ℕ) : ℤ) - (l : ℤ) = ((m + 2 - l : ℕ) : ℤ) := by omega
      have hrec_u := ar2Rec_rec a b (show 1 ≤ m + 2 - l by omega)
      have hd1 : ((m + 2 - l : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) - (l : ℤ) := by omega
      have hd2 : ((m + 2 - l : ℕ) : ℤ) - 2 = (m : ℤ) - (l : ℤ) := by omega
      rw [hdiff_nat, hrec_u, hd1, hd2]; ring

/-- Partial sums `S_n = \sum_{k=1}^n \xi_k` of the linear second-order autoregressive sequence. -/
def ar2PartialSum {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, ar2Seq a b θSeq k ω

/-- Weighted sum representation `S_n = \sum_{k=1}^n u(n-k) \theta_k`. -/
theorem ar2PartialSum_eq_sum_ar2RecPartialSum {Ω : Type*} (a b : ℝ) (θSeq : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    ar2PartialSum a b θSeq n ω =
      ∑ k ∈ Finset.Icc 1 n, ar2RecPartialSum a b (n - k) * θSeq k ω := by
  unfold ar2PartialSum
  have hexp : ∀ k ∈ Finset.Icc 1 n,
      ar2Seq a b θSeq k ω = ∑ l ∈ Finset.Icc 1 k, ar2Rec a b ((k : ℤ) - (l : ℤ)) * θSeq l ω :=
    fun k hk ↦ ar2Seq_eq_sum_ar2Rec a b θSeq (Finset.mem_Icc.mp hk).1 ω
  rw [Finset.sum_congr rfl hexp]
  let s1 := Finset.Icc 1 n
  have hswap : ∑ k ∈ s1, ∑ l ∈ Finset.Icc 1 k, ar2Rec a b ((k : ℤ) - (l : ℤ)) * θSeq l ω =
      ∑ l ∈ s1, ∑ k ∈ Finset.Icc l n, ar2Rec a b ((k : ℤ) - (l : ℤ)) * θSeq l ω := by
    have h1 : ∀ k ∈ s1,
        ∑ l ∈ Finset.Icc 1 k, ar2Rec a b ((k : ℤ) - (l : ℤ)) * θSeq l ω =
          ∑ l ∈ s1, if l ≤ k then ar2Rec a b ((k : ℤ) - (l : ℤ)) * θSeq l ω else 0 := by
      intro k hk
      have hk_le : k ≤ n := (Finset.mem_Icc.mp hk).2
      rw [← Finset.sum_filter]
      congr 1; ext l; simp only [s1, Finset.mem_Icc, Finset.mem_filter]; omega
    have h2 : ∀ l ∈ s1,
        ∑ k ∈ Finset.Icc l n, ar2Rec a b ((k : ℤ) - (l : ℤ)) * θSeq l ω =
          ∑ k ∈ s1, if l ≤ k then ar2Rec a b ((k : ℤ) - (l : ℤ)) * θSeq l ω else 0 := by
      intro l hl
      have hl_ge : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      rw [← Finset.sum_filter]
      congr 1; ext k; simp only [s1, Finset.mem_Icc, Finset.mem_filter]; omega
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_congr rfl h2]
  rw [hswap]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hln : l ≤ n := (Finset.mem_Icc.mp hl).2
  rw [← Finset.sum_mul]
  congr 1
  rw [ar2RecPartialSum_def]
  symm
  refine Finset.sum_nbij (fun m ↦ m + l)
    (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
    (fun _ _ _ _ h ↦ by dsimp only at h; omega)
    (fun k hk ↦ ⟨k - l, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
      Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1⟩)
    (fun m _ ↦ by
      have hz : (((m + l : ℕ) : ℤ) - (l : ℤ)) = (m : ℕ) := by push_cast; ring
      rw [hz])

/-! ### Intermediate tail and moment bounds for `S_n` -/

/-- **Iterated Hoffmann--Jørgensen tail inequality for symmetric AR(2) sums**: under
`-1 < b < 1 - |a|`, for symmetric i.i.d. innovations `(\theta_k)` and `j \ge 1`, there exist
positive constants `L, C, D > 0` (with `C, D` depending only on `j`, independent of `n` and
`\varepsilon`) such that for every `n \ge 1` and `\varepsilon > 0`,
`\mathbb{P}(|S_n| > n^{1/p} \varepsilon \cdot 3^j)`
`\le C n \mathbb{P}(|\theta| > n^{1/p} \varepsilon L^{-1})`
`+ D (\mathbb{P}(|S_n| > n^{1/p} \varepsilon))^{2^j}`.
The tail comparison `\mathbb{P}(|u(n-k) \theta_k| > t) \le \mathbb{P}(|\theta| > t L^{-1})` is
proved without dividing by `|u(n-k)|`, handling `u(n-k) = 0` directly. -/
theorem ar2PartialSum_iterated_hj_and_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b p : ℝ} (hb1 : -1 < b) (hb2 : b < 1 - |a|)
    {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ} (hθ : Measurable θ)
    (hθSeq : ∀ k, Measurable (θSeq k)) (hind : iIndepFun θSeq P)
    (hident : ∀ k, IdentDistrib (θSeq k) θ P P)
    (hsymm : P.map θ = P.map (-θ)) {j : ℕ} (hj : 1 ≤ j) :
    ∃ L C D : ℝ, 0 < L ∧ 0 < C ∧ 0 < D ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε →
      P.real {ω | ((n : ℝ) ^ (1 / p)) * ε * (3 : ℝ) ^ j < |ar2PartialSum a b θSeq n ω|} ≤
        C * ((n : ℝ) * P.real {ω | ((n : ℝ) ^ (1 / p)) * (ε * L⁻¹) < |θ ω|}) +
          D * (P.real {ω | ((n : ℝ) ^ (1 / p)) * ε < |ar2PartialSum a b θSeq n ω|}) ^ (2 ^ j) := by
  obtain ⟨L, hL, hu⟩ := exists_ar2RecPartialSum_bound hb1 hb2
  obtain ⟨C, D, hC, hD, hHJ_all⟩ := iterated_hoffmann_jorgensen_symm hj
  refine ⟨L, C, D, hL, hC, hD, fun {n} hn {ε} hε ↦ ?_⟩
  let X : Fin n → Ω → ℝ := fun i ω ↦ ar2RecPartialSum a b (n - (i.1 + 1)) * θSeq (i.1 + 1) ω
  have hsum_X : ∀ ω, ∑ i : Fin n, X i ω = ar2PartialSum a b θSeq n ω := fun ω ↦ by
    rw [ar2PartialSum_eq_sum_ar2RecPartialSum a b θSeq n ω]
    refine Finset.sum_nbij (fun i : Fin n ↦ i.1 + 1)
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by dsimp only at h; omega))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by dsimp only; have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have hX_meas : ∀ i, Measurable (X i) := fun i ↦ measurable_const.mul (hθSeq _)
  have hind_X : iIndepFun X P :=
    (hind.precomp (g := fun i : Fin n ↦ i.1 + 1)
      (fun _ _ h ↦ Fin.ext (by dsimp only at h; omega))).comp
      (fun i x ↦ ar2RecPartialSum a b (n - (i.1 + 1)) * x)
      (fun _ ↦ measurable_const.mul measurable_id)
  have hsymm_X : ∀ i, P.map (X i) = P.map (-X i) := fun i ↦ by
    set c : ℝ := ar2RecPartialSum a b (n - (i.1 + 1))
    have hc_m : Measurable (fun x : ℝ ↦ c * x) := measurable_const.mul measurable_id
    have hX_eq : X i = (fun x : ℝ ↦ c * x) ∘ θSeq (i.1 + 1) := rfl
    rw [hX_eq]
    have hnegX_eq : -(fun x : ℝ ↦ c * x) ∘ θSeq (i.1 + 1) =
        (fun x : ℝ ↦ c * x) ∘ (Neg.neg ∘ θSeq (i.1 + 1)) := by
      ext ω; simp [mul_neg]
    have hnegθ_eq : (-θ) = Neg.neg ∘ θ := rfl
    rw [hnegX_eq, ← Measure.map_map hc_m (hθSeq _),
      ← Measure.map_map hc_m (measurable_neg.comp (hθSeq _)),
      (hident (i.1 + 1)).map_eq, ((hident (i.1 + 1)).comp measurable_neg).map_eq,
      ← hnegθ_eq, hsymm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set t : ℝ := ((n : ℝ) ^ (1 / p)) * ε
  have ht : 0 < t := mul_pos (Real.rpow_pos_of_pos hn_pos _) hε
  have h1 := hHJ_all hX_meas hind_X hsymm_X t ht
  simp_rw [hsum_X] at h1
  refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hC.le) le_rfl)
  have hterm : ∀ i : Fin n, P.real {ω | t < |X i ω|} ≤
      P.real {ω | ((n : ℝ) ^ (1 / p)) * (ε * L⁻¹) < |θ ω|} := fun i ↦ by
    have hsub : {ω | t < |X i ω|} ⊆
        {ω | ((n : ℝ) ^ (1 / p)) * (ε * L⁻¹) < |θSeq (i.1 + 1) ω|} := fun ω hω ↦ by
      simp only [mem_ofPred_eq, X, abs_mul] at hω ⊢
      have hc_le : |ar2RecPartialSum a b (n - (i.1 + 1))| ≤ L := hu _
      have hL_mul : t < L * |θSeq (i.1 + 1) ω| :=
        hω.trans_le (mul_le_mul_of_nonneg_right hc_le (abs_nonneg _))
      have hdiv : t * L⁻¹ < |θSeq (i.1 + 1) ω| := by
        rw [← div_eq_mul_inv, div_lt_iff₀ hL]; linarith
      simpa [t, mul_assoc] using hdiv
    have hid : P.real {ω | ((n : ℝ) ^ (1 / p)) * (ε * L⁻¹) < |θSeq (i.1 + 1) ω|} =
        P.real {ω | ((n : ℝ) ^ (1 / p)) * (ε * L⁻¹) < |θ ω|} := by
      have hpre1 : {ω | ((n : ℝ) ^ (1 / p)) * (ε * L⁻¹) < |θSeq (i.1 + 1) ω|} =
          (abs ∘ θSeq (i.1 + 1)) ⁻¹' Set.Ioi (((n : ℝ) ^ (1 / p)) * (ε * L⁻¹)) := rfl
      have hpre2 : {ω | ((n : ℝ) ^ (1 / p)) * (ε * L⁻¹) < |θ ω|} =
          (abs ∘ θ) ⁻¹' Set.Ioi (((n : ℝ) ^ (1 / p)) * (ε * L⁻¹)) := rfl
      rw [hpre1, hpre2, Measure.real, Measure.real,
        ← Measure.map_apply (continuous_abs.measurable.comp (hθSeq _)) measurableSet_Ioi,
        ← Measure.map_apply (continuous_abs.measurable.comp hθ) measurableSet_Ioi,
        ((hident (i.1 + 1)).comp continuous_abs.measurable).map_eq]
    exact (measureReal_mono hsub).trans_eq hid
  calc ∑ i : Fin n, P.real {ω | t < |X i ω|}
      ≤ ∑ _i : Fin n, P.real {ω | ((n : ℝ) ^ (1 / p)) * (ε * L⁻¹) < |θ ω|} :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * P.real {ω | ((n : ℝ) ^ (1 / p)) * (ε * L⁻¹) < |θ ω|} := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Unified `r`-th moment bound for AR(2) partial sums**: under `-1 < b < 1 - |a|` and
`r > 0`, if `\mathbb{E}|\theta|^r < \infty` (with `\mathbb{E}\theta = 0` when `r > 1`), then
there exists `C > 0` such that for all `n \ge 1`,
`\mathbb{E}|S_n|^r \le C \mathbb{E}|\theta|^r n^{\max(1,\, r/2)}`. -/
theorem ar2PartialSum_integral_rpow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {a b r : ℝ} (hb1 : -1 < b) (hb2 : b < 1 - |a|)
    (hr0 : 0 < r) {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ} (hθ : Measurable θ)
    (hθSeq : ∀ k, Measurable (θSeq k)) (hind : iIndepFun θSeq P)
    (hident : ∀ k, IdentDistrib (θSeq k) θ P P)
    (h_mom : Integrable (fun ω ↦ |θ ω| ^ r) P)
    (h_mean : 1 < r → ∫ ω, θ ω ∂P = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ}, 1 ≤ n →
      Integrable (fun ω ↦ |ar2PartialSum a b θSeq n ω| ^ r) P ∧
        ∫ ω, |ar2PartialSum a b θSeq n ω| ^ r ∂P ≤
          C * (∫ ω, |θ ω| ^ r ∂P) * ((n : ℝ) ^ max 1 (r / 2)) := by
  obtain ⟨L, hL, hu⟩ := exists_ar2RecPartialSum_bound hb1 hb2
  obtain ⟨C, hC, hmom⟩ := integral_rpow_weighted_sum_le hr0 hL.le
  refine ⟨C, hC, fun {n} hn ↦ ?_⟩
  have hsum : (fun ω ↦ |ar2PartialSum a b θSeq n ω| ^ r) =
      fun ω ↦ |∑ k ∈ Finset.Icc 1 n, ar2RecPartialSum a b (n - k) * θSeq k ω| ^ r := by
    ext ω; rw [ar2PartialSum_eq_sum_ar2RecPartialSum a b θSeq n ω]
  rw [hsum]
  exact hmom hn hθ hθSeq hind hident h_mom h_mean (fun k _ ↦ hu (n - k))

/-! ### Main Theorem (`\label{theorem1}`) and Centered Gaussian AR(2) Example -/

/-- **Main Theorem (`\label{theorem1}`)**: Let `\xi_k = a \xi_{k-1} + b \xi_{k-2} + \theta_k`
(`k \ge 1`, `\xi_{-1} = \xi_0 = 0`) with `-1 < b < 1 - |a|`, where `(\theta_k)` are independent
copies of a real random variable `\theta`. For `0 < p < 2` and `r \ge p`, if
`\mathbb{E}|\theta|^r < \infty` (with `\mathbb{E}\theta = 0` whenever `r \ge 1`), then for every
`\varepsilon > 0` the Baum--Katz series
`\sum_{n=1}^\infty n^{r/p - 2} \mathbb{P}(|S_n| / n^{1/p} > \varepsilon)` converges. -/
theorem theorem1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b p r : ℝ} (hb1 : -1 < b) (hb2 : b < 1 - |a|) (hp0 : 0 < p) (hp2 : p < 2)
    (hpr : p ≤ r) {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ} (hθ : Measurable θ)
    (hθSeq : ∀ k, Measurable (θSeq k)) (hind : iIndepFun θSeq P)
    (hident : ∀ k, IdentDistrib (θSeq k) θ P P)
    (h_mom : Integrable (fun ω ↦ |θ ω| ^ r) P)
    (h_mean : 1 ≤ r → ∫ ω, θ ω ∂P = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : {n : ℕ // 1 ≤ n} ↦
      ((n : ℕ) : ℝ) ^ (r / p - 2) *
        P.real {ω | ε < |ar2PartialSum a b θSeq n ω| / ((n : ℕ) : ℝ) ^ (1 / p)} := by
  obtain ⟨L, hL, hu⟩ := exists_ar2RecPartialSum_bound hb1 hb2
  have hbk := summable_baum_katz_weighted_iid hp0 hp2 hpr hL.le hθ hθSeq hind hident h_mom h_mean
    (w := fun n k ↦ ar2RecPartialSum a b (n - k)) (fun n k _ _ _ ↦ hu (n - k)) hε
  refine hbk.congr fun n ↦ ?_
  congr 2; ext ω
  simp only [mem_ofPred_eq, ar2PartialSum_eq_sum_ar2RecPartialSum a b θSeq n ω]

/-- **Centered Gaussian AR(2) Example**: when `\theta` is centered Gaussian (`\mathcal{N}(0, v)`),
the Baum--Katz series for the corresponding Gaussian AR(2) partial sums converges for all
`0 < p < 2`, `r \ge p`, `-1 < b < 1 - |a|`, and `\varepsilon > 0`. -/
theorem example_gaussian_ar2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b p r : ℝ} {v : ℝ≥0} (hb1 : -1 < b) (hb2 : b < 1 - |a|)
    (hp0 : 0 < p) (hp2 : p < 2) (hpr : p ≤ r) {θ : Ω → ℝ} {θSeq : ℕ → Ω → ℝ}
    (hθ : Measurable θ) (hθSeq : ∀ k, Measurable (θSeq k)) (hind : iIndepFun θSeq P)
    (hident : ∀ k, IdentDistrib (θSeq k) θ P P)
    (h_law : P.map θ = gaussianReal 0 v)
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : {n : ℕ // 1 ≤ n} ↦
      ((n : ℕ) : ℝ) ^ (r / p - 2) *
        P.real {ω | ε < |ar2PartialSum a b θSeq n ω| / ((n : ℕ) : ℝ) ^ (1 / p)} := by
  have hr0 : 0 < r := lt_of_lt_of_le hp0 hpr
  have hθ_ident_gauss : IdentDistrib θ id P (gaussianReal 0 v) :=
    ⟨hθ.aemeasurable, aemeasurable_id, by simpa using h_law⟩
  have h_mom : Integrable (fun ω ↦ |θ ω| ^ r) P := by
    have hLp_g : MemLp id (ENNReal.ofReal r) (gaussianReal 0 v) :=
      memLp_id_gaussianReal' (ENNReal.ofReal r) ENNReal.ofReal_ne_top
    have hint_g : Integrable (fun x : ℝ ↦ |x| ^ r) (gaussianReal 0 v) := by
      simpa only [Real.norm_eq_abs, id_eq, ENNReal.toReal_ofReal hr0.le] using
        hLp_g.integrable_norm_rpow (by simp [hr0]) ENNReal.ofReal_ne_top
    exact (hθ_ident_gauss.comp (continuous_abs.measurable.pow_const r)).integrable_iff.mpr hint_g
  have h_mean : 1 ≤ r → ∫ ω, θ ω ∂P = 0 := fun _ ↦ by
    rw [hθ_ident_gauss.integral_eq]
    dsimp only [id_eq]
    exact integral_id_gaussianReal
  exact theorem1 hb1 hb2 hp0 hp2 hpr hθ hθSeq hind hident h_mom h_mean hε

/-- **Non-vacuous realization witness**: on the canonical infinite-product standard Gaussian
space `\Omega = \mathbb{N} \to \mathbb{R}` with
`P = \bigotimes_{k \in \mathbb{N}} \mathcal{N}(0, 1)`, non-degenerate AR(2) coefficients
`a = 1/2`, `b = 1/4` (`-1 < b < 1 - |a|`), and parameters `p = 1`, `r = 2`, `\varepsilon = 1`,
all hypotheses of `theorem1` hold jointly and the Baum--Katz series converges. -/
theorem ar2_gaussian_nonvacuous_realization :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let θSeq : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
    Summable fun n : {n : ℕ // 1 ≤ n} ↦
      ((n : ℕ) : ℝ) ^ ((2 : ℝ) / 1 - 2) *
        P.real {ω | (1 : ℝ) <
          |ar2PartialSum (1 / 2) (1 / 4) θSeq n ω| / ((n : ℕ) : ℝ) ^ ((1 : ℝ) / 1)} := by
  intro P θSeq
  have hcoord : ∀ k : ℕ, Measurable (θSeq k) := fun k ↦ measurable_pi_apply k
  have hind : iIndepFun θSeq P :=
    iIndepFun_infinitePi (fun _ ↦ (measurable_id : Measurable (id : ℝ → ℝ)))
  have hlaw : ∀ k : ℕ, P.map (θSeq k) = gaussianReal 0 1 :=
    fun k ↦ Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) k
  have hident : ∀ k : ℕ, IdentDistrib (θSeq k) (θSeq 0) P P := fun k ↦
    ⟨(hcoord k).aemeasurable, (hcoord 0).aemeasurable, (hlaw k).trans (hlaw 0).symm⟩
  exact example_gaussian_ar2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (hcoord 0) hcoord hind hident (hlaw 0) (by norm_num)

end Papers.arxiv_2212_05509
