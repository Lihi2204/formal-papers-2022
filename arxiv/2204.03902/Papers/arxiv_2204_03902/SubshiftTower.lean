module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjie Zhao, "Minimal subsystems of given
   mean dimension in Bernstein spaces", arXiv:2204.03902v1, https://arxiv.org/abs/2204.03902v1, DOI:
   https://doi.org/10.1007/s10884-022-10245-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.AlmostWeakSpecification
public import PaperLib.Dynamics.Topological.Embedding
public import PaperLib.Dynamics.Amenable.Widim
public import Mathlib.Data.Nat.Prime.Defs
import PaperLib.Topology.Dimension.TotallyNormal
import PaperLib.Topology.FixedPoint.KyFanEquilibrium
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Cube Width Dimension and Inductive Toeplitz Subshift Tower

This module formalizes the discrete topological-dynamical tower infrastructure of Jianjie Zhao,
*Minimal subsystems of given mean dimension in Bernstein spaces* (`arXiv:2204.03902`,
`main.tex`, §2.2 and §3 Part 1):

1. **Lemma 2.1 (`main.tex:460-465`) and $\varepsilon > 1$ counterexample**:
   $\mathrm{Widim}_\varepsilon([0, 1]^l, \|\cdot\|_\infty) = l$ for $0 < \varepsilon \le 1$ and
   $l \ge 1$, together with a counterexample at $\varepsilon = 2 > 1$.
2. **Signal parameter selection (`main.tex:510-515`)**: existence of prime/rational frequency
   parameters $(p, q, \varepsilon_0, c, m)$ for any $a < b$ and $0 < s < 2(b - a)$, repairing the
   overshoot $q / p + \varepsilon_0 + 1 < b - a$ and $c p \in \mathbb{N}$ in the compiled text.
3. **Cube alphabet, templates, and block sets (`main.tex:515-530`)**: the compact cube alphabet
   $K = ([0, 1]^2)^q$, finite $(1 / m)$-dense palettes $P_m \subseteq K$, wildcard templates,
   block sets $B(x) \subseteq K^N$, isometric cube identification, and width dimension.
4. **Inductive Toeplitz subshift tower (`main.tex:543-626`)**: explicit construction of $N_k$,
   $n_k$, $x^{(k)}$, $B_k$, $Y_k$, and $Y = \bigcap_{k \ge 1} Y_k$, with wildcard-density bounds,
   prefix/suffix rigidity, palette approximation, shift invariance, and zero-phase points.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_03902

open Filter Function Set Topology

/-! ### 1. Lemma 2.1 (`main.tex:460-465`) and Errata Counterexample -/

private theorem widim_pi_unitInterval_one (n : ℕ) :
    Metric.widim 1 (Fin n → Set.Icc (0 : ℝ) 1) = (n : ℕ∞) := by
  have hle : Metric.widim 1 (Fin n → Set.Icc (0 : ℝ) 1) ≤ (n : ℕ∞) :=
    Metric.widim_pi_Icc_le (fun _ ↦ zero_le_one) zero_lt_one
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_antisymm hle zero_le
  · refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    let d : ℕ := n - 1
    have hnd : d + 1 = n := Nat.sub_add_cancel hn
    have hwd : Metric.widim 1 (Fin n → Set.Icc (0 : ℝ) 1) ≤ (d : ℕ∞) := by
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hlt.trans_le le_top).ne
      rw [← hk] at hlt ⊢
      exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
    obtain ⟨r, U, hUo, hUc, hUmult, hUmesh⟩ :=
      Metric.widim_le_nat_iff_exists_isOpen_cover.mp hwd
    let Δ := kkmSimplex (Fin (n + 1))
    have : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_kkmSimplex (Fin (n + 1)))
    let g : Δ → (Fin n → Set.Icc (0 : ℝ) 1) := fun w i ↦
      ⟨min 1 ((n : ℝ) * w.1 i.succ),
        le_min zero_le_one (mul_nonneg (Nat.cast_nonneg n) ((mem_kkmSimplex_iff.mp w.2).1 i.succ)),
        min_le_left _ _⟩
    have hg_cont : Continuous g := continuous_pi fun i ↦
      (continuous_const.min (continuous_const.mul
        ((continuous_apply i.succ).comp continuous_subtype_val))).subtype_mk _
    have hface : ∀ m : Fin r, ∃ j : Fin (n + 1), ∀ w : Δ, g w ∈ U m → 0 < w.1 j := fun m ↦ by
      by_contra hno
      push Not at hno
      have hex0 : ∀ j : Fin (n + 1), ∃ w : Δ, g w ∈ U m ∧ w.1 j = 0 := fun j ↦ by
        obtain ⟨w, hwU, hwle⟩ := hno j
        exact ⟨w, hwU, le_antisymm hwle ((mem_kkmSimplex_iff.mp w.2).1 j)⟩
      obtain ⟨w₀, hw₀U, hw₀0⟩ := hex0 0
      have hsum_tail : ∑ i : Fin n, w₀.1 i.succ = 1 := by
        have h1 := (mem_kkmSimplex_iff.mp w₀.2).2
        rw [Fin.sum_univ_succ, hw₀0, zero_add] at h1
        exact h1
      have hex_i : ∃ i : Fin n, 1 ≤ (n : ℝ) * w₀.1 i.succ := by
        by_contra hall_lt
        push Not at hall_lt
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        have hsum_lt : ∑ i : Fin n, (n : ℝ) * w₀.1 i.succ < ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hall_lt i
        rw [← Finset.mul_sum, hsum_tail, mul_one, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_one] at hsum_lt
        exact lt_irrefl _ hsum_lt
      obtain ⟨i₀, hi₀⟩ := hex_i
      have hgw₀ : (g w₀ i₀).1 = 1 := min_eq_left hi₀
      obtain ⟨w₁, hw₁U, hw₁0⟩ := hex0 i₀.succ
      have hgw₁ : (g w₁ i₀).1 = 0 := by
        change min 1 ((n : ℝ) * w₁.1 i₀.succ) = 0
        rw [hw₁0, mul_zero]
        exact min_eq_right zero_le_one
      have hcoord : 1 ≤ dist (g w₀ i₀) (g w₁ i₀) := by
        rw [Subtype.dist_eq, Real.dist_eq, hgw₀, hgw₁, sub_zero, abs_of_pos one_pos]
      have hdist_lt : dist (g w₀) (g w₁) < 1 := hUmesh m (g w₀) hw₀U (g w₁) hw₁U
      linarith [hcoord.trans (dist_le_pi_dist (g w₀) (g w₁) i₀)]
    choose idx hidx using hface
    let V : Fin (n + 1) → Set Δ := fun j ↦ ⋃ (m : Fin r) (_ : idx m = j), g ⁻¹' U m
    have hVo : ∀ j, IsOpen (V j) := fun j ↦
      isOpen_iUnion fun m ↦ isOpen_iUnion fun _ ↦ (hUo m).preimage hg_cont
    have hV_sub : ∀ j : Fin (n + 1), ∀ w ∈ V j, 0 < w.1 j := fun j w hw ↦ by
      rcases mem_iUnion₂.mp hw with ⟨m, rfl, hwm⟩
      exact hidx m w hwm
    have hVc : (⋃ j, V j) = univ := eq_univ_of_forall fun w ↦ by
      obtain ⟨m, hwm⟩ := mem_iUnion.mp (hUc ▸ mem_univ (g w))
      exact mem_iUnion.mpr ⟨idx m, mem_iUnion₂.mpr ⟨m, rfl, hwm⟩⟩
    have hVcard : ∀ w : Δ, {j : Fin (n + 1) | w ∈ V j}.ncard ≤ n := fun w ↦ by
      have hsub : {j : Fin (n + 1) | w ∈ V j} ⊆ idx '' {m : Fin r | g w ∈ U m} := by
        intro j hj
        rcases mem_iUnion₂.mp hj with ⟨m, rfl, hwm⟩
        exact ⟨m, hwm, rfl⟩
      exact ((Set.ncard_le_ncard hsub).trans (Set.ncard_image_le (toFinite _))).trans
        ((hUmult (g w)).trans_eq hnd)
    obtain ⟨W, -, -, hW_cov, -, hW_cl⟩ :=
      exists_pointFinite_open_closure_subset hVo (fun _ ↦ Set.toFinite _) hVc
    have hW_ne : ∀ j : Fin (n + 1), (closure (W j)).Nonempty := fun j ↦ by
      let v : Δ := ⟨fun l ↦ if l = j then 1 else 0, by
        rw [mem_kkmSimplex_iff]
        refine ⟨fun l ↦ by by_cases hlj : l = j <;> simp [hlj], by simp⟩⟩
      obtain ⟨l, hvl⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ v)
      have hv_pos : 0 < v.1 l := hV_sub l v (hW_cl l (subset_closure hvl))
      have hlj : l = j := by by_contra hne; simp [v, hne] at hv_pos
      subst hlj; exact ⟨v, subset_closure hvl⟩
    have hΔ_closed : IsClosed Δ := (isCompact_kkmSimplex (Fin (n + 1))).isClosed
    let C : Fin (n + 1) → Set (Fin (n + 1) → ℝ) := fun j ↦ (Subtype.val : Δ → _) '' closure (W j)
    have hC_closed : ∀ j, IsClosed (C j) := fun j ↦
      hΔ_closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
    have hcov : ∀ w ∈ Δ, ∃ j, 0 < w j ∧ w ∈ C j := fun w hw ↦ by
      obtain ⟨j, hwj⟩ := mem_iUnion.mp (hW_cov ▸ mem_univ (⟨w, hw⟩ : Δ))
      exact ⟨j, hV_sub j ⟨w, hw⟩ (hW_cl j (subset_closure hwj)), ⟨w, hw⟩, subset_closure hwj, rfl⟩
    obtain ⟨w, hw, hall⟩ :=
      exists_mem_kkmSimplex_forall_mem_of_isClosed hC_closed (fun j ↦ (hW_ne j).image _) hcov
    have hwV : ∀ j : Fin (n + 1), (⟨w, hw⟩ : Δ) ∈ V j := fun j ↦ by
      rcases hall j with ⟨w', hw', heq⟩
      have hww' : w' = ⟨w, hw⟩ := Subtype.ext heq
      exact hW_cl j (hww' ▸ hw')
    have hcard := hVcard ⟨w, hw⟩
    rw [show {j : Fin (n + 1) | (⟨w, hw⟩ : Δ) ∈ V j} = univ from eq_univ_of_forall hwV,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega

private theorem widim_pi_unitInterval {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (n : ℕ) :
    Metric.widim ε (Fin n → Set.Icc (0 : ℝ) 1) = (n : ℕ∞) := by
  rcases lt_or_eq_of_le hε1 with hlt | rfl
  · exact Metric.widim_pi_Icc_const hε0 hlt n
  · exact widim_pi_unitInterval_one n

/-- Width dimension of the $l$-dimensional unit cube $[0, 1]^l$ with the supremum metric equals
$l$ for every $0 < \varepsilon \le 1$ and $l \ge 1$. -/
theorem lemma2_1_widim_unitCube {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {l : ℕ} (hl : 1 ≤ l) :
    Metric.widim ε (Fin l → Set.Icc (0 : ℝ) 1) = l := by
  cases l with
  | zero => omega
  | succ m => exact widim_pi_unitInterval hε0 hε1 (m + 1)

/-- At scale $\varepsilon = 2 > 1$, the $1$-dimensional unit cube $[0, 1]^1$ has diameter $1 < 2$
and therefore $\mathrm{Widim}_2([0, 1]^1) = 0 \ne 1$, showing necessity of $\varepsilon \le 1$. -/
theorem lemma2_1_counterexample_gt_one :
    (0 : ℝ) < 2 ∧ 1 ≤ (1 : ℕ) ∧
      Metric.widim 2 (Fin 1 → Set.Icc (0 : ℝ) 1) = 0 ∧
      Metric.widim 2 (Fin 1 → Set.Icc (0 : ℝ) 1) ≠ (1 : ℕ∞) := by
  have hf : Metric.IsEpsEmbedding 2
      (fun _ : Fin 1 → Set.Icc (0 : ℝ) 1 ↦ Unit.unit) := by
    refine ⟨continuous_const, fun x x' _ ↦ ?_⟩
    have hdist : dist x x' ≤ 1 := (dist_pi_le_iff zero_le_one).mpr fun i ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [(x i).2.2, (x' i).2.1], by linarith [(x' i).2.2, (x i).2.1]⟩
    linarith
  have hle : (Metric.widim 2 (Fin 1 → Set.Icc (0 : ℝ) 1) : WithBot ℕ∞) ≤ 0 :=
    (Metric.widim_le_coveringDim_of_isEpsEmbedding hf).trans
      (coveringDim_eq_zero_of_discreteTopology Unit).le
  have h0 : Metric.widim 2 (Fin 1 → Set.Icc (0 : ℝ) 1) = 0 :=
    nonpos_iff_eq_zero.mp (WithBot.coe_le_coe.mp hle)
  exact ⟨by norm_num, le_rfl, h0, by simp [h0]⟩

/-! ### 2. Signal Parameter Selection (`main.tex:510-515`) -/

/-- Rational and prime frequency parameters associated to an interval $[a, b]$ with $a < b$ and a
target mean dimension $0 < s < 2(b - a)$. -/
structure SignalParams (a b s : ℝ) where
  /-- Prime cyclic order $p \ge 2$. -/
  p : ℕ
  /-- Positive sub-block multiplicity $q \ge 1$. -/
  q : ℕ
  /-- Positive frequency margin $\varepsilon_0$. -/
  ε₀ : ℝ
  /-- Rational carrier frequency $c = m / p \in (a, a + \varepsilon_0 / 2)$. -/
  c : ℝ
  /-- Integer numerator $m$ of $c = m / p$, not divisible by $p$. -/
  m : ℤ
  /-- Primality of the cyclic order $p$. -/
  hp_prime : Nat.Prime p
  /-- Positivity of $q$. -/
  hq_pos : 1 ≤ q
  /-- Strict positivity of $\varepsilon_0$. -/
  hε₀_pos : 0 < ε₀
  /-- Upper bound $\varepsilon_0 < b - a$. -/
  hε₀_lt : ε₀ < b - a
  /-- Strict lower bound $s / 2 < q / p$. -/
  hqp_gt : s / 2 < (q : ℝ) / (p : ℝ)
  /-- Bandwidth margin $q / p + \varepsilon_0 < b - a$. -/
  hqp_lt : (q : ℝ) / (p : ℝ) + ε₀ < b - a
  /-- Carrier frequency lies strictly above $a$. -/
  hc_gt : a < c
  /-- Carrier frequency lies strictly below $a + \varepsilon_0 / 2$. -/
  hc_lt : c < a + ε₀ / 2
  /-- Rational representation $c = m / p$. -/
  hc_eq : c = (m : ℝ) / (p : ℝ)
  /-- Non-divisibility $p \nmid m$, ensuring injectivity of the carrier character on
  $\mathbb{Z}_p$. -/
  hm_ndvd : ¬ ((p : ℤ) ∣ m)

/-- The prime period $p$ in `SignalParams` satisfies $p \ge 2$. -/
theorem SignalParams.p_ge_two {a b s : ℝ} (P : SignalParams a b s) : 2 ≤ P.p :=
  P.hp_prime.two_le

/-- The prime period $p$ in `SignalParams` is strictly positive. -/
theorem SignalParams.p_pos {a b s : ℝ} (P : SignalParams a b s) : 0 < P.p :=
  P.hp_prime.pos

/-- `NeZero` witness for the prime period $p$ in `SignalParams`. -/
theorem SignalParams.neZero_p {a b s : ℝ} (P : SignalParams a b s) : NeZero P.p :=
  ⟨P.hp_prime.ne_zero⟩

/-- Asymptotic wildcard density $r = (s / 2) / (q / p)$ of the Toeplitz subshift tower. -/
def SignalParams.ratio {a b s : ℝ} (P : SignalParams a b s) : ℝ :=
  (s / 2) / ((P.q : ℝ) / (P.p : ℝ))

/-- Definitional equation for `SignalParams.ratio`. -/
theorem SignalParams.ratio_def {a b s : ℝ} (P : SignalParams a b s) :
    P.ratio = (s / 2) / ((P.q : ℝ) / (P.p : ℝ)) := by
  rfl

/-- Strict positivity $0 < r$ of `SignalParams.ratio` when $0 < s$. -/
theorem SignalParams.ratio_pos {a b s : ℝ} (P : SignalParams a b s) (hs0 : 0 < s) :
    0 < P.ratio := by
  rw [SignalParams.ratio_def]
  have hp : (0 : ℝ) < P.p := Nat.cast_pos.mpr P.p_pos
  have hqpos := P.hq_pos
  have hq : (0 : ℝ) < P.q := Nat.cast_pos.mpr (by omega)
  positivity

/-- Strict upper bound $r < 1$ for `SignalParams.ratio`. -/
theorem SignalParams.ratio_lt_one {a b s : ℝ} (P : SignalParams a b s) :
    P.ratio < 1 := by
  rw [SignalParams.ratio_def]
  have hp : (0 : ℝ) < P.p := Nat.cast_pos.mpr P.p_pos
  have hqpos := P.hq_pos
  have hq : (0 : ℝ) < P.q := Nat.cast_pos.mpr (by omega)
  exact (div_lt_one (div_pos hq hp)).mpr P.hqp_gt

/-- Exact dimension identity $2 q r / p = s$ for `SignalParams.ratio`. -/
theorem SignalParams.two_mul_q_mul_ratio_div_p {a b s : ℝ} (P : SignalParams a b s) :
    2 * (P.q : ℝ) * P.ratio / (P.p : ℝ) = s := by
  rw [SignalParams.ratio_def]
  have hp : (P.p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.hp_prime.ne_zero
  have hqpos := P.hq_pos
  have hq : (P.q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- Existence of admissible `SignalParams` for any $a < b$ and $0 < s < 2(b - a)$. -/
theorem exists_signalParams {a b s : ℝ} (hab : a < b) (hs0 : 0 < s) (hs : s < 2 * (b - a)) :
    Nonempty (SignalParams a b s) := by
  let ε₀ : ℝ := (b - a - s / 2) / 2
  have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; linarith
  have hε₀_lt : ε₀ < b - a := by dsimp [ε₀]; linarith
  have hgap : b - a - ε₀ - s / 2 = ε₀ := by dsimp [ε₀]; ring
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (Nat.ceil (4 / ε₀) + 2)
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
  have hpε₀ : 4 < (p : ℝ) * ε₀ := (div_lt_iff₀ hε₀_pos).mp <|
    (Nat.le_ceil (4 / ε₀)).trans_lt (by exact_mod_cast (by omega : Nat.ceil (4 / ε₀) < p))
  let q : ℕ := ⌊(p : ℝ) * (s / 2)⌋₊ + 1
  have hps_nn : 0 ≤ (p : ℝ) * (s / 2) := by positivity
  have hq_gt : (p : ℝ) * (s / 2) < (q : ℝ) := by
    dsimp [q]; exact_mod_cast Nat.lt_floor_add_one ((p : ℝ) * (s / 2))
  have hq_lt : (q : ℝ) < (p : ℝ) * (b - a - ε₀) := by
    have hfl : (⌊(p : ℝ) * (s / 2)⌋₊ : ℝ) ≤ (p : ℝ) * (s / 2) := Nat.floor_le hps_nn
    have hcast : (q : ℝ) = (⌊(p : ℝ) * (s / 2)⌋₊ : ℝ) + 1 := by dsimp [q]; push_cast; ring
    have hdiff : (p : ℝ) * (b - a - ε₀) - (p : ℝ) * (s / 2) = (p : ℝ) * ε₀ := by
      rw [← mul_sub, hgap]
    linarith
  have hqp_lt : (q : ℝ) / (p : ℝ) + ε₀ < b - a := by
    linarith [(div_lt_iff₀ hp_pos).mpr (by linarith : (q : ℝ) < (b - a - ε₀) * (p : ℝ))]
  let m₁ : ℤ := ⌊(p : ℝ) * a⌋ + 1
  have hm₁_gt : (p : ℝ) * a < (m₁ : ℝ) := by
    dsimp [m₁]; exact_mod_cast Int.lt_floor_add_one ((p : ℝ) * a)
  have hm₁_succ_lt : ((m₁ + 1 : ℤ) : ℝ) < (p : ℝ) * (a + ε₀ / 2) := by
    have hfl : (⌊(p : ℝ) * a⌋ : ℝ) ≤ (p : ℝ) * a := Int.floor_le ((p : ℝ) * a)
    have hcast : ((m₁ + 1 : ℤ) : ℝ) = (⌊(p : ℝ) * a⌋ : ℝ) + 2 := by dsimp [m₁]; push_cast; ring
    linarith
  let m : ℤ := if (p : ℤ) ∣ m₁ then m₁ + 1 else m₁
  have hm_ndvd : ¬ ((p : ℤ) ∣ m) := by
    dsimp [m]; split_ifs with hdvd
    · intro hdvd2
      have h1 : (p : ℤ) ∣ (m₁ + 1 - m₁) := dvd_sub hdvd2 hdvd
      rw [add_sub_cancel_left] at h1
      linarith [hp_prime.two_le, Nat.le_of_dvd one_pos (Int.natCast_dvd_natCast.mp h1)]
    · exact hdvd
  have hm_gt : (p : ℝ) * a < (m : ℝ) := by
    dsimp [m]; split_ifs; · push_cast; linarith
    · exact hm₁_gt
  have hm_lt : (m : ℝ) < (p : ℝ) * (a + ε₀ / 2) := by
    dsimp [m]; split_ifs; · exact hm₁_succ_lt
    · exact (show (m₁ : ℝ) ≤ ((m₁ + 1 : ℤ) : ℝ) by push_cast; linarith).trans_lt hm₁_succ_lt
  exact ⟨{
    p := p, q := q, ε₀ := ε₀, c := (m : ℝ) / (p : ℝ), m := m,
    hp_prime := hp_prime, hq_pos := by dsimp [q]; omega,
    hε₀_pos := hε₀_pos, hε₀_lt := hε₀_lt,
    hqp_gt := (lt_div_iff₀ hp_pos).mpr (by linarith), hqp_lt := hqp_lt,
    hc_gt := (lt_div_iff₀ hp_pos).mpr (by linarith),
    hc_lt := (div_lt_iff₀ hp_pos).mpr (by linarith),
    hc_eq := rfl, hm_ndvd := hm_ndvd }⟩

/-! ### 3. Alphabet `CubeAlphabet q`, Templates, Blocks, and Isometric Identification -/

/-- The compact cube alphabet $K = ([0, 1]^2)^q$ equipped with the supremum metric. -/
abbrev CubeAlphabet (q : ℕ) : Type :=
  Fin q → (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)

/-- Canonical all-zero element of `CubeAlphabet q`. -/
def cubeZero (q : ℕ) : CubeAlphabet q :=
  fun _ ↦ (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩)

/-- Coordinate evaluation of `cubeZero`. -/
@[simp]
theorem cubeZero_apply (q : ℕ) (i : Fin q) :
    cubeZero q i =
      (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) := by
  rfl

/-- Scoped `Inhabited` instance on `CubeAlphabet q` witnessed by `cubeZero q`. -/
scoped instance instInhabitedCubeAlphabet (q : ℕ) : Inhabited (CubeAlphabet q) :=
  ⟨cubeZero q⟩

private theorem dist_unitInterval_le_one (x y : Set.Icc (0 : ℝ) 1) : dist x y ≤ 1 := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith [x.2.2, y.2.1], by linarith [y.2.2, x.2.1]⟩

/-- Any two points of `CubeAlphabet q` have supremum distance at most $1$. -/
theorem dist_cubeAlphabet_le_one {q : ℕ} (x y : CubeAlphabet q) : dist x y ≤ 1 := by
  rw [dist_pi_le_iff zero_le_one]
  intro i
  rw [Prod.dist_eq]
  exact max_le (dist_unitInterval_le_one _ _) (dist_unitInterval_le_one _ _)

/-- The metric diameter of `CubeAlphabet q` is at most $1$. -/
theorem diam_cubeAlphabet_le_one (q : ℕ) :
    Metric.diam (Set.univ : Set (CubeAlphabet q)) ≤ 1 :=
  Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ dist_cubeAlphabet_le_one x y

private theorem exists_finset_densePalette (q m : ℕ) :
    ∃ F : Finset (CubeAlphabet q), cubeZero q ∈ F ∧
      (1 ≤ m → ∀ a : CubeAlphabet q, ∃ x ∈ F, dist a x ≤ 1 / (m : ℝ)) := by
  by_cases hm : 1 ≤ m
  · have hpos : (0 : ℝ) < 1 / (m : ℝ) := by
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      positivity
    obtain ⟨t, _, ht_fin, ht_cov⟩ :=
      Metric.finite_approx_of_totallyBounded (isCompact_univ (X := CubeAlphabet q)).totallyBounded
        (1 / (m : ℝ)) hpos
    refine ⟨insert (cubeZero q) ht_fin.toFinset, Finset.mem_insert_self _ _, fun _ a ↦ ?_⟩
    obtain ⟨x, hx_mem, hdist⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ a))
    exact ⟨x, Finset.mem_insert_of_mem (ht_fin.mem_toFinset.mpr hx_mem),
      (Metric.mem_ball.mp hdist).le⟩
  · exact ⟨{cubeZero q}, Finset.mem_singleton_self _, fun h ↦ absurd h hm⟩

/-- Finite $(1 / m)$-dense palette $P_m \subseteq K$ containing `cubeZero q`. -/
def densePalette (q m : ℕ) : Finset (CubeAlphabet q) :=
  Classical.choose (exists_finset_densePalette q m)

/-- `cubeZero q` always belongs to `densePalette q m`. -/
theorem cubeZero_mem_densePalette (q m : ℕ) : cubeZero q ∈ densePalette q m :=
  (Classical.choose_spec (exists_finset_densePalette q m)).1

/-- `densePalette q m` is always nonempty. -/
theorem densePalette_nonempty (q m : ℕ) : (densePalette q m).Nonempty :=
  ⟨cubeZero q, cubeZero_mem_densePalette q m⟩

/-- `densePalette q m` has positive cardinality. -/
theorem densePalette_card_pos (q m : ℕ) : 1 ≤ (densePalette q m).card :=
  Finset.card_pos.mpr (densePalette_nonempty q m)

/-- For $m \ge 1$, every symbol in `CubeAlphabet q` lies within distance $1 / m$ of some element
of `densePalette q m`. -/
theorem exists_mem_densePalette_dist_le {q m : ℕ} (hm : 1 ≤ m) (a : CubeAlphabet q) :
    ∃ x ∈ densePalette q m, dist a x ≤ 1 / (m : ℝ) :=
  (Classical.choose_spec (exists_finset_densePalette q m)).2 hm a

/-- Length-$N$ wildcard template over `CubeAlphabet q`, where `none` represents $\ast$. -/
abbrev Template (q N : ℕ) : Type :=
  Fin N → Option (CubeAlphabet q)

/-- Set of wildcard coordinates $x(N, \ast) = \{n \in \mathrm{Fin}\,N : x_n = \ast\}$. -/
def starFinset {q N : ℕ} (x : Template q N) : Finset (Fin N) :=
  Finset.univ.filter fun n ↦ x n = none

/-- Definitional equation for `starFinset`. -/
theorem starFinset_def {q N : ℕ} (x : Template q N) :
    starFinset x = Finset.univ.filter fun n ↦ x n = none := by
  rfl

/-- Membership in `starFinset x` holds iff the template coordinate is `none`. -/
@[simp]
theorem mem_starFinset_iff {q N : ℕ} {x : Template q N} {n : Fin N} :
    n ∈ starFinset x ↔ x n = none := by
  simp [starFinset_def]

/-- Block set $B(x) \subseteq K^N$ of words matching a template $x$ outside `starFinset x`. -/
def blockSet {q N : ℕ} (x : Template q N) : Set (Fin N → CubeAlphabet q) :=
  {a | ∀ n : Fin N, ∀ v : CubeAlphabet q, x n = some v → a n = v}

/-- Definitional equation for `blockSet`. -/
theorem blockSet_def {q N : ℕ} (x : Template q N) :
    blockSet x = {a | ∀ n : Fin N, ∀ v : CubeAlphabet q, x n = some v → a n = v} := by
  rfl

/-- Membership in `blockSet x`. -/
@[simp]
theorem mem_blockSet_iff {q N : ℕ} {x : Template q N} {a : Fin N → CubeAlphabet q} :
    a ∈ blockSet x ↔ ∀ n : Fin N, ∀ v : CubeAlphabet q, x n = some v → a n = v := by
  rfl

/-- Fills the wildcard coordinates `starFinset x` of a template `x` with an assignment `f`. -/
def fillTemplate {q N : ℕ} (x : Template q N) (f : starFinset x → CubeAlphabet q) :
    Fin N → CubeAlphabet q :=
  fun n ↦
    match h : x n with
    | some v => v
    | none => f ⟨n, mem_starFinset_iff.mpr h⟩

theorem fillTemplate_of_some {q N : ℕ} (x : Template q N)
    (f : starFinset x → CubeAlphabet q) {n : Fin N} {v : CubeAlphabet q} (hv : x n = some v) :
    fillTemplate x f n = v := by
  dsimp [fillTemplate]
  split
  · next w hw => exact Option.some.inj (hw.symm.trans hv)
  · next hnone => exact absurd hv (by simp [hnone])

theorem fillTemplate_of_none {q N : ℕ} (x : Template q N)
    (f : starFinset x → CubeAlphabet q) {n : Fin N} (hn : n ∈ starFinset x) :
    fillTemplate x f n = f ⟨n, hn⟩ := by
  have hnone : x n = none := mem_starFinset_iff.mp hn
  dsimp [fillTemplate]
  split
  · next w hw => exact absurd hw (by simp [hnone])
  · rfl

/-- Every filled template word belongs to `blockSet x`. -/
theorem fillTemplate_mem_blockSet {q N : ℕ} (x : Template q N)
    (f : starFinset x → CubeAlphabet q) :
    fillTemplate x f ∈ blockSet x :=
  fun _ _ hv ↦ fillTemplate_of_some x f hv

/-- `blockSet x` is closed in $K^N$. -/
theorem isClosed_blockSet {q N : ℕ} (x : Template q N) : IsClosed (blockSet x) := by
  have heq : blockSet x = ⋂ (n : Fin N) (v : CubeAlphabet q) (_ : x n = some v), {a | a n = v} := by
    ext a; simp [blockSet_def]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply n) continuous_const

/-- `blockSet x` is compact. -/
theorem isCompact_blockSet {q N : ℕ} (x : Template q N) : IsCompact (blockSet x) :=
  (isClosed_blockSet x).isCompact

/-- `blockSet x` is nonempty. -/
theorem nonempty_blockSet {q N : ℕ} (x : Template q N) : (blockSet x).Nonempty :=
  ⟨fillTemplate x fun _ ↦ cubeZero q, fillTemplate_mem_blockSet x _⟩

private def blockSetToProdIsometryEquiv {q N : ℕ} (x : Template q N) :
    blockSet x ≃ᵢ ((starFinset x × Fin q × Fin 2) → Set.Icc (0 : ℝ) 1) where
  toFun a idx :=
    if idx.2.2.1 = 0 then (a.1 idx.1.1 idx.2.1).1 else (a.1 idx.1.1 idx.2.1).2
  invFun g := ⟨fillTemplate x fun j r ↦ (g (j, r, 0), g (j, r, 1)), fillTemplate_mem_blockSet _ _⟩
  left_inv a := Subtype.ext <| funext fun n ↦ by
    dsimp only
    cases h : x n with
    | some v => rw [fillTemplate_of_some x _ h, a.2 n v h]
    | none =>
      rw [fillTemplate_of_none x _ (mem_starFinset_iff.mpr h)]
      funext r; exact Prod.ext rfl rfl
  right_inv g := funext fun ⟨j, r, c⟩ ↦ by
    dsimp only
    rw [fillTemplate_of_none x _ j.2]
    fin_cases c <;> rfl
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    apply le_antisymm
    · rw [dist_pi_le_iff dist_nonneg]
      rintro ⟨j, r, c⟩
      have h1 : dist (a.1 j.1 r) (b.1 j.1 r) ≤ dist a b :=
        (dist_le_pi_dist (a.1 j.1) (b.1 j.1) r).trans (dist_le_pi_dist a.1 b.1 j.1)
      rw [Prod.dist_eq] at h1
      fin_cases c
      · exact (le_max_left _ _).trans h1
      · exact (le_max_right _ _).trans h1
    · rw [Subtype.dist_eq, dist_pi_le_iff dist_nonneg]
      intro n
      cases h : x n with
      | some v => rw [a.2 n v h, b.2 n v h, dist_self]; exact dist_nonneg
      | none =>
        let j : starFinset x := ⟨n, mem_starFinset_iff.mpr h⟩
        rw [dist_pi_le_iff dist_nonneg]
        intro r; rw [Prod.dist_eq]
        let f := fun (a' : blockSet x) (idx : starFinset x × Fin q × Fin 2) ↦
          if idx.2.2.1 = 0 then (a'.1 idx.1.1 idx.2.1).1 else (a'.1 idx.1.1 idx.2.1).2
        exact max_le (dist_le_pi_dist (f a) (f b) (j, r, 0))
          (dist_le_pi_dist (f a) (f b) (j, r, 1))

private def piCongrLeftIso {α₁ α₂ β : Type*} [Fintype α₁] [Fintype α₂] [PseudoMetricSpace β]
    (e : α₁ ≃ α₂) : (α₁ → β) ≃ᵢ (α₂ → β) where
  toFun f a₂ := f (e.symm a₂)
  invFun g a₁ := g (e a₁)
  left_inv f := funext fun a₁ ↦ congrArg f (e.symm_apply_apply a₁)
  right_inv g := funext fun a₂ ↦ congrArg g (e.apply_symm_apply a₂)
  isometry_toFun := Isometry.of_dist_eq fun f g ↦ le_antisymm
    ((dist_pi_le_iff dist_nonneg).mpr fun a₂ ↦ dist_le_pi_dist f g (e.symm a₂))
    ((dist_pi_le_iff dist_nonneg).mpr fun a₁ ↦ by
      simpa using dist_le_pi_dist (fun a₂ ↦ f (e.symm a₂)) (fun a₂ ↦ g (e.symm a₂)) (e a₁))

/-- Isometric equivalence between `blockSet x` and $[0, 1]^{2 q |x(N, \ast)|}$. -/
def blockSetIsometryEquiv {q N : ℕ} (x : Template q N) :
    blockSet x ≃ᵢ (Fin (2 * q * (starFinset x).card) → Set.Icc (0 : ℝ) 1) := by
  have hcard : Fintype.card (starFinset x × Fin q × Fin 2) = 2 * q * (starFinset x).card := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_fin]
    ring
  exact (blockSetToProdIsometryEquiv x).trans (piCongrLeftIso (Fintype.equivFinOfCardEq hcard))

/-- Width dimension of `blockSet x` equals $2 q |x(N, \ast)|$ for $0 < \varepsilon \le 1$. -/
theorem widim_blockSet {q N : ℕ} (x : Template q N) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Metric.widim ε (blockSet x) = 2 * q * (starFinset x).card := by
  let e := blockSetIsometryEquiv x
  have h1 : Metric.widim ε (blockSet x) ≤
      Metric.widim ε (Fin (2 * q * (starFinset x).card) → Set.Icc (0 : ℝ) 1) :=
    Metric.widim_le_of_distanceIncreasing e.continuous fun a b ↦ (e.dist_eq a b).symm.le
  have h2 : Metric.widim ε (Fin (2 * q * (starFinset x).card) → Set.Icc (0 : ℝ) 1) ≤
      Metric.widim ε (blockSet x) :=
    Metric.widim_le_of_distanceIncreasing e.symm.continuous fun u v ↦ (e.symm.dist_eq u v).symm.le
  rw [le_antisymm h1 h2, widim_pi_unitInterval hε0 hε1]
  simp [Nat.cast_mul]

/-! ### 4. Inductive Toeplitz Subshift Tower `B_k, Y_k, Y` (`main.tex:543-626`) -/

private theorem card_filter_lt_val {N s : ℕ} (hs : s ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.1 < s).card = s := by
  let emb : Fin s ↪ Fin N :=
    ⟨fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 hs⟩, fun _ _ h ↦ Fin.ext (by simpa using h)⟩
  have heq :
      (Finset.univ.filter fun i : Fin N ↦ i.1 < s) =
        (Finset.univ : Finset (Fin s)).map emb := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hb ↦ ⟨⟨b.1, hb⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private theorem card_filter_count_lt {α : Type*} [LinearOrder α] (S : Finset α) {s : ℕ}
    (hs : s ≤ S.card) :
    (S.filter fun x ↦ (S.filter (· < x)).card < s).card = s := by
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  have hcount : ∀ i : Fin S.card, (S.filter (· < (e i).1)).card = i.1 := fun i ↦ by
    let emb : Fin S.card ↪ α := ⟨fun j ↦ (e j).1, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
    have heq : S.filter (· < (e i).1) = (Finset.Iio i).map emb := by
      ext y; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
      refine ⟨fun ⟨hyS, hlt⟩ ↦ ?_, fun ⟨j, hj, hjy⟩ ↦ hjy ▸ ⟨(e j).2, e.strictMono hj⟩⟩
      have hej : e (e.symm ⟨y, hyS⟩) = ⟨y, hyS⟩ := e.apply_symm_apply ⟨y, hyS⟩
      exact ⟨e.symm ⟨y, hyS⟩, e.lt_iff_lt.mp (by rw [hej]; exact hlt), congrArg Subtype.val hej⟩
    rw [heq, Finset.card_map, Fin.card_Iio]
  let emb₂ : Fin s ↪ α :=
    ⟨fun a ↦ (e ⟨a.1, lt_of_lt_of_le a.2 hs⟩).1,
      fun _ _ h ↦ Fin.ext (by simpa using e.injective (Subtype.ext h))⟩
  have heq₂ : (S.filter fun x ↦ (S.filter (· < x)).card < s) =
      (Finset.univ : Finset (Fin s)).map emb₂ := by
    ext y; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hyS, hlt⟩ ↦ ?_, fun ⟨a, hay⟩ ↦ hay ▸ ⟨(e _).2, ?_⟩⟩
    · let i : Fin S.card := e.symm ⟨y, hyS⟩
      have hei : e i = ⟨y, hyS⟩ := e.apply_symm_apply ⟨y, hyS⟩
      have hc := hcount i; rw [hei] at hc
      exact ⟨⟨i.1, lt_of_eq_of_lt hc.symm hlt⟩, congrArg Subtype.val hei⟩
    · have hc := hcount ⟨a.1, lt_of_lt_of_le a.2 hs⟩
      change (S.filter (· < (e ⟨a.1, lt_of_lt_of_le a.2 hs⟩).1)).card < s
      rw [hc]; exact a.2
  rw [heq₂, Finset.card_map, Finset.card_fin]

private structure TowerStep (q : ℕ) where
  N : ℕ
  mult : ℕ
  hN_pos : 0 < N
  tmpl : Template q N

private def step1Len (r : ℝ) : ℕ :=
  max (Nat.ceil (1 / r) + 1) (Nat.ceil (1 / (1 - r)) + 2)

private def step1StarTarget (r : ℝ) : ℕ := ⌊r * (step1Len r : ℝ)⌋₊ + 1

private def towerStep1 (q : ℕ) (r : ℝ) : TowerStep q where
  N := step1Len r
  mult := step1Len r
  hN_pos := by dsimp [step1Len]; omega
  tmpl i := if i.1 < step1StarTarget r then none else some (cubeZero q)

private def nextPaletteCount {q N : ℕ} (k : ℕ) (x : Template q N) : ℕ :=
  Fintype.card (starFinset x → densePalette q k)

private def nextPaletteEnum {q N : ℕ} (k : ℕ) (x : Template q N) :
    Fin (nextPaletteCount k x) ≃ (starFinset x → densePalette q k) :=
  (Fintype.equivFin (starFinset x → densePalette q k)).symm

private def nextMult {q : ℕ} (r : ℝ) (k : ℕ) (prev : TowerStep q) : ℕ :=
  let s_k := (starFinset prev.tmpl).card
  let M_k := nextPaletteCount k prev.tmpl
  Nat.ceil (((M_k * s_k + 2 : ℕ) : ℝ) / ((s_k : ℝ) - r * (prev.N : ℝ))) + M_k + 2

private def rawNextTemplate {q : ℕ} (r : ℝ) (k : ℕ) (prev : TowerStep q) :
    Template q (nextMult r k prev * prev.N) :=
  fun idx ↦
    let n_next := nextMult r k prev
    let M_k := nextPaletteCount k prev.tmpl
    let j := idx.1 / prev.N
    let l : Fin prev.N := ⟨idx.1 % prev.N, Nat.mod_lt idx.1 prev.hN_pos⟩
    if hj : j < n_next - M_k then
      prev.tmpl l
    else
      have hj_lt : j < n_next := (Nat.div_lt_iff_lt_mul prev.hN_pos).mpr idx.2
      have hM_le : M_k ≤ n_next := by dsimp [n_next, nextMult]; omega
      let t : Fin M_k := ⟨j - (n_next - M_k), by omega⟩
      if hl : l ∈ starFinset prev.tmpl then
        some ((nextPaletteEnum k prev.tmpl t ⟨l, hl⟩ : densePalette q k) : CubeAlphabet q)
      else
        prev.tmpl l

private def trimRightTemplate {q N : ℕ} (raw : Template q N) (s_target : ℕ) : Template q N :=
  fun idx ↦
    match raw idx with
    | some v => some v
    | none =>
      if ((Finset.Iio idx).filter fun m ↦ raw m = none).card < s_target then none
      else some (cubeZero q)

private def towerStepSucc {q : ℕ} (r : ℝ) (k : ℕ) (prev : TowerStep q) : TowerStep q :=
  let n_next := nextMult r k prev
  let N_next := n_next * prev.N
  { N := N_next
    mult := n_next
    hN_pos := Nat.mul_pos (by dsimp [n_next, nextMult]; omega) prev.hN_pos
    tmpl := trimRightTemplate (rawNextTemplate r k prev) (⌊r * (N_next : ℝ)⌋₊ + 1) }

private def towerStep (q : ℕ) (r : ℝ) : ℕ → TowerStep q
  | 0 => { N := 1, mult := 1, hN_pos := Nat.one_pos, tmpl := fun _ ↦ none }
  | 1 => towerStep1 q r
  | k + 2 => towerStepSucc r (k + 1) (towerStep q r (k + 1))

/-- Block length $N_k$ at level $k$ of the inductive Toeplitz subshift tower. -/
def stepLen (q : ℕ) (r : ℝ) (k : ℕ) : ℕ := (towerStep q r k).N

/-- Block multiplicity $n_k$ at level $k$ of the inductive Toeplitz subshift tower. -/
def stepMult (q : ℕ) (r : ℝ) (k : ℕ) : ℕ := (towerStep q r k).mult

/-- Template $x^{(k)} \in (\{\ast\} \cup K)^{N_k}$ at level $k$ of the Toeplitz subshift tower. -/
def stepTemplate (q : ℕ) (r : ℝ) (k : ℕ) : Template q (stepLen q r k) :=
  (towerStep q r k).tmpl

/-- Block set $B_k \subseteq K^{N_k}$ at level $k$ of the Toeplitz subshift tower. -/
def stepBlock (q : ℕ) (r : ℝ) (k : ℕ) : Set (Fin (stepLen q r k) → CubeAlphabet q) :=
  blockSet (stepTemplate q r k)

/-- Definitional equation for `stepBlock`. -/
theorem stepBlock_def (q : ℕ) (r : ℝ) (k : ℕ) :
    stepBlock q r k = blockSet (stepTemplate q r k) := by
  rfl

/-- Periodic subshift of $(K^{\mathbb{Z}}, \sigma)$ generated by shifts of periodic concatenations
of blocks from $B \subseteq K^N$. -/
def periodicSubshift {q N : ℕ} (B : Set (Fin N → CubeAlphabet q)) :
    Set (ℤ → CubeAlphabet q) :=
  {a | ∃ m : Fin N, ∀ j : ℤ, (fun i : Fin N ↦ a ((m : ℤ) + (i : ℤ) + j * (N : ℤ))) ∈ B}

/-- Definitional equation for `periodicSubshift`. -/
theorem periodicSubshift_def {q N : ℕ} (B : Set (Fin N → CubeAlphabet q)) :
    periodicSubshift B =
      {a | ∃ m : Fin N, ∀ j : ℤ, (fun i : Fin N ↦ a ((m : ℤ) + (i : ℤ) + j * (N : ℤ))) ∈ B} := by
  rfl

/-- Membership in `periodicSubshift B`. -/
@[simp]
theorem mem_periodicSubshift_iff {q N : ℕ} {B : Set (Fin N → CubeAlphabet q)}
    {a : ℤ → CubeAlphabet q} :
    a ∈ periodicSubshift B ↔
      ∃ m : Fin N, ∀ j : ℤ, (fun i : Fin N ↦ a ((m : ℤ) + (i : ℤ) + j * (N : ℤ))) ∈ B := by
  rfl

/-- Level-$k$ periodic subshift $Y_k \subseteq K^{\mathbb{Z}}$ of the Toeplitz tower. -/
def stepSubshift (q : ℕ) (r : ℝ) (k : ℕ) : Set (ℤ → CubeAlphabet q) :=
  periodicSubshift (stepBlock q r k)

/-- Definitional equation for `stepSubshift`. -/
theorem stepSubshift_def (q : ℕ) (r : ℝ) (k : ℕ) :
    stepSubshift q r k = periodicSubshift (stepBlock q r k) := by
  rfl

/-- The intersection subshift $Y = \bigcap_{k \ge 1} Y_k \subseteq K^{\mathbb{Z}}$. -/
def toeplitzSubshift (q : ℕ) (r : ℝ) : Set (ℤ → CubeAlphabet q) :=
  ⋂ k ∈ Set.Ici 1, stepSubshift q r k

/-- Definitional equation for `toeplitzSubshift`. -/
theorem toeplitzSubshift_def (q : ℕ) (r : ℝ) :
    toeplitzSubshift q r = ⋂ k ∈ Set.Ici 1, stepSubshift q r k := by
  rfl

/-- Membership in `toeplitzSubshift q r`. -/
@[simp]
theorem mem_toeplitzSubshift_iff {q : ℕ} {r : ℝ} {a : ℤ → CubeAlphabet q} :
    a ∈ toeplitzSubshift q r ↔ ∀ k : ℕ, 1 ≤ k → a ∈ stepSubshift q r k := by
  simp [toeplitzSubshift_def]

/-- Every block length $N_k$ is strictly positive. -/
theorem stepLen_pos (q : ℕ) (r : ℝ) (k : ℕ) : 0 < stepLen q r k := (towerStep q r k).hN_pos

/-- At level $0$, $N_0 = 1$. -/
@[simp]
theorem stepLen_zero (q : ℕ) (r : ℝ) : stepLen q r 0 = 1 := by rfl

private theorem towerStep_succ_eq (q : ℕ) (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    towerStep q r (k + 1) = towerStepSucc r k (towerStep q r k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- For $k \ge 2$, the block multiplicity satisfies $n_k \ge 2$. -/
theorem stepMult_ge_two (q : ℕ) (r : ℝ) {k : ℕ} (hk : 2 ≤ k) : 2 ≤ stepMult q r k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change 2 ≤ nextMult r (m + 1) (towerStep q r (m + 1)); dsimp [nextMult]; omega

/-- Multiplicative recurrence $N_{k+1} = n_{k+1} N_k$ for $k \ge 1$. -/
theorem stepLen_succ (q : ℕ) (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    stepLen q r (k + 1) = stepMult q r (k + 1) * stepLen q r k := by
  dsimp [stepLen, stepMult]; rw [towerStep_succ_eq q r hk]; rfl

/-- Linear lower bound $k \le N_k$ for all $k \in \mathbb{N}$. -/
theorem le_stepLen (q : ℕ) (r : ℝ) (k : ℕ) : k ≤ stepLen q r k := by
  induction k with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => dsimp [stepLen, towerStep, towerStep1, step1Len]; omega
    | succ l =>
      rw [stepLen_succ q r (by omega)]
      nlinarith [stepMult_ge_two q r (by omega : 2 ≤ l + 2), stepLen_pos q r (l + 1)]

/-- Block lengths $N_k$ diverge to $+\infty$ as $k \to \infty$. -/
theorem tendsto_stepLen_atTop (q : ℕ) (r : ℝ) : Tendsto (stepLen q r) atTop atTop :=
  tendsto_atTop_mono (le_stepLen q r) tendsto_id

private theorem rawNextTemplate_eq_none_iff {q : ℕ} (r : ℝ) (k : ℕ) (prev : TowerStep q)
    (idx : Fin (nextMult r k prev * prev.N)) :
    rawNextTemplate r k prev idx = none ↔
      idx.1 / prev.N < nextMult r k prev - nextPaletteCount k prev.tmpl ∧
        (⟨idx.1 % prev.N, Nat.mod_lt idx.1 prev.hN_pos⟩ : Fin prev.N) ∈ starFinset prev.tmpl := by
  dsimp [rawNextTemplate]
  split_ifs with hj hl
  · simp [hj]
  · simp [hj]
  · exact ⟨fun h ↦ (hl (mem_starFinset_iff.mpr h)).elim, fun h ↦ (hj h.1).elim⟩

private theorem card_starFinset_rawNextTemplate {q : ℕ} (r : ℝ) (k : ℕ) (prev : TowerStep q) :
    (starFinset (rawNextTemplate r k prev)).card =
      (nextMult r k prev - nextPaletteCount k prev.tmpl) * (starFinset prev.tmpl).card := by
  let n_free := nextMult r k prev - nextPaletteCount k prev.tmpl
  have hle_mult : n_free ≤ nextMult r k prev := Nat.sub_le _ _
  have hcard : (Finset.univ : Finset (Fin n_free × starFinset prev.tmpl)).card =
      (starFinset (rawNextTemplate r k prev)).card := by
    refine Finset.card_bij
      (fun (p : Fin n_free × starFinset prev.tmpl) _ ↦
        (⟨p.1.1 * prev.N + p.2.1.1, by
          have h1 : (p.1.1 + 1) * prev.N ≤ nextMult r k prev * prev.N :=
            Nat.mul_le_mul_right prev.N (by omega)
          linarith [p.2.1.2]⟩ : Fin (nextMult r k prev * prev.N)))
      (fun p _ ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun idx hidx ↦ ?_)
    · rw [mem_starFinset_iff, rawNextTemplate_eq_none_iff]
      have hdiv : (p.1.1 * prev.N + p.2.1.1) / prev.N = p.1.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ prev.hN_pos, Nat.div_eq_of_lt p.2.1.2, zero_add]
      have hmod : (p.1.1 * prev.N + p.2.1.1) % prev.N = p.2.1.1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.1.2]
      refine ⟨by rw [hdiv]; exact p.1.2, ?_⟩
      convert p.2.2 using 1; exact Fin.ext hmod
    · have hval : p₁.1.1 * prev.N + p₁.2.1.1 = p₂.1.1 * prev.N + p₂.2.1.1 := congrArg Fin.val h
      have hdiv₁ : (p₁.1.1 * prev.N + p₁.2.1.1) / prev.N = p₁.1.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ prev.hN_pos,
          Nat.div_eq_of_lt p₁.2.1.2, zero_add]
      have hdiv₂ : (p₂.1.1 * prev.N + p₂.2.1.1) / prev.N = p₂.1.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ prev.hN_pos,
          Nat.div_eq_of_lt p₂.2.1.2, zero_add]
      have hj : p₁.1.1 = p₂.1.1 := by rw [← hdiv₁, hval, hdiv₂]
      exact Prod.ext (Fin.ext hj) (Subtype.ext (Fin.ext (by rw [hj] at hval; omega)))
    · rw [mem_starFinset_iff, rawNextTemplate_eq_none_iff] at hidx
      exact ⟨(⟨idx.1 / prev.N, hidx.1⟩, ⟨⟨idx.1 % prev.N, Nat.mod_lt idx.1 prev.hN_pos⟩, hidx.2⟩),
        Finset.mem_univ _, Fin.ext (by dsimp; rw [Nat.mul_comm, Nat.div_add_mod])⟩
  rw [← hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]

private theorem card_starFinset_trimRightTemplate {q N : ℕ} (raw : Template q N) {s_target : ℕ}
    (hs : s_target ≤ (starFinset raw).card) :
    (starFinset (trimRightTemplate raw s_target)).card = s_target := by
  have heq : starFinset (trimRightTemplate raw s_target) =
      (starFinset raw).filter fun idx ↦ ((starFinset raw).filter (· < idx)).card < s_target := by
    ext idx
    simp only [mem_starFinset_iff, Finset.mem_filter, trimRightTemplate]
    cases h : raw idx with
    | some v => simp
    | none =>
      have hfilt : ((Finset.Iio idx).filter fun m ↦ raw m = none) =
          (starFinset raw).filter (· < idx) := by ext m; simp [mem_starFinset_iff, and_comm]
      simp [hfilt]
  rw [heq, card_filter_count_lt (starFinset raw) hs]

private theorem stepStar_card_eq_floor_add_one (q : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ r * (stepLen q r k : ℝ) ∧
      (starFinset (stepTemplate q r k)).card = ⌊r * (stepLen q r k : ℝ)⌋₊ + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    have h1mr : 0 < 1 - r := sub_pos.mpr hr1
    have hN1_r : 1 / r < (step1Len r : ℝ) := (Nat.le_ceil (1 / r)).trans_lt <| by
      exact_mod_cast (by dsimp [step1Len]; omega : Nat.ceil (1 / r) < step1Len r)
    have hrN1 : 1 < r * (step1Len r : ℝ) := by linarith [(div_lt_iff₀ hr0).mp hN1_r]
    have hN1_1mr : 1 / (1 - r) ≤ (step1Len r : ℝ) - 2 := by
      have hle : (Nat.ceil (1 / (1 - r)) : ℝ) + 2 ≤ (step1Len r : ℝ) := by
        exact_mod_cast (by dsimp [step1Len]; omega : Nat.ceil (1 / (1 - r)) + 2 ≤ step1Len r)
      linarith [Nat.le_ceil (1 / (1 - r))]
    have hrN1_lt : r * (step1Len r : ℝ) + 1 < (step1Len r : ℝ) := by
      have hmul : 1 ≤ ((step1Len r : ℝ) - 2) * (1 - r) := (div_le_iff₀ h1mr).mp hN1_1mr
      nlinarith
    have hs1_le : step1StarTarget r ≤ step1Len r := by
      have hfl : (⌊r * (step1Len r : ℝ)⌋₊ : ℝ) ≤ r * (step1Len r : ℝ) :=
        Nat.floor_le (by positivity)
      have hcast_lt : (step1StarTarget r : ℝ) < (step1Len r : ℝ) := by
        dsimp [step1StarTarget]; push_cast; linarith
      exact Nat.le_of_lt (Nat.cast_lt.mp hcast_lt)
    refine ⟨hrN1.le, ?_⟩
    change (starFinset (towerStep1 q r).tmpl).card = step1StarTarget r
    have hfilt : starFinset (towerStep1 q r).tmpl =
        Finset.univ.filter (fun i : Fin (towerStep1 q r).N ↦ i.1 < step1StarTarget r) := by
      ext i
      rw [mem_starFinset_iff, Finset.mem_filter]
      dsimp [towerStep1]
      split_ifs with h
      · exact ⟨fun _ ↦ ⟨Finset.mem_univ _, h⟩, fun _ ↦ rfl⟩
      · exact ⟨fun hnone ↦ absurd hnone (by simp), fun ⟨_, hlt⟩ ↦ absurd hlt h⟩
    rw [hfilt]
    exact card_filter_lt_val hs1_le
  | succ m ih =>
    rcases ih with ⟨hrNk, hsk_eq⟩
    let prev := towerStep q r (m + 1)
    let s_k := (starFinset prev.tmpl).card
    let M_k := nextPaletteCount (m + 1) prev.tmpl
    let n_next := nextMult r (m + 1) prev
    let N_next := n_next * prev.N
    have hn_ge2 : (2 : ℝ) ≤ (n_next : ℝ) := by
      exact_mod_cast (show 2 ≤ n_next by dsimp [n_next, nextMult]; omega)
    have hrN_next : 1 ≤ r * (N_next : ℝ) := by
      have hprod : (N_next : ℝ) = (n_next : ℝ) * (prev.N : ℝ) := by dsimp [N_next]; push_cast; rfl
      have hmul1 : 1 ≤ r * (prev.N : ℝ) := hrNk
      have hmul2 : r * (prev.N : ℝ) ≤ (n_next : ℝ) * (r * (prev.N : ℝ)) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      rw [hprod]; linarith
    have hsk_gt : r * (prev.N : ℝ) < (s_k : ℝ) := by
      change r * (prev.N : ℝ) < ((starFinset (stepTemplate q r (m + 1))).card : ℝ)
      rw [hsk_eq]; exact_mod_cast Nat.lt_floor_add_one (r * (prev.N : ℝ))
    have hδ_pos : 0 < (s_k : ℝ) - r * (prev.N : ℝ) := sub_pos.mpr hsk_gt
    have hmul_gt : ((M_k * s_k + 2 : ℕ) : ℝ) < (n_next : ℝ) * ((s_k : ℝ) - r * (prev.N : ℝ)) :=
      (div_lt_iff₀ hδ_pos).mp <| (Nat.le_ceil _).trans_lt <| by
        exact_mod_cast (by dsimp [n_next, nextMult, M_k, s_k]; omega :
          Nat.ceil (((M_k * s_k + 2 : ℕ) : ℝ) / ((s_k : ℝ) - r * (prev.N : ℝ))) < n_next)
    have hM_le : M_k ≤ n_next := by dsimp [n_next, nextMult]; omega
    have hs_next_le : ⌊r * (N_next : ℝ)⌋₊ + 1 ≤ (n_next - M_k) * s_k := by
      have hcast1 : (((n_next - M_k) * s_k : ℕ) : ℝ) = ((n_next : ℝ) - (M_k : ℝ)) * (s_k : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_sub hM_le]
      have hcast2 : ((M_k * s_k + 2 : ℕ) : ℝ) = (M_k : ℝ) * (s_k : ℝ) + 2 := by push_cast; ring
      have hcast3 : (N_next : ℝ) = (n_next : ℝ) * (prev.N : ℝ) := by dsimp [N_next]; push_cast; rfl
      have hfl : (⌊r * (N_next : ℝ)⌋₊ : ℝ) ≤ r * (N_next : ℝ) := Nat.floor_le (by positivity)
      have hlin : r * (N_next : ℝ) + 2 < ((n_next : ℝ) - (M_k : ℝ)) * (s_k : ℝ) := by
        rw [hcast3]; nlinarith
      refine Nat.le_of_lt <| Nat.cast_lt (α := ℝ) |>.mp ?_
      rw [hcast1]; push_cast; linarith
    refine ⟨hrN_next, ?_⟩
    change (starFinset (trimRightTemplate (rawNextTemplate r (m + 1) prev)
      (⌊r * (N_next : ℝ)⌋₊ + 1))).card = ⌊r * (N_next : ℝ)⌋₊ + 1
    rw [card_starFinset_trimRightTemplate]
    rwa [card_starFinset_rawNextTemplate]

/-- Strict lower bound $r < |x^{(k)}(N_k, \ast)| / N_k$ on the wildcard proportion for $k \ge 1$. -/
theorem stepStar_ratio_gt (q : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    r < ((starFinset (stepTemplate q r k)).card : ℝ) / (stepLen q r k : ℝ) := by
  have hN : (0 : ℝ) < stepLen q r k := Nat.cast_pos.mpr (stepLen_pos q r k)
  rw [(stepStar_card_eq_floor_add_one q hr0 hr1 hk).2, lt_div_iff₀ hN]
  exact_mod_cast Nat.lt_floor_add_one (r * (stepLen q r k : ℝ))

/-- Upper bound $|x^{(k)}(N_k, \ast)| / N_k \le r + 1 / N_k$ on the wildcard proportion for
$k \ge 1$. -/
theorem stepStar_ratio_le (q : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    ((starFinset (stepTemplate q r k)).card : ℝ) / (stepLen q r k : ℝ) ≤
      r + 1 / (stepLen q r k : ℝ) := by
  have hN : (0 : ℝ) < stepLen q r k := Nat.cast_pos.mpr (stepLen_pos q r k)
  rw [(stepStar_card_eq_floor_add_one q hr0 hr1 hk).2, div_le_iff₀ hN]
  have hfl : (⌊r * (stepLen q r k : ℝ)⌋₊ : ℝ) ≤ r * (stepLen q r k : ℝ) :=
    Nat.floor_le (by positivity)
  have hrhs : (r + 1 / (stepLen q r k : ℝ)) * (stepLen q r k : ℝ) =
      r * (stepLen q r k : ℝ) + 1 := by field_simp
  rw [hrhs]; push_cast; linarith

private theorem trimRightTemplate_of_eq_some {q N : ℕ} (raw : Template q N) (s_target : ℕ)
    (idx : Fin N) (v : CubeAlphabet q) (h : raw idx = some v) :
    trimRightTemplate raw s_target idx = some v := by
  simp [trimRightTemplate, h]

/-- Prefix preservation: for $k \ge 1$ and $0 < r < 1$, the first $N_k$ coordinates of
$x^{(k+1)}$ coincide identically with $x^{(k)}$. -/
theorem stepTemplate_prefix (q : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {k : ℕ} (hk : 1 ≤ k)
    (i : Fin (stepLen q r k)) :
    stepTemplate q r (k + 1)
      ⟨i.1, by
        rw [stepLen_succ q r hk]
        have hm : 1 ≤ stepMult q r (k + 1) := le_trans (by omega) (stepMult_ge_two q r (by omega))
        exact lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ hm)⟩ =
      stepTemplate q r k i := by
  obtain ⟨m_k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rcases stepStar_card_eq_floor_add_one q hr0 hr1 (by omega : 1 ≤ m_k + 1) with ⟨hrNk, hsk⟩
  let prev := towerStep q r (m_k + 1)
  have hsk_lt : (starFinset prev.tmpl).card <
      ⌊r * ((nextMult r (m_k + 1) prev * prev.N : ℕ) : ℝ)⌋₊ + 1 := by
    have hM_pos : 1 ≤ nextPaletteCount (m_k + 1) prev.tmpl := by
      dsimp [nextPaletteCount]
      have _ : Nonempty (densePalette q (m_k + 1)) := (densePalette_nonempty q (m_k + 1)).to_subtype
      exact Fintype.card_pos
    have hmult : (3 : ℝ) ≤ (nextMult r (m_k + 1) prev : ℝ) := by
      exact_mod_cast (show 3 ≤ nextMult r (m_k + 1) prev by dsimp [nextMult]; omega)
    have hfl : (⌊r * (prev.N : ℝ)⌋₊ : ℝ) ≤ r * (prev.N : ℝ) := Nat.floor_le (by positivity)
    have h1 : 1 ≤ r * (prev.N : ℝ) := hrNk
    have hmul_le : 3 * (r * (prev.N : ℝ)) ≤ (nextMult r (m_k + 1) prev : ℝ) * (r * (prev.N : ℝ)) :=
      mul_le_mul_of_nonneg_right hmult (by positivity)
    have hgt : r * ((nextMult r (m_k + 1) prev * prev.N : ℕ) : ℝ) <
        ((⌊r * ((nextMult r (m_k + 1) prev * prev.N : ℕ) : ℝ)⌋₊ : ℝ) + 1) :=
      Nat.lt_floor_add_one (r * ((nextMult r (m_k + 1) prev * prev.N : ℕ) : ℝ))
    have hcast : ((nextMult r (m_k + 1) prev * prev.N : ℕ) : ℝ) =
        (nextMult r (m_k + 1) prev : ℝ) * (prev.N : ℝ) := by push_cast; rfl
    have hreal : ((starFinset prev.tmpl).card : ℝ) <
        ((⌊r * ((nextMult r (m_k + 1) prev * prev.N : ℕ) : ℝ)⌋₊ : ℝ) + 1) := by
      have hsk_real : ((starFinset prev.tmpl).card : ℝ) = (⌊r * (prev.N : ℝ)⌋₊ : ℝ) + 1 := by
        exact_mod_cast hsk
      rw [hsk_real]
      have hrp : r * ((nextMult r (m_k + 1) prev * prev.N : ℕ) : ℝ) =
          (nextMult r (m_k + 1) prev : ℝ) * (r * (prev.N : ℝ)) := by rw [hcast]; ring
      linarith
    exact Nat.cast_lt (α := ℝ) |>.mp (by
      push_cast; rw [hcast] at hreal; exact hreal)
  have h_raw_lt : ∀ u : Fin (nextMult r (m_k + 1) prev * prev.N), (hu : u.1 < prev.N) →
      rawNextTemplate r (m_k + 1) prev u = prev.tmpl ⟨u.1, hu⟩ := fun u hu ↦ by
    dsimp [rawNextTemplate]
    have hdiv : u.1 / prev.N = 0 := Nat.div_eq_of_lt hu
    have hfree : 0 < nextMult r (m_k + 1) prev - nextPaletteCount (m_k + 1) prev.tmpl := by
      dsimp [nextMult]; omega
    split_ifs with hj hl
    · exact congrArg prev.tmpl (Fin.ext (Nat.mod_eq_of_lt hu))
    · exfalso; exact hj (by omega)
    · exact congrArg prev.tmpl (Fin.ext (Nat.mod_eq_of_lt hu))
  let idx : Fin (nextMult r (m_k + 1) prev * prev.N) :=
    ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_mul_of_pos_left _ (by dsimp [nextMult]; omega))⟩
  change trimRightTemplate (rawNextTemplate r (m_k + 1) prev)
    (⌊r * ((nextMult r (m_k + 1) prev * prev.N : ℕ) : ℝ)⌋₊ + 1) idx = prev.tmpl i
  have hraw_idx : rawNextTemplate r (m_k + 1) prev idx = prev.tmpl i := h_raw_lt idx i.2
  dsimp [trimRightTemplate]
  cases hxi : prev.tmpl i with
  | some v => simp [hraw_idx, hxi]
  | none =>
    simp only [hraw_idx, hxi]
    refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ?_)
    refine lt_of_le_of_lt ?_ hsk_lt
    refine Finset.card_le_card_of_injOn
      (fun u : Fin (nextMult r (m_k + 1) prev * prev.N) ↦
        (⟨u.1 % prev.N, Nat.mod_lt u.1 prev.hN_pos⟩ : Fin prev.N))
      (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iio] at hu
      have hu_lt : u.1 < prev.N := lt_trans hu.1 i.2
      rw [Finset.mem_coe, mem_starFinset_iff]
      have h1 := h_raw_lt u hu_lt
      rw [hu.2] at h1
      convert h1.symm using 2
      exact Fin.ext (Nat.mod_eq_of_lt hu_lt)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Iio] at hu₁ hu₂
      have h1 : u₁.1 % prev.N = u₁.1 := Nat.mod_eq_of_lt (lt_trans hu₁.1 i.2)
      have h2 : u₂.1 % prev.N = u₂.1 := Nat.mod_eq_of_lt (lt_trans hu₂.1 i.2)
      exact Fin.ext (by linarith [congrArg Fin.val heq])

/-- Every subblock of length $N_k$ inside any word $a \in B_{k+1}$ belongs to $B_k$ ($k \ge 1$). -/
theorem stepBlock_subblock_mem (q : ℕ) (r : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {a : Fin (stepLen q r (k + 1)) → CubeAlphabet q} (ha : a ∈ stepBlock q r (k + 1))
    {j : ℕ} (hj : j < stepMult q r (k + 1)) :
    (fun i : Fin (stepLen q r k) ↦
      a ⟨j * stepLen q r k + i.1, by
        rw [stepLen_succ q r hk]
        have h1 : (j + 1) * stepLen q r k ≤ stepMult q r (k + 1) * stepLen q r k :=
          Nat.mul_le_mul_right _ (by omega)
        linarith [i.2]⟩) ∈ stepBlock q r k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  intro i v hvi
  let prev := towerStep q r (m + 1)
  have hj' : j < nextMult r (m + 1) prev := hj
  let i' : Fin prev.N := i
  let idx : Fin (nextMult r (m + 1) prev * prev.N) := ⟨j * prev.N + i'.1, by
    have h1 : (j + 1) * prev.N ≤ nextMult r (m + 1) prev * prev.N :=
      Nat.mul_le_mul_right _ (by omega)
    linarith [i'.2]⟩
  have hraw : rawNextTemplate r (m + 1) prev idx = some v := by
    dsimp [rawNextTemplate]
    have hmod : (⟨idx.1 % prev.N, Nat.mod_lt idx.1 prev.hN_pos⟩ : Fin prev.N) = i' := by
      refine Fin.ext ?_; dsimp [idx]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i'.2]
    split_ifs with h1 h2
    · rw [hmod]; exact hvi
    · rw [hmod, mem_starFinset_iff] at h2
      change prev.tmpl i' = some v at hvi; rw [hvi] at h2; cases h2
    · rw [hmod]; exact hvi
  exact ha idx v (trimRightTemplate_of_eq_some _ _ idx v hraw)

/-- Suffix rigidity: for $k \ge 2$, every coordinate in $[N_k - N_{k-1}, N_k - 1]$ of $x^{(k)}$
is non-wildcard (`isSome`). -/
theorem stepTemplate_suffix_isSome (q : ℕ) (r : ℝ) {k : ℕ} (hk : 2 ≤ k)
    (i : Fin (stepLen q r k)) (hi : stepLen q r k - stepLen q r (k - 1) ≤ i.1) :
    (stepTemplate q r k i).isSome = true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let prev := towerStep q r (m + 1)
  have hM_pos : 1 ≤ nextPaletteCount (m + 1) prev.tmpl := by
    dsimp [nextPaletteCount]
    have _ : Nonempty (densePalette q (m + 1)) := (densePalette_nonempty q (m + 1)).to_subtype
    exact Fintype.card_pos
  have hi_ge : (nextMult r (m + 1) prev - nextPaletteCount (m + 1) prev.tmpl) * prev.N ≤ i.1 := by
    have hsub : nextMult r (m + 1) prev - nextPaletteCount (m + 1) prev.tmpl ≤
        nextMult r (m + 1) prev - 1 := by omega
    have hlen : stepLen q r (m + 2) - stepLen q r (m + 1) =
        (nextMult r (m + 1) prev - 1) * prev.N := by
      change nextMult r (m + 1) prev * prev.N - prev.N = _; rw [Nat.sub_one_mul]
    exact le_trans (Nat.mul_le_mul_right prev.N hsub) (by simpa [hlen] using hi)
  have hraw_ne : rawNextTemplate r (m + 1) prev i ≠ none := fun hnone ↦ by
    have hlt := ((rawNextTemplate_eq_none_iff r (m + 1) prev i).mp hnone).1
    have := (Nat.div_lt_iff_lt_mul prev.hN_pos).mp hlt
    omega
  change (trimRightTemplate (rawNextTemplate r (m + 1) prev) _ i).isSome = true
  dsimp [trimRightTemplate]
  cases h : rawNextTemplate r (m + 1) prev i with
  | none => exact absurd h hraw_ne
  | some v => rfl

/-- Suffix agreement: for $k \ge 2$, any two blocks $a, b \in B_k$ agree on
$[N_k - N_{k-1}, N_k - 1]$. -/
theorem stepBlock_suffix_eq (q : ℕ) (r : ℝ) {k : ℕ} (hk : 2 ≤ k)
    {a b : Fin (stepLen q r k) → CubeAlphabet q}
    (ha : a ∈ stepBlock q r k) (hb : b ∈ stepBlock q r k)
    (i : Fin (stepLen q r k)) (hi : stepLen q r k - stepLen q r (k - 1) ≤ i.1) :
    a i = b i := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (stepTemplate_suffix_isSome q r hk i hi)
  rw [ha i v hv, hb i v hv]

/-- Palette approximation: for $k \ge 1$ and $b \in B_k$, there exists $1 \le j < n_{k+1}$ such
that every $a \in B_{k+1}$ approximates $b$ uniformly within $1 / k$ on its $j$-th subblock. -/
theorem exists_stepBlock_approx (q : ℕ) (r : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {b : Fin (stepLen q r k) → CubeAlphabet q} (hb : b ∈ stepBlock q r k) :
    ∃ j : Fin (stepMult q r (k + 1)), 1 ≤ j.1 ∧
      ∀ a ∈ stepBlock q r (k + 1), ∀ i : Fin (stepLen q r k),
        dist (a ⟨j.1 * stepLen q r k + i.1, by
          rw [stepLen_succ q r hk]
          have h1 : (j.1 + 1) * stepLen q r k ≤ stepMult q r (k + 1) * stepLen q r k :=
            Nat.mul_le_mul_right _ j.2
          linarith [i.2]⟩) (b i) ≤ 1 / (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let prev := towerStep q r (m + 1)
  let b' : Fin prev.N → CubeAlphabet q := b
  let g : starFinset prev.tmpl → densePalette q (m + 1) := fun l ↦
    ⟨Classical.choose (exists_mem_densePalette_dist_le (by omega : 1 ≤ m + 1) (b' l.1)),
      (Classical.choose_spec (exists_mem_densePalette_dist_le (by omega : 1 ≤ m + 1) (b' l.1))).1⟩
  have hg_dist : ∀ l : starFinset prev.tmpl, dist (b' l.1) (g l).1 ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
    fun l ↦
      (Classical.choose_spec (exists_mem_densePalette_dist_le (by omega : 1 ≤ m + 1) (b' l.1))).2
  let t : Fin (nextPaletteCount (m + 1) prev.tmpl) := (nextPaletteEnum (m + 1) prev.tmpl).symm g
  have ht_eq : nextPaletteEnum (m + 1) prev.tmpl t = g :=
    (nextPaletteEnum (m + 1) prev.tmpl).apply_symm_apply g
  let n_next := nextMult r (m + 1) prev
  let M_k := nextPaletteCount (m + 1) prev.tmpl
  have hM_le : M_k + 2 ≤ n_next := by dsimp [n_next, nextMult, M_k]; omega
  have ht_lt : t.1 < M_k := t.2
  let j_nat : ℕ := (n_next - M_k) + t.1
  have hj_lt : j_nat < stepMult q r (m + 1 + 1) := by
    change j_nat < n_next
    dsimp [j_nat]; omega
  refine ⟨⟨j_nat, hj_lt⟩, by dsimp [j_nat]; omega, fun a ha i ↦ ?_⟩
  let i' : Fin prev.N := i
  let idx : Fin (n_next * prev.N) := ⟨j_nat * prev.N + i'.1, by
    have h1 : (j_nat + 1) * prev.N ≤ n_next * prev.N :=
      Nat.mul_le_mul_right _ (by dsimp [j_nat]; omega)
    linarith [i'.2]⟩
  have hdiv : idx.1 / prev.N = j_nat := by
    dsimp [idx]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ prev.hN_pos, Nat.div_eq_of_lt i'.2, zero_add]
  have hmod : (⟨idx.1 % prev.N, Nat.mod_lt idx.1 prev.hN_pos⟩ : Fin prev.N) = i' := by
    refine Fin.ext ?_; dsimp [idx]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i'.2]
  by_cases hi : i' ∈ starFinset prev.tmpl
  · have hraw : rawNextTemplate r (m + 1) prev idx = some (g ⟨i', hi⟩).1 := by
      dsimp [rawNextTemplate]
      split_ifs with h1 h2
      · exfalso; rw [hdiv] at h1; dsimp [j_nat] at h1; omega
      · congr 1
        refine congrArg Subtype.val ?_
        have ht_val : idx.1 / prev.N - (n_next - M_k) = t.1 := by
          rw [hdiv]; dsimp [j_nat]; omega
        have heq1 : nextPaletteEnum (m + 1) prev.tmpl
            ⟨idx.1 / prev.N - (n_next - M_k), by omega⟩ = g := by
          have : (⟨idx.1 / prev.N - (n_next - M_k), by omega⟩ : Fin M_k) = t := Fin.ext ht_val
          rw [this, ht_eq]
        exact (congrFun heq1 ⟨⟨idx.1 % prev.N, Nat.mod_lt idx.1 prev.hN_pos⟩, h2⟩).trans
          (congrArg g (Subtype.ext hmod))
      · exact absurd (by rwa [hmod] : _ ∈ starFinset prev.tmpl) h2
    have ha_eq : a idx = (g ⟨i', hi⟩).1 :=
      ha idx _ (trimRightTemplate_of_eq_some _ _ idx _ hraw)
    change dist (a idx) (b' i') ≤ 1 / ((m + 1 : ℕ) : ℝ)
    rw [ha_eq, dist_comm]; exact hg_dist ⟨i', hi⟩
  · obtain ⟨v, hv⟩ : ∃ v, prev.tmpl i' = some v := by
      cases h : prev.tmpl i' with
      | none => exact False.elim (hi (mem_starFinset_iff.mpr h))
      | some v => exact ⟨v, rfl⟩
    have hraw : rawNextTemplate r (m + 1) prev idx = some v := by
      dsimp [rawNextTemplate]
      split_ifs with h1 h2
      · rw [hmod, hv]
      · exact absurd (by rwa [← hmod] : i' ∈ starFinset prev.tmpl) hi
      · rw [hmod, hv]
    have ha_eq : a idx = v := ha idx v (trimRightTemplate_of_eq_some _ _ idx v hraw)
    have hb_eq : b' i' = v := hb i' v hv
    change dist (a idx) (b' i') ≤ 1 / ((m + 1 : ℕ) : ℝ)
    rw [ha_eq, hb_eq, dist_self]; positivity

/-- Closedness of `periodicSubshift B` whenever `B` is closed. -/
theorem isClosed_periodicSubshift {q N : ℕ} {B : Set (Fin N → CubeAlphabet q)}
    (hB : IsClosed B) : IsClosed (periodicSubshift B) := by
  have heq : periodicSubshift B =
      ⋃ m : Fin N, ⋂ j : ℤ,
        (fun a : ℤ → CubeAlphabet q ↦
          fun i : Fin N ↦ a ((m : ℤ) + (i : ℤ) + j * (N : ℤ))) ⁻¹' B := by
    ext a; simp [periodicSubshift_def]
  rw [heq]
  refine isClosed_iUnion_of_finite fun m ↦ isClosed_iInter fun j ↦ hB.preimage ?_
  exact continuous_pi fun i ↦
    (continuous_apply ((m : ℤ) + (i : ℤ) + j * (N : ℤ)) :
      Continuous fun a : ℤ → CubeAlphabet q ↦ _)

/-- Each level-$k$ periodic subshift $Y_k$ is closed in $K^{\mathbb{Z}}$. -/
theorem isClosed_stepSubshift (q : ℕ) (r : ℝ) (k : ℕ) : IsClosed (stepSubshift q r k) :=
  isClosed_periodicSubshift (isClosed_blockSet (stepTemplate q r k))

private theorem periodicWord_aligned_mem {q N : ℕ} (hN : 1 ≤ N)
    {B : Set (Fin N → CubeAlphabet q)} {b : Fin N → CubeAlphabet q} (hb : b ∈ B) :
    ∃ z : ℤ → CubeAlphabet q, ∀ j : ℤ,
      (fun i : Fin N ↦ z ((i : ℤ) + j * (N : ℤ))) ∈ B := by
  have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  refine ⟨fun n ↦ b ⟨(n % (N : ℤ)).toNat, by
    have h1 := Int.emod_nonneg n hN_int.ne'
    have h2 := Int.emod_lt_of_pos n hN_int
    omega⟩, fun j ↦ Set.mem_of_eq_of_mem ?_ hb⟩
  funext i
  refine congrArg b (Fin.ext ?_)
  have hi_nn : (0 : ℤ) ≤ (i.1 : ℤ) := Nat.cast_nonneg i.1
  have hi_lt : (i.1 : ℤ) < (N : ℤ) := Nat.cast_lt.mpr i.2
  have hmod : ((i.1 : ℤ) + j * (N : ℤ)) % (N : ℤ) = (i.1 : ℤ) := by
    rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt hi_nn hi_lt]
  dsimp; rw [hmod, Int.toNat_natCast]

/-- Nonemptiness of `periodicSubshift B` when $N \ge 1$ and $B$ is nonempty. -/
theorem nonempty_periodicSubshift {q N : ℕ} (hN : 1 ≤ N) {B : Set (Fin N → CubeAlphabet q)}
    (hB : B.Nonempty) : (periodicSubshift B).Nonempty := by
  rcases hB with ⟨b, hb⟩
  obtain ⟨z, hz⟩ := periodicWord_aligned_mem hN hb
  exact ⟨z, ⟨0, hN⟩, fun j ↦ by simpa using hz j⟩

/-- Each level-$k$ periodic subshift $Y_k$ is nonempty. -/
theorem nonempty_stepSubshift (q : ℕ) (r : ℝ) (k : ℕ) : (stepSubshift q r k).Nonempty :=
  nonempty_periodicSubshift (stepLen_pos q r k) (nonempty_blockSet (stepTemplate q r k))

/-- Forward and backward shift invariance of `periodicSubshift B`. -/
theorem mapsTo_twoSidedShift_periodicSubshift {q N : ℕ} (B : Set (Fin N → CubeAlphabet q)) :
    Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) (periodicSubshift B)
        (periodicSubshift B) ∧
      Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm (periodicSubshift B)
        (periodicSubshift B) := by
  constructor
  · rintro a ⟨m, hm⟩
    have hN : 1 ≤ N := m.pos
    by_cases hm0 : m.1 = 0
    · refine ⟨⟨N - 1, by omega⟩, fun j ↦ Set.mem_of_eq_of_mem ?_ (hm (j + 1))⟩
      funext i; rw [Dynamics.twoSidedShift_apply]; congr 1
      dsimp; rw [Nat.cast_sub hN, hm0]; push_cast; ring
    · have hm1 : 1 ≤ m.1 := by omega
      refine ⟨⟨m.1 - 1, by omega⟩, fun j ↦ Set.mem_of_eq_of_mem ?_ (hm j)⟩
      funext i; rw [Dynamics.twoSidedShift_apply]; congr 1
      dsimp; rw [Nat.cast_sub hm1]; push_cast; ring
  · rintro a ⟨m, hm⟩
    have hN : 1 ≤ N := m.pos
    by_cases hmlt : m.1 + 1 < N
    · refine ⟨⟨m.1 + 1, hmlt⟩, fun j ↦ Set.mem_of_eq_of_mem ?_ (hm j)⟩
      funext i; rw [Dynamics.twoSidedShift_symm_apply]; congr 1
      dsimp; ring
    · have hmeq : m.1 = N - 1 := by omega
      refine ⟨⟨0, hN⟩, fun j ↦ Set.mem_of_eq_of_mem ?_ (hm (j - 1))⟩
      funext i; rw [Dynamics.twoSidedShift_symm_apply]; congr 1
      dsimp; rw [hmeq, Nat.cast_sub hN]; push_cast; ring

/-- Forward and backward shift invariance of $Y_k$. -/
theorem mapsTo_twoSidedShift_stepSubshift (q : ℕ) (r : ℝ) (k : ℕ) :
    Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) (stepSubshift q r k)
        (stepSubshift q r k) ∧
      Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm (stepSubshift q r k)
        (stepSubshift q r k) :=
  mapsTo_twoSidedShift_periodicSubshift (stepBlock q r k)

private theorem aligned_subblock_step (q : ℕ) (r : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {a : ℤ → CubeAlphabet q} (m : Fin (stepLen q r (k + 1)))
    (hm : ∀ J : ℤ, (fun idx : Fin (stepLen q r (k + 1)) ↦
      a ((m : ℤ) + (idx : ℤ) + J * (stepLen q r (k + 1) : ℤ))) ∈ stepBlock q r (k + 1))
    (j : ℤ) :
    (fun i : Fin (stepLen q r k) ↦
      a (((m.1 % stepLen q r k : ℕ) : ℤ) + (i : ℤ) + j * (stepLen q r k : ℤ))) ∈
        stepBlock q r k := by
  let n_next := stepMult q r (k + 1)
  have hn_pos : 0 < n_next := lt_of_lt_of_le (by omega : 0 < 2) (stepMult_ge_two q r (by omega))
  have hn_int : (0 : ℤ) < (n_next : ℤ) := Nat.cast_pos.mpr hn_pos
  let q₀ : ℕ := m.1 / stepLen q r k
  have hm_decomp :
      (m.1 : ℤ) = (q₀ : ℤ) * (stepLen q r k : ℤ) + ((m.1 % stepLen q r k : ℕ) : ℤ) := by
    have hnat : m.1 = q₀ * stepLen q r k + m.1 % stepLen q r k := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod m.1 (stepLen q r k)).symm
    exact_mod_cast hnat
  let J : ℤ := (j - (q₀ : ℤ)) / (n_next : ℤ)
  let rj : ℕ := ((j - (q₀ : ℤ)) % (n_next : ℤ)).toNat
  have hrj_nn : 0 ≤ (j - (q₀ : ℤ)) % (n_next : ℤ) := Int.emod_nonneg _ hn_int.ne'
  have hrj_lt_int : (j - (q₀ : ℤ)) % (n_next : ℤ) < (n_next : ℤ) := Int.emod_lt_of_pos _ hn_int
  have hrj_lt : rj < n_next := by dsimp [rj]; omega
  have hj_decomp : j - (q₀ : ℤ) = (n_next : ℤ) * J + (rj : ℤ) := by
    rw [Int.toNat_of_nonneg hrj_nn]
    exact (Int.mul_ediv_add_emod (j - (q₀ : ℤ)) (n_next : ℤ)).symm
  refine Set.mem_of_eq_of_mem ?_ (stepBlock_subblock_mem q r hk (hm J) hrj_lt)
  funext i; refine congrArg a ?_
  have hlen : (stepLen q r (k + 1) : ℤ) = (n_next : ℤ) * (stepLen q r k : ℤ) := by
    rw [stepLen_succ q r hk]; push_cast; rfl
  dsimp only; rw [hlen, hm_decomp]
  have hdiff : ((m.1 % stepLen q r k : ℕ) : ℤ) + (i : ℤ) + j * (stepLen q r k : ℤ) =
      ((q₀ : ℤ) * (stepLen q r k : ℤ) + ((m.1 % stepLen q r k : ℕ) : ℤ)) +
        (((rj * stepLen q r k + i.1 : ℕ) : ℤ)) + J * ((n_next : ℤ) * (stepLen q r k : ℤ)) := by
    push_cast
    linear_combination (stepLen q r k : ℤ) * hj_decomp
  exact hdiff

/-- Nesting $Y_{k+1} \subseteq Y_k$ for $k \ge 1$. -/
theorem stepSubshift_antitone (q : ℕ) (r : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    stepSubshift q r (k + 1) ⊆ stepSubshift q r k := by
  rintro a ⟨m, hm⟩
  exact ⟨⟨m.1 % stepLen q r k, Nat.mod_lt m.1 (stepLen_pos q r k)⟩,
    aligned_subblock_step q r hk m hm⟩

/-- The limit Toeplitz subshift $Y$ is closed in $K^{\mathbb{Z}}$. -/
theorem isClosed_toeplitzSubshift (q : ℕ) (r : ℝ) : IsClosed (toeplitzSubshift q r) :=
  isClosed_biInter fun k _ ↦ isClosed_stepSubshift q r k

/-- The limit Toeplitz subshift $Y$ is compact. -/
theorem isCompact_toeplitzSubshift (q : ℕ) (r : ℝ) : IsCompact (toeplitzSubshift q r) :=
  (isClosed_toeplitzSubshift q r).isCompact

/-- Forward and backward shift invariance of `toeplitzSubshift q r`. -/
theorem mapsTo_twoSidedShift_toeplitzSubshift (q : ℕ) (r : ℝ) :
    Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)) (toeplitzSubshift q r)
        (toeplitzSubshift q r) ∧
      Set.MapsTo (Dynamics.twoSidedShift (CubeAlphabet q)).symm (toeplitzSubshift q r)
        (toeplitzSubshift q r) :=
  ⟨fun _ ha ↦ mem_toeplitzSubshift_iff.mpr fun k hk ↦
      (mapsTo_twoSidedShift_stepSubshift q r k).1 (mem_toeplitzSubshift_iff.mp ha k hk),
    fun _ ha ↦ mem_toeplitzSubshift_iff.mpr fun k hk ↦
      (mapsTo_twoSidedShift_stepSubshift q r k).2 (mem_toeplitzSubshift_iff.mp ha k hk)⟩

/-- `toeplitzSubshift q r` is closed and forward-invariant under the two-sided shift. -/
theorem isClosedInvariant_toeplitzSubshift (q : ℕ) (r : ℝ) :
    Dynamics.IsClosedInvariant (Dynamics.twoSidedShift (CubeAlphabet q)) (toeplitzSubshift q r) :=
  Dynamics.isClosedInvariant_iff.mpr
    ⟨isClosed_toeplitzSubshift q r, (mapsTo_twoSidedShift_toeplitzSubshift q r).1⟩

/-- Existence of a zero-phase point $z \in Y$ whose aligned blocks $z|_{[j N_k, (j + 1) N_k - 1]}$
belong to $B_k$ for all $k \ge 1$ and $j \in \mathbb{Z}$. -/
theorem exists_zeroPhase_toeplitzSubshift (q : ℕ) (r : ℝ) :
    ∃ z ∈ toeplitzSubshift q r, ∀ k : ℕ, 1 ≤ k → ∀ j : ℤ,
      (fun i : Fin (stepLen q r k) ↦ z ((i : ℤ) + j * (stepLen q r k : ℤ))) ∈
        stepBlock q r k := by
  let Z : ℕ → Set (ℤ → CubeAlphabet q) := fun m ↦
    {z | ∀ j : ℤ,
      (fun i : Fin (stepLen q r (m + 1)) ↦ z ((i : ℤ) + j * (stepLen q r (m + 1) : ℤ))) ∈
        stepBlock q r (m + 1)}
  have hZ_closed : ∀ m : ℕ, IsClosed (Z m) := fun m ↦ by
    have heq : Z m = ⋂ j : ℤ,
        (fun z : ℤ → CubeAlphabet q ↦
          fun i : Fin (stepLen q r (m + 1)) ↦ z ((i : ℤ) + j * (stepLen q r (m + 1) : ℤ))) ⁻¹'
            stepBlock q r (m + 1) := by ext z; simp [Z]
    rw [heq]
    refine isClosed_iInter fun j ↦ (isClosed_blockSet _).preimage ?_
    exact continuous_pi fun i ↦
      (continuous_apply ((i : ℤ) + j * (stepLen q r (m + 1) : ℤ)) :
        Continuous fun z : ℤ → CubeAlphabet q ↦ _)
  have hZ_nonempty : ∀ m : ℕ, (Z m).Nonempty := fun m ↦ by
    obtain ⟨b, hb⟩ := nonempty_blockSet (stepTemplate q r (m + 1))
    exact periodicWord_aligned_mem (stepLen_pos q r (m + 1)) hb
  have hZ_step : ∀ m : ℕ, Z (m + 1) ⊆ Z m := fun m z hz j ↦ by
    have h0 := aligned_subblock_step q r (by omega : 1 ≤ m + 1)
      ⟨0, stepLen_pos q r (m + 2)⟩ (fun J ↦ by simpa using hz J) j
    simpa using h0
  obtain ⟨z, hz_inter⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    Z hZ_step hZ_nonempty (hZ_closed 0).isCompact hZ_closed
  have hz_all : ∀ k : ℕ, 1 ≤ k → ∀ j : ℤ,
      (fun i : Fin (stepLen q r k) ↦ z ((i : ℤ) + j * (stepLen q r k : ℤ))) ∈
        stepBlock q r k := fun k hk j ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    exact (Set.mem_iInter.mp hz_inter m) j
  exact ⟨z, mem_toeplitzSubshift_iff.mpr fun k hk ↦
    ⟨⟨0, stepLen_pos q r k⟩, fun j ↦ by simpa using hz_all k hk j⟩, hz_all⟩

/-- The limit Toeplitz subshift $Y$ is nonempty. -/
theorem nonempty_toeplitzSubshift (q : ℕ) (r : ℝ) : (toeplitzSubshift q r).Nonempty := by
  obtain ⟨z, hz, _⟩ := exists_zeroPhase_toeplitzSubshift q r; exact ⟨z, hz⟩

end Papers.arxiv_2204_03902
