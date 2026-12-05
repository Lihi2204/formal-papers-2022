module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Kunde, "There is no complete
   numerical invariant for smooth conjugacy of circle diffeomorphisms", arXiv:2209.02137v1,
   https://arxiv.org/abs/2209.02137v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
public import Papers.arxiv_2209_02137.ConjugationMap

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 4.2: Convergence of the AbC Sequence $(T_{\mathbf{a}, n})_{n \in \mathbb{N}}$

Formalization of Subsection 4.2 (`subsec:conv`, Lemma 4.8 `lem:konj` and Lemma 4.9 `lem:conv`) of
Philipp Kunde's *There is no complete numerical invariant for smooth conjugacy of circle
diffeomorphisms* (`arXiv:2209.02137`):

- **Lemma 4.8 (`lem:konj`)**: `conjRotConst`, `conjRotConst_zero` ($C_0 = 1$), and
  `ckDist_conj_rot_le`.
- **Unified AbC Stage Architecture (`AbCScaleDenom`)**: reusable across Subsection 4.2 ($s_n = 1$),
  Subsection 5.1 ($s_n = 2^{n+1}$), and Section 6 ($\mathbb{Z}^d$ actions), establishing general
  $C^\infty$ convergence of $(T_{\mathbf{a}, n})$ and $(\hat{T}_{\mathbf{a}, n})$ in
  $\mathcal{H}^\infty_\alpha$ together with uniform Cantor-prefix continuity.
- **Inductive Liouville Parameter Construction (`LiouvilleAbCData`)** and **Lemma 4.9 (`lem:conv`,
  `lem_conv_liouville`)**: for every Liouville number $\alpha$, constructs rational approximations
  $\alpha_n = p_n / q_n$ satisfying $q_{n+1} \ge q_n^{2n}$ (`eq:qGrowth`), $q_n \mid q_{n+1}$, and
  simultaneous fast convergence (`eq:alpha`) for both the singular ($s_n = 1$) and absolutely
  continuous ($s_n = 2^{n+1}$) conjugation families.
-/

public section

namespace Papers.arxiv_2209_02137

open Dynamics Filter Function Set
open scoped ContDiff Topology

section Lemma48AndFrechetHelpers

/-- Constant $C_k \ge 1$ in Lemma 4.8 (`lem:konj`), with $C_0 = 1$. -/
@[expose] noncomputable def conjRotConst (k : ℕ) : ℝ :=
  if k = 0 then 1 else max 1 (Classical.choose (exists_ckDist_conj_rot_le k))

/-- `conjRotConst 0 = 1` (Lemma 4.8, "In particular $C_0 = 1$"). -/
@[simp] theorem conjRotConst_zero : conjRotConst 0 = 1 := rfl

/-- `1 ≤ conjRotConst k` for every `k : ℕ`. -/
theorem one_le_conjRotConst (k : ℕ) : 1 ≤ conjRotConst k := by
  unfold conjRotConst
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

/-- **Lemma 4.8 (`lem:konj`, Fayad–Saprykina Lemma 5.6)**: for every $k \in \mathbb{N}$,
$h \in \mathcal{H}^\infty$, and $\alpha, \beta \in \mathbb{R}$,
$d_k(h \circ R_\alpha \circ h^{-1}, h \circ R_\beta \circ h^{-1}) \le
C_k \vertiii{h}_{k+1}^{k+1} |\alpha - \beta|$, with $C_0 = 1$. -/
theorem ckDist_conj_rot_le (k : ℕ) (h : SmoothCircleDiff) (α β : ℝ) :
    ckDist k (h * SmoothCircleDiff.rot α * h⁻¹) (h * SmoothCircleDiff.rot β * h⁻¹) ≤
      conjRotConst k * (symmCkNorm (k + 1) h) ^ (k + 1) * |α - β| := by
  have hspec := Classical.choose_spec (exists_ckDist_conj_rot_le k)
  have hle : Classical.choose (exists_ckDist_conj_rot_le k) ≤ conjRotConst k := by
    rcases eq_or_ne k 0 with rfl | hk
    · rw [conjRotConst_zero, hspec.2.1 rfl]
    · unfold conjRotConst
      simp only [hk, ↓reduceIte, le_max_right]
  refine (hspec.2.2 h α β).trans ?_
  have hS_nn : 0 ≤ (symmCkNorm (k + 1) h) ^ (k + 1) :=
    pow_nonneg (zero_le_one.trans (one_le_symmCkNorm (Nat.succ_pos k) h)) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hS_nn) (abs_nonneg _)

/-- Rotation number of a smooth conjugate $H \circ R_\alpha \circ H^{-1}$ equals
$\mathrm{fract}(\alpha)$. -/
theorem circleRotationNumber_conj_rot (H : SmoothCircleDiff) (α : ℝ) :
    circleRotationNumber (H * SmoothCircleDiff.rot α * H⁻¹) = Int.fract α := by
  have hrot : circleRotationNumber
      (⇑H.toHomeomorph ∘ ⇑(SmoothCircleDiff.rot α) ∘ ⇑H.toHomeomorph.symm) =
      circleRotationNumber (SmoothCircleDiff.rot α) :=
    circleRotationNumber_conj_eq (SmoothCircleDiff.rot α).isOrientationPreserving
      (mem_orientPresHomeos_iff _ |>.mpr H.isOrientationPreserving)
  have hfun : (⇑H.toHomeomorph ∘ ⇑(SmoothCircleDiff.rot α) ∘ ⇑H.toHomeomorph.symm) =
      ⇑(H * SmoothCircleDiff.rot α * H⁻¹) := by ext x; rfl
  have heq_rot : (SmoothCircleDiff.rot α : UnitAddCircle → UnitAddCircle) = circleRotation α := by
    ext z; induction z using QuotientAddGroup.induction_on with | H x =>
    rw [SmoothCircleDiff.rot_coe, circleRotation_eq_coe_addLeft, Homeomorph.coe_addLeft,
      AddCircle.coe_add, add_comm]
  rw [← hfun, hrot, heq_rot, circleRotationNumber_circleRotation]

/-- Quantitative Fréchet distance bound from a single $C^{n+1}$-distance bound:
if $d_{n+1}(f, g) \le B$ with $B \ge 0$, then $d_\infty(f, g) \le B + 2^{-(n+1)}$. -/
theorem cInftyDist_le_of_ckDist_succ_le {n : ℕ} {f g : SmoothCircleDiff} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ckDist (n + 1) f g ≤ B) :
    cInftyDist f g ≤ B + (1 / 2 : ℝ) ^ (n + 1) := by
  let term : ℕ → ℝ := fun k ↦ ckDist (k + 1) f g / ((2 : ℝ) ^ (k + 1) * (1 + ckDist (k + 1) f g))
  have hterm_nn : ∀ k, 0 ≤ term k := fun k ↦ by
    dsimp only [term]; have := ckDist_nonneg (k + 1) f g; positivity
  have hterm_half : ∀ k, term k ≤ (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    dsimp only [term]
    have hd := ckDist_nonneg (k + 1) f g
    have h1 : ckDist (k + 1) f g / (1 + ckDist (k + 1) f g) ≤ 1 :=
      (div_le_one (by linarith)).mpr (by linarith)
    calc ckDist (k + 1) f g / ((2 : ℝ) ^ (k + 1) * (1 + ckDist (k + 1) f g))
        = (ckDist (k + 1) f g / (1 + ckDist (k + 1) f g)) * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring
      _ ≤ 1 * (1 / 2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 2 : ℝ) ^ (k + 1) := one_mul _
  have hsum_half : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
      funext fun k ↦ by ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htsum_half_one : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) = fun k ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k :=
      funext fun k ↦ by ring
    rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hsum_term : Summable term := Summable.of_nonneg_of_le hterm_nn hterm_half hsum_half
  rw [cInftyDist_def]
  change ∑' k : ℕ, term k ≤ _
  rw [← hsum_term.sum_add_tsum_nat_add (n + 1)]
  have hhead : ∑ k ∈ Finset.range (n + 1), term k ≤ B := by
    calc ∑ k ∈ Finset.range (n + 1), term k
        ≤ ∑ k ∈ Finset.range (n + 1), B * (1 / 2 : ℝ) ^ (k + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : k + 1 ≤ n + 1 := Finset.mem_range.mp hk
          have hdk : ckDist (k + 1) f g ≤ B := (ckDist_mono hkn f g).trans hB
          have hd0 := ckDist_nonneg (k + 1) f g
          dsimp only [term]
          have hle1 : ckDist (k + 1) f g / (1 + ckDist (k + 1) f g) ≤ B :=
            (div_le_self hd0 (by linarith)).trans hdk
          calc ckDist (k + 1) f g / ((2 : ℝ) ^ (k + 1) * (1 + ckDist (k + 1) f g))
              = (ckDist (k + 1) f g / (1 + ckDist (k + 1) f g)) * (1 / 2 : ℝ) ^ (k + 1) := by
                rw [one_div, inv_pow, div_eq_mul_inv, mul_inv]; ring
            _ ≤ B * (1 / 2 : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = B * ∑ k ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ (k + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left
            (hsum_half.sum_le_tsum (Finset.range (n + 1)) fun _ _ ↦ by positivity) hB0
      _ = B := by rw [htsum_half_one, mul_one]
  have htail : ∑' k : ℕ, term (k + (n + 1)) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
    calc ∑' k : ℕ, term (k + (n + 1))
        ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + (n + 1) + 1) :=
          (hsum_term.comp_injective (add_left_injective (n + 1))).tsum_le_tsum
            (fun k ↦ hterm_half (k + (n + 1)))
            (hsum_half.comp_injective (add_left_injective (n + 1)))
      _ = ∑' k : ℕ, (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (k + 1) := by
          congr 1 with k; rw [← pow_add]; congr 1; omega
      _ = (1 / 2 : ℝ) ^ (n + 1) * ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) := tsum_mul_left
      _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [htsum_half_one, mul_one]
  linarith

/-- Standard summable majorant $d(n) = \frac{1}{(n+1)^2} + \frac{1}{2^{n+1}}$ for AbC stages. -/
noncomputable def abcStepMajorant (n : ℕ) : ℝ :=
  1 / ((n : ℝ) + 1) ^ 2 + (1 / 2 : ℝ) ^ (n + 1)

/-- `abcStepMajorant` is nonnegative. -/
theorem abcStepMajorant_nonneg (n : ℕ) : 0 ≤ abcStepMajorant n := by
  unfold abcStepMajorant; positivity

/-- `abcStepMajorant` is summable on $\mathbb{N}$. -/
theorem summable_abcStepMajorant : Summable abcStepMajorant := by
  have h1 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have hp' := (summable_nat_add_iff 1).mpr hp
    refine hp'.congr fun n ↦ ?_
    push_cast; rw [one_div]
  have h2 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
    have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
      funext fun n ↦ by ring
    rw [heq]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact h1.add h2

end Lemma48AndFrechetHelpers

section GeneralAbCStageFramework

private lemma stageConjDiff_congr {s n q₁ q₂ : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n)
    (hq₁ : 20 ≤ q₁) (hq₂ : 20 ≤ q₂) {b₁ b₂ : Bool} (hq : q₁ = q₂) (hb : b₁ = b₂) :
    stageConjDiff hs hn hq₁ b₁ = stageConjDiff hs hn hq₂ b₂ := by
  subst hq; subst hb; rfl

/-- Raw cumulative conjugation diffeomorphism $H_{\mathbf{a}, n}$ given any scale sequence
`scale` (`1 ≤ scale k`) and denominator sequence `q` (`20 ≤ q k`). -/
@[expose] noncomputable def cumulConjRaw (scale : ℕ → ℕ) (hs : ∀ k, 1 ≤ scale k) (q : ℕ → ℕ)
    (hq : ∀ k, 20 ≤ q k) (a : ℕ → Bool) : ℕ → SmoothCircleDiff
  | 0 => 1
  | n + 1 => cumulConjRaw scale hs q hq a n *
      stageConjDiff (hs n) (Nat.succ_pos n) (hq n) (a n)

/-- `cumulConjRaw` depends only on `q 0, ..., q (n - 1)` and `a 0, ..., a (n - 1)`. -/
theorem cumulConjRaw_congr {scale : ℕ → ℕ} {hs : ∀ k, 1 ≤ scale k} {q₁ q₂ : ℕ → ℕ}
    {hq₁ : ∀ k, 20 ≤ q₁ k} {hq₂ : ∀ k, 20 ≤ q₂ k} {a₁ a₂ : ℕ → Bool} {n : ℕ}
    (hq_eq : ∀ i < n, q₁ i = q₂ i) (ha_eq : ∀ i < n, a₁ i = a₂ i) :
    cumulConjRaw scale hs q₁ hq₁ a₁ n = cumulConjRaw scale hs q₂ hq₂ a₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cumulConjRaw]
    rw [ih (fun i hi ↦ hq_eq i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ ha_eq i (Nat.lt_succ_of_lt hi)),
      stageConjDiff_congr (hs n) (Nat.succ_pos n) (hq₁ n) (hq₂ n)
        (hq_eq n (Nat.lt_succ_self n)) (ha_eq n (Nat.lt_succ_self n))]

/-- Integer stage-derivative base `⌈hatHDerivConst 1⌉₊ + 1 ≥ 2` used in `AbCScaleDenom`. -/
noncomputable def abcDerivBase : ℕ :=
  ⌈hatHDerivConst 1⌉₊ + 1

/-- `2 ≤ abcDerivBase`. -/
theorem two_le_abcDerivBase : 2 ≤ abcDerivBase := by
  unfold abcDerivBase
  have h1 : 1 ≤ ⌈hatHDerivConst 1⌉₊ := Nat.one_le_iff_ne_zero.mpr <|
    (Nat.ceil_pos.mpr (zero_lt_one.trans_le (one_le_hatHDerivConst 1))).ne'
  omega

/-- `hatHDerivConst 1 ≤ abcDerivBase`. -/
theorem hatHDerivConst_one_le_abcDerivBase : hatHDerivConst 1 ≤ (abcDerivBase : ℝ) := by
  unfold abcDerivBase
  push_cast
  linarith [Nat.le_ceil (hatHDerivConst 1)]

/-- Scale and denominator growth package shared across §4.2 ($s_k = 1$), §5.1 ($s_k = 2^{k+2}$),
and §6 (dyadic $\mathbb{Z}^d$ actions). Stage index `k` corresponds to paper stage $n = k + 1$. -/
structure AbCScaleDenom where
  /-- Rescaling factor $s_{k+1} \ge 1$ (`1` in §4.1; `2 ^ (k + 2)` in §5.1). -/
  scale : ℕ → ℕ
  /-- Denominator $q_{k+1}$ at stage $k + 1$. -/
  q : ℕ → ℕ
  /-- Positivity `1 ≤ scale k`. -/
  one_le_scale : ∀ k : ℕ, 1 ≤ scale k
  /-- Upper bound `scale k ≤ 2 ^ (k + 2)` (satisfied by both `1` and `2 ^ (k + 2)`). -/
  scale_le_two_pow : ∀ k : ℕ, scale k ≤ 2 ^ (k + 2)
  /-- Initial denominator lower bound `128 ≤ q 0`. -/
  q0_ge : 128 ≤ q 0
  /-- Divisibility `q k ∣ q (k + 1)`. -/
  q_dvd : ∀ k : ℕ, q k ∣ q (k + 1)
  /-- Super-exponential denominator growth covering `eq:qGrowth`, `(R2)`, and Lemma 5.2. -/
  q_growth : ∀ k : ℕ,
    64 * 2 ^ (k + 3) * abcDerivBase ^ (2 * (k + 1)) *
      (∏ i ∈ Finset.range (k + 1), (q i) ^ (16 * (i + 1))) ≤ q (k + 1)

/-- `1 ≤ P.q k` for all `k : ℕ`. -/
theorem AbCScaleDenom.one_le_q (P : AbCScaleDenom) (k : ℕ) : 1 ≤ P.q k := by
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => exact (by norm_num : 1 ≤ 128).trans P.q0_ge
    | succ k =>
      have hb : 0 < abcDerivBase ^ (2 * (k + 1)) :=
        Nat.pow_pos (zero_lt_two.trans_le two_le_abcDerivBase)
      have hp : 0 < ∏ i ∈ Finset.range (k + 1), (P.q i) ^ (16 * (i + 1)) :=
        Finset.prod_pos fun i hi ↦ Nat.pow_pos (ih i (Finset.mem_range.mp hi))
      have hc : 0 < 64 * 2 ^ (k + 3) := by positivity
      exact (Nat.mul_pos (Nat.mul_pos hc hb) hp).trans_le (P.q_growth k)

/-- Geometric lower bound `128 * 2 ^ k ≤ P.q k` for all `k : ℕ`. -/
theorem AbCScaleDenom.ge_mul_two_pow (P : AbCScaleDenom) (k : ℕ) :
    128 * 2 ^ k ≤ P.q k := by
  cases k with
  | zero => simpa using P.q0_ge
  | succ k =>
    have hb : 1 ≤ abcDerivBase ^ (2 * (k + 1)) :=
      Nat.one_le_pow _ _ (zero_lt_two.trans_le two_le_abcDerivBase)
    have hp : 1 ≤ ∏ i ∈ Finset.range (k + 1), (P.q i) ^ (16 * (i + 1)) :=
      Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (P.one_le_q i)
    calc 128 * 2 ^ (k + 1) ≤ 64 * 2 ^ (k + 3) * 1 * 1 := by ring_nf; omega
      _ ≤ 64 * 2 ^ (k + 3) * abcDerivBase ^ (2 * (k + 1)) *
            (∏ i ∈ Finset.range (k + 1), (P.q i) ^ (16 * (i + 1))) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hb) hp
      _ ≤ P.q (k + 1) := P.q_growth k

/-- `20 ≤ P.q k` for all `k : ℕ`. -/
theorem AbCScaleDenom.twenty_le_q (P : AbCScaleDenom) (k : ℕ) : 20 ≤ P.q k := by
  have h := P.ge_mul_two_pow k
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  nlinarith

/-- Paper growth condition `eq:qGrowth`: $(q_{k+1})^{2(k+1)} \le q_{k+2}$. -/
theorem AbCScaleDenom.pow_le_q_succ (P : AbCScaleDenom) (k : ℕ) :
    (P.q k) ^ (2 * (k + 1)) ≤ P.q (k + 1) := by
  have hpow : (P.q k) ^ (2 * (k + 1)) ≤ (P.q k) ^ (16 * (k + 1)) :=
    Nat.pow_le_pow_right (P.one_le_q k) (by omega)
  have hprod : (P.q k) ^ (16 * (k + 1)) ≤
      ∏ i ∈ Finset.range (k + 1), (P.q i) ^ (16 * (i + 1)) := by
    rw [Finset.prod_range_succ]
    exact Nat.le_mul_of_pos_left _
      (Finset.one_le_prod fun i _ ↦ Nat.one_le_pow _ _ (P.one_le_q i))
  have hc : 0 < 64 * 2 ^ (k + 3) * abcDerivBase ^ (2 * (k + 1)) := by
    have := two_le_abcDerivBase; positivity
  exact hpow.trans (hprod.trans ((Nat.le_mul_of_pos_left _ hc).trans (P.q_growth k)))

/-- Transitive divisibility `P.q i ∣ P.q j` whenever `i ≤ j`. -/
theorem AbCScaleDenom.q_dvd_of_le (P : AbCScaleDenom) {i j : ℕ} (hij : i ≤ j) :
    P.q i ∣ P.q j := by
  induction hij with
  | refl => exact dvd_rfl
  | @step m _ ih => exact ih.trans (P.q_dvd m)

/-- Summability of `1 / P.q k` over `k : ℕ` (used in Lemma 5.1 `lem:convH`). -/
theorem AbCScaleDenom.summable_inv_q (P : AbCScaleDenom) :
    Summable (fun k : ℕ ↦ 1 / (P.q k : ℝ)) := by
  have hmaj : Summable (fun k : ℕ ↦ (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ k) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hmaj
  have hqk : (128 : ℝ) * (2 : ℝ) ^ k ≤ P.q k := by exact_mod_cast P.ge_mul_two_pow k
  calc 1 / (P.q k : ℝ) ≤ 1 / ((128 : ℝ) * (2 : ℝ) ^ k) :=
        one_div_le_one_div_of_le (by positivity) hqk
    _ = (1 / 128 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [one_div, one_div, one_div, mul_inv, inv_pow]

/-- Stage conjugation diffeomorphism $h_{\mathbf{a}, k+1}$ at 0-based index `k`. -/
@[expose] noncomputable def AbCScaleDenom.stageDiff (P : AbCScaleDenom) (k : ℕ) (bit : Bool) :
    SmoothCircleDiff :=
  stageConjDiff (P.one_le_scale k) (Nat.succ_pos k) (P.twenty_le_q k) bit

/-- Definitional unfolding of `AbCScaleDenom.stageDiff`. -/
lemma AbCScaleDenom.stageDiff_def (P : AbCScaleDenom) (k : ℕ) (bit : Bool) :
    P.stageDiff k bit =
      stageConjDiff (P.one_le_scale k) (Nat.succ_pos k) (P.twenty_le_q k) bit := rfl

/-- Cumulative conjugation diffeomorphism $H_{\mathbf{a}, n} = h_{\mathbf{a}, 1} \circ \dots \circ
h_{\mathbf{a}, n}$ (`cumulConjDiff P a 0 = 1`). -/
@[expose] noncomputable def cumulConjDiff (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) :
    SmoothCircleDiff :=
  cumulConjRaw P.scale P.one_le_scale P.q P.twenty_le_q a n

/-- `cumulConjDiff P a 0 = 1`. -/
@[simp] theorem cumulConjDiff_zero (P : AbCScaleDenom) (a : ℕ → Bool) :
    cumulConjDiff P a 0 = 1 := rfl

/-- `cumulConjDiff P a (n + 1) = cumulConjDiff P a n * P.stageDiff n (a n)`. -/
@[simp] theorem cumulConjDiff_succ (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) :
    cumulConjDiff P a (n + 1) = cumulConjDiff P a n * P.stageDiff n (a n) := rfl

/-- `cumulConjDiff P a n` depends only on the prefix `a 0, ..., a (n - 1)`. -/
theorem cumulConjDiff_congr (P : AbCScaleDenom) {a b : ℕ → Bool} {n : ℕ}
    (h : ∀ i < n, a i = b i) : cumulConjDiff P a n = cumulConjDiff P b n :=
  cumulConjRaw_congr (fun _ _ ↦ rfl) h

/-- `cumulConjDiff P a n` and its inverse fix `0 : UnitAddCircle` for all `n : ℕ`. -/
theorem cumulConjDiff_fix_zero (P : AbCScaleDenom) (a : ℕ → Bool) (n : ℕ) :
    cumulConjDiff P a n 0 = 0 ∧ (cumulConjDiff P a n)⁻¹ 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz : (0 : UnitAddCircle) = (((0 : ℤ) : ℝ) / (P.q n : ℝ) : ℝ) := by simp
    obtain ⟨hs1, hs2⟩ := stageConjDiff_fix_div_int (P.one_le_scale n) (Nat.succ_pos n)
      (P.twenty_le_q n) (a n) 0
    rw [← hz] at hs1 hs2
    rw [cumulConjDiff_succ, mul_inv_rev, SmoothCircleDiff.mul_apply, SmoothCircleDiff.mul_apply]
    unfold AbCScaleDenom.stageDiff
    rw [hs1, ih.1, ih.2, hs2]
    exact ⟨rfl, rfl⟩

/-- Stage AbC diffeomorphism $T_{\mathbf{a}, n} = H_{\mathbf{a}, n} \circ R_{p_n / q_n} \circ
H_{\mathbf{a}, n}^{-1}$ (`eq:AbC`, §4, where `p n / P.q n` is paper's $\alpha_{n+1}$). -/
@[expose] noncomputable def abcStageDiff (P : AbCScaleDenom) (p : ℕ → ℤ) (a : ℕ → Bool) (n : ℕ) :
    SmoothCircleDiff :=
  cumulConjDiff P a n * SmoothCircleDiff.rot ((p n : ℝ) / (P.q n : ℝ)) * (cumulConjDiff P a n)⁻¹

/-- Auxiliary conjugate rotation $\hat{T}_{\mathbf{a}, n} = H_{\mathbf{a}, n} \circ R_\alpha \circ
H_{\mathbf{a}, n}^{-1} \in \mathcal{H}^\infty_\alpha$ (Lemma 4.9(2)). -/
@[expose] noncomputable def abcHatDiff (P : AbCScaleDenom) (α : ℝ) (a : ℕ → Bool) (n : ℕ) :
    SmoothCircleDiff :=
  cumulConjDiff P a n * SmoothCircleDiff.rot α * (cumulConjDiff P a n)⁻¹

/-- Definitional unfolding of `abcHatDiff`. -/
lemma abcHatDiff_def (P : AbCScaleDenom) (α : ℝ) (a : ℕ → Bool) (n : ℕ) :
    abcHatDiff P α a n =
      cumulConjDiff P a n * SmoothCircleDiff.rot α * (cumulConjDiff P a n)⁻¹ := rfl

/-- `abcStageDiff P p a n` depends only on the prefix `a 0, ..., a (n - 1)`. -/
theorem abcStageDiff_congr (P : AbCScaleDenom) (p : ℕ → ℤ) {a b : ℕ → Bool} {n : ℕ}
    (h : ∀ i < n, a i = b i) : abcStageDiff P p a n = abcStageDiff P p b n := by
  simp only [abcStageDiff, cumulConjDiff_congr P h]

/-- Fundamental AbC commutation identity:
$H_{\mathbf{a}, n+1} \circ R_{p_n / q_n} \circ H_{\mathbf{a}, n+1}^{-1} = T_{\mathbf{a}, n}$. -/
theorem abcStageDiff_eq_succ_conj (P : AbCScaleDenom) (p : ℕ → ℤ) (a : ℕ → Bool) (n : ℕ) :
    cumulConjDiff P a (n + 1) * SmoothCircleDiff.rot ((p n : ℝ) / (P.q n : ℝ)) *
      (cumulConjDiff P a (n + 1))⁻¹ = abcStageDiff P p a n := by
  have hcomm := stageConjDiff_comm_rot_div (P.one_le_scale n) (Nat.succ_pos n)
    (P.twenty_le_q n) (a n) (p n)
  rw [cumulConjDiff_succ, mul_inv_rev]
  calc cumulConjDiff P a n * P.stageDiff n (a n) *
          SmoothCircleDiff.rot ((p n : ℝ) / (P.q n : ℝ)) *
          ((P.stageDiff n (a n))⁻¹ * (cumulConjDiff P a n)⁻¹)
      = cumulConjDiff P a n *
          (P.stageDiff n (a n) * SmoothCircleDiff.rot ((p n : ℝ) / (P.q n : ℝ))) *
          (P.stageDiff n (a n))⁻¹ * (cumulConjDiff P a n)⁻¹ := by group
    _ = cumulConjDiff P a n *
          (SmoothCircleDiff.rot ((p n : ℝ) / (P.q n : ℝ)) * P.stageDiff n (a n)) *
          (P.stageDiff n (a n))⁻¹ * (cumulConjDiff P a n)⁻¹ := by
          unfold AbCScaleDenom.stageDiff; rw [hcomm]
    _ = abcStageDiff P p a n := by unfold abcStageDiff; group

/-- **Equation `eq:est1` (§4.2)**: one-step $C^r$ distance estimate between $T_{\mathbf{a}, n+1}$
and $T_{\mathbf{a}, n}$. -/
theorem ckDist_abcStageDiff_succ_le (P : AbCScaleDenom) (p : ℕ → ℤ) (a : ℕ → Bool) (r n : ℕ) :
    ckDist r (abcStageDiff P p a (n + 1)) (abcStageDiff P p a n) ≤
      conjRotConst r * (symmCkNorm (r + 1) (cumulConjDiff P a (n + 1))) ^ (r + 1) *
        |((p (n + 1) : ℝ) / (P.q (n + 1) : ℝ)) - ((p n : ℝ) / (P.q n : ℝ))| := by
  rw [← abcStageDiff_eq_succ_conj P p a n]
  exact ckDist_conj_rot_le r (cumulConjDiff P a (n + 1)) _ _

/-- **General AbC Convergence Theorem (covering Lemma 4.9(1)–(3) for §4.2, §5.1, and §6)**:
whenever the step bound $d_{n+1}(T_{\mathbf{a}, n+1}, T_{\mathbf{a}, n}) \le (n+1)^{-2}$ and target
bound $d_{n+1}(T_{\mathbf{a}, n+1}, \hat{T}_{\mathbf{a}, n+1}) \le (n+1)^{-2}$ hold for all
$\mathbf{a} \in \{0, 1\}^\mathbb{N}$ and $n \in \mathbb{N}$:
1. $(T_{\mathbf{a}, n})$ is Cauchy and converges in `SmoothCircleDiff` to a limit $T_{\mathbf{a}}$
   with uniform tail bound `dist (T_{a, n}) (T_a) ≤ ∑' k, abcStepMajorant (k + n)`;
2. $(\hat{T}_{\mathbf{a}, n})$ also converges to $T_{\mathbf{a}}$ in `SmoothCircleDiff`, and
   `circleRotationNumber (T_a) = Int.fract α` ($T_{\mathbf{a}} \in \mathcal{H}^\infty_\alpha$);
3. For every $\varepsilon > 0$ there is $N \in \mathbb{N}$ such that $a_i = b_i$ ($\forall i < N$)
   implies $d_\infty(T_{\mathbf{a}}, T_{\mathbf{b}}) < \varepsilon$; hence
   $\mathbf{a} \mapsto T_{\mathbf{a}}$ is continuous. -/
theorem abc_convergence_of_step_bounds (P : AbCScaleDenom) (p : ℕ → ℤ) (α : ℝ)
    (hstep : ∀ (a : ℕ → Bool) (n : ℕ),
      ckDist (n + 1) (abcStageDiff P p a (n + 1)) (abcStageDiff P p a n) ≤
        1 / ((n : ℝ) + 1) ^ 2)
    (hhat : ∀ (a : ℕ → Bool) (n : ℕ),
      ckDist (n + 1) (abcStageDiff P p a (n + 1)) (abcHatDiff P α a (n + 1)) ≤
        1 / ((n : ℝ) + 1) ^ 2) :
    ∃ T : (ℕ → Bool) → SmoothCircleDiff,
      (∀ a : ℕ → Bool, Tendsto (abcStageDiff P p a) atTop (𝓝 (T a))) ∧
      (∀ (a : ℕ → Bool) (n : ℕ),
        cInftyDist (abcStageDiff P p a n) (T a) ≤ ∑' k : ℕ, abcStepMajorant (k + n)) ∧
      (∀ a : ℕ → Bool, Tendsto (abcHatDiff P α a) atTop (𝓝 (T a))) ∧
      (∀ a : ℕ → Bool, circleRotationNumber (T a) = Int.fract α) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ a b : ℕ → Bool, (∀ i < N, a i = b i) →
        cInftyDist (T a) (T b) < ε) ∧
      Continuous T := by
  have hdist_step : ∀ (a : ℕ → Bool) (n : ℕ),
      dist (abcStageDiff P p a n) (abcStageDiff P p a (n + 1)) ≤ abcStepMajorant n := fun a n ↦ by
    rw [dist_comm, dist_eq_cInftyDist]
    exact cInftyDist_le_of_ckDist_succ_le (by positivity) (hstep a n)
  have hcauchy : ∀ a : ℕ → Bool, CauchySeq (abcStageDiff P p a) := fun a ↦
    cauchySeq_of_dist_le_of_summable abcStepMajorant (hdist_step a) summable_abcStepMajorant
  let T : (ℕ → Bool) → SmoothCircleDiff := fun a ↦ limUnder atTop (abcStageDiff P p a)
  have htend : ∀ a : ℕ → Bool, Tendsto (abcStageDiff P p a) atTop (𝓝 (T a)) := fun a ↦
    (hcauchy a).tendsto_limUnder
  have htail_bound : ∀ (a : ℕ → Bool) (n : ℕ),
      cInftyDist (abcStageDiff P p a n) (T a) ≤ ∑' k : ℕ, abcStepMajorant (k + n) := fun a n ↦ by
    rw [← dist_eq_cInftyDist]
    refine (dist_le_tsum_of_dist_le_of_tendsto abcStepMajorant (hdist_step a)
      summable_abcStepMajorant (htend a) n).trans_eq ?_
    exact tsum_congr fun k ↦ by rw [add_comm]
  have hhat_tend : ∀ a : ℕ → Bool, Tendsto (abcHatDiff P α a) atTop (𝓝 (T a)) := fun a ↦ by
    rw [tendsto_iff_dist_tendsto_zero]
    have hdiff_zero : Tendsto (fun n ↦ dist (abcHatDiff P α a n) (abcStageDiff P p a n))
        atTop (𝓝 0) := by
      rw [← tendsto_add_atTop_iff_nat 1]
      have hmaj_zero : Tendsto abcStepMajorant atTop (𝓝 0) :=
        summable_abcStepMajorant.tendsto_atTop_zero
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hmaj_zero
      rw [dist_comm, dist_eq_cInftyDist]
      exact cInftyDist_le_of_ckDist_succ_le (by positivity) (hhat a n)
    have hst_zero : Tendsto (fun n ↦ dist (abcStageDiff P p a n) (T a)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (htend a)
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ dist_triangle _ _ _)
      (by simpa using hdiff_zero.add hst_zero)
  have hrot : ∀ a : ℕ → Bool, circleRotationNumber (T a) = Int.fract α := fun a ↦
    (isClosed_hInftyAlpha α).mem_of_tendsto (hhat_tend a)
      (Eventually.of_forall fun n ↦ circleRotationNumber_conj_rot (cumulConjDiff P a n) α)
  have hunif_mod : ∀ ε > 0, ∃ N : ℕ, ∀ a b : ℕ → Bool, (∀ i < N, a i = b i) →
      cInftyDist (T a) (T b) < ε := by
    intro ε hε
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, abcStepMajorant (k + N)) atTop (𝓝 0) := by
      have h0 := summable_abcStepMajorant.tendsto_sum_tsum_nat
      have hsub : Tendsto (fun N : ℕ ↦ (∑' k, abcStepMajorant k) -
          ∑ k ∈ Finset.range N, abcStepMajorant k) atTop
          (𝓝 ((∑' k, abcStepMajorant k) - ∑' k, abcStepMajorant k)) :=
        tendsto_const_nhds.sub h0
      rw [sub_self] at hsub
      refine hsub.congr fun N ↦ ?_
      linarith [(summable_abcStepMajorant.sum_add_tsum_nat_add N).symm]
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (half_pos hε)
    refine ⟨N, fun a b hab ↦ ?_⟩
    have hN_lt : ∑' k : ℕ, abcStepMajorant (k + N) < ε / 2 := by
      have h1 := hN N le_rfl
      rwa [Real.dist_eq, sub_zero,
        abs_of_nonneg (tsum_nonneg fun k ↦ abcStepMajorant_nonneg _)] at h1
    have hmid : abcStageDiff P p a N = abcStageDiff P p b N := abcStageDiff_congr P p hab
    calc cInftyDist (T a) (T b)
        ≤ cInftyDist (T a) (abcStageDiff P p a N) + cInftyDist (abcStageDiff P p a N) (T b) :=
          cInftyDist_triangle _ _ _
      _ = cInftyDist (abcStageDiff P p a N) (T a) + cInftyDist (abcStageDiff P p b N) (T b) := by
          rw [cInftyDist_comm (T a), hmid]
      _ ≤ (∑' k : ℕ, abcStepMajorant (k + N)) + ∑' k : ℕ, abcStepMajorant (k + N) :=
          add_le_add (htail_bound a N) (htail_bound b N)
      _ < ε / 2 + ε / 2 := add_lt_add hN_lt hN_lt
      _ = ε := add_halves ε
  have hcont : Continuous T := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif_mod ε hε
    let U : Set (ℕ → Bool) := Set.pi (Finset.range N) (fun i ↦ {a i})
    have hU_open : IsOpen U := isOpen_set_pi (Finset.finite_toSet _) fun i _ ↦ isOpen_discrete _
    filter_upwards [hU_open.mem_nhds (fun i _ ↦ rfl)] with b hbU
    rw [dist_eq_cInftyDist, cInftyDist_comm]
    exact hN a b fun i hi ↦ (hbU i (Finset.mem_range.mpr hi)).symm
  exact ⟨T, htend, htail_bound, hhat_tend, hrot, hunif_mod, hcont⟩

end GeneralAbCStageFramework

section LiouvilleParameterSequenceAndLemma49

private lemma exists_liouville_rat_step {α : ℝ} (hα : Liouville α) (Q B E : ℕ) (hQ : 1 ≤ Q)
    {ε K : ℝ} (hε : 0 < ε) (hK : 1 ≤ K) :
    ∃ p : ℤ, ∃ q : ℕ, B ≤ q ∧ Q ∣ q ∧ 0 < |α - (p : ℝ) / (q : ℝ)| ∧
      |α - (p : ℝ) / (q : ℝ)| < min ε (1 / (K * (q : ℝ) ^ E)) := by
  have hirr : Irrational α := hα.irrational
  let sepFn : ℕ → ℝ := fun b ↦
    if 1 ≤ b then
      min (Int.fract ((b : ℝ) * α)) (1 - Int.fract ((b : ℝ) * α)) / (b : ℝ)
    else 1
  have hsep_pos : ∀ b : ℕ, 0 < sepFn b := fun b ↦ by
    dsimp only [sepFn]
    split_ifs with hb
    · have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
      have hfr_ne0 : Int.fract ((b : ℝ) * α) ≠ 0 := fun h0 ↦ by
        rw [Int.fract, sub_eq_zero] at h0
        have hrat : α = (((⌊(b : ℝ) * α⌋ : ℤ) / (b : ℚ) : ℚ) : ℝ) := by
          push_cast; exact eq_div_of_mul_eq hb_pos.ne' (by linarith)
        exact hirr ⟨_, hrat.symm⟩
      have hfr_pos : 0 < Int.fract ((b : ℝ) * α) :=
        lt_of_le_of_ne (Int.fract_nonneg _) hfr_ne0.symm
      have hfr_lt1 : 0 < 1 - Int.fract ((b : ℝ) * α) := sub_pos.mpr (Int.fract_lt_one _)
      exact div_pos (lt_min hfr_pos hfr_lt1) hb_pos
    · exact zero_lt_one
  have hsep_lb : ∀ (a : ℤ) (b : ℕ), 1 ≤ b → sepFn b ≤ |α - (a : ℝ) / (b : ℝ)| := by
    intro a b hb
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
    dsimp only [sepFn]
    simp only [hb, ↓reduceIte, div_le_iff₀ hb_pos]
    have hmul : |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) = |(b : ℝ) * α - (a : ℝ)| := by
      calc |α - (a : ℝ) / (b : ℝ)| * (b : ℝ)
          = |α - (a : ℝ) / (b : ℝ)| * |(b : ℝ)| :=
            congrArg (|α - (a : ℝ) / (b : ℝ)| * ·) (abs_of_pos hb_pos).symm
        _ = |(α - (a : ℝ) / (b : ℝ)) * (b : ℝ)| := (abs_mul _ _).symm
        _ = |(b : ℝ) * α - (a : ℝ)| := by congr 1; field_simp [hb_pos.ne']
    rw [hmul]
    rcases le_or_gt a ⌊(b : ℝ) * α⌋ with ha | ha
    · have hle : (a : ℝ) ≤ ⌊(b : ℝ) * α⌋ := Int.cast_le.mpr ha
      have hnn : 0 ≤ (b : ℝ) * α - (a : ℝ) := by linarith [Int.floor_le ((b : ℝ) * α)]
      rw [abs_of_nonneg hnn]
      have h1 : Int.fract ((b : ℝ) * α) ≤ (b : ℝ) * α - (a : ℝ) := by
        rw [Int.fract]; linarith
      exact (min_le_left _ _).trans h1
    · have hge : (⌊(b : ℝ) * α⌋ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha
      have hnp : (b : ℝ) * α - (a : ℝ) ≤ 0 := by linarith [Int.lt_floor_add_one ((b : ℝ) * α)]
      rw [abs_of_nonpos hnp]
      have h1 : 1 - Int.fract ((b : ℝ) * α) ≤ -((b : ℝ) * α - (a : ℝ)) := by
        rw [Int.fract]; linarith
      exact (min_le_right _ _).trans h1
  let S : Finset ℕ := Finset.range (B + 1)
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ B)⟩
  let δ : ℝ := min ε (S.inf' hS_ne sepFn)
  have hδ_pos : 0 < δ :=
    lt_min hε ((Finset.lt_inf'_iff hS_ne).mpr fun b _ ↦ hsep_pos b)
  obtain ⟨R₁, hR₁⟩ := pow_unbounded_of_one_lt (max (1 / δ) (K * (Q : ℝ) ^ E)) one_lt_two
  obtain ⟨a', b'_z, hb'1, hne, habs⟩ := hα (E + R₁)
  lift b'_z to ℕ using (zero_lt_one.trans hb'1).le
  have hb'2 : 2 ≤ b'_z := by omega
  have hb'_real2 : (2 : ℝ) ≤ b'_z := by exact_mod_cast hb'2
  have hb'_pos : (0 : ℝ) < b'_z := by positivity
  have h2R_pos : (0 : ℝ) < (2 : ℝ) ^ R₁ := by positivity
  have hpow_le : 1 / (b'_z : ℝ) ^ (E + R₁) ≤ 1 / (2 : ℝ) ^ R₁ := by
    refine one_div_le_one_div_of_le h2R_pos ?_
    calc (2 : ℝ) ^ R₁ ≤ (2 : ℝ) ^ (E + R₁) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
      _ ≤ (b'_z : ℝ) ^ (E + R₁) := pow_le_pow_left₀ (by positivity) hb'_real2 _
  have hlt_δ : |α - (a' : ℝ) / (b'_z : ℝ)| < δ := by
    have h1 : 1 / δ < (2 : ℝ) ^ R₁ := (le_max_left _ _).trans_lt hR₁
    have h2 : 1 / (2 : ℝ) ^ R₁ < δ := by
      rw [div_lt_iff₀ h2R_pos]
      have h1' := (div_lt_iff₀ hδ_pos).mp h1
      linarith
    have habs_cast : |α - (a' : ℝ) / (b'_z : ℝ)| < 1 / (b'_z : ℝ) ^ (E + R₁) := by
      push_cast at habs; exact habs
    exact lt_trans (lt_of_lt_of_le habs_cast hpow_le) h2
  have hB_lt : B < b'_z := by
    by_contra! hle
    have hmem : b'_z ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
    have hlb : δ ≤ |α - (a' : ℝ) / (b'_z : ℝ)| :=
      (min_le_right _ _).trans ((Finset.inf'_le sepFn hmem).trans (hsep_lb a' b'_z (by omega)))
    linarith
  let p : ℤ := (Q : ℤ) * a'
  let q : ℕ := Q * b'_z
  have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hdiv_eq : (p : ℝ) / (q : ℝ) = (a' : ℝ) / (b'_z : ℝ) := by
    dsimp only [p, q]; push_cast; field_simp [hQ_pos.ne', hb'_pos.ne']
  refine ⟨p, q, ?_, ⟨b'_z, rfl⟩, ?_, ?_⟩
  · calc B ≤ b'_z := hB_lt.le
      _ ≤ Q * b'_z := Nat.le_mul_of_pos_left _ hQ
  · rw [hdiv_eq]
    exact abs_pos.mpr (sub_ne_zero.mpr (by simpa using hne))
  · rw [hdiv_eq, lt_min_iff]
    refine ⟨hlt_δ.trans_le (min_le_left _ _), ?_⟩
    have hKQ : K * (Q : ℝ) ^ E < (2 : ℝ) ^ R₁ := (le_max_right _ _).trans_lt hR₁
    have hq_pos : (0 : ℝ) < K * (q : ℝ) ^ E := by
      dsimp only [q]; push_cast; positivity
    rw [lt_div_iff₀ hq_pos]
    have hbE_pos : (0 : ℝ) < (b'_z : ℝ) ^ (E + R₁) := by positivity
    have habs_cast : |α - (a' : ℝ) / (b'_z : ℝ)| < 1 / (b'_z : ℝ) ^ (E + R₁) := by
      push_cast at habs; exact habs
    have habs' : |α - (a' : ℝ) / (b'_z : ℝ)| * (b'_z : ℝ) ^ (E + R₁) < 1 :=
      (lt_div_iff₀ hbE_pos).mp habs_cast
    have hbR : (2 : ℝ) ^ R₁ ≤ (b'_z : ℝ) ^ R₁ := pow_le_pow_left₀ (by positivity) hb'_real2 R₁
    dsimp only [q]; push_cast
    calc |α - (a' : ℝ) / (b'_z : ℝ)| * (K * ((Q : ℝ) * (b'_z : ℝ)) ^ E)
        = |α - (a' : ℝ) / (b'_z : ℝ)| * (K * (Q : ℝ) ^ E * (b'_z : ℝ) ^ E) := by
          rw [mul_pow]; ring
      _ ≤ |α - (a' : ℝ) / (b'_z : ℝ)| * ((2 : ℝ) ^ R₁ * (b'_z : ℝ) ^ E) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hKQ.le (by positivity)) (abs_nonneg _)
      _ ≤ |α - (a' : ℝ) / (b'_z : ℝ)| * ((b'_z : ℝ) ^ R₁ * (b'_z : ℝ) ^ E) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbR (by positivity)) (abs_nonneg _)
      _ = |α - (a' : ℝ) / (b'_z : ℝ)| * (b'_z : ℝ) ^ (E + R₁) := by
          rw [pow_add, mul_comm ((b'_z : ℝ) ^ E)]
      _ < 1 := habs'

private def wordExtend {k : ℕ} (w : Fin k → Bool) : ℕ → Bool :=
  fun i ↦ if hi : i < k then w ⟨i, hi⟩ else false

private noncomputable def normStepConst1 (k : ℕ) : SmoothCircleDiff → ℝ :=
  Classical.choose
    (exists_symmCkNorm_comp_stageConjDiff_le 1 (k + 1) (k + 2) le_rfl (Nat.succ_pos k))

private noncomputable def normStepConst2 (k : ℕ) : SmoothCircleDiff → ℝ :=
  Classical.choose
    (exists_symmCkNorm_comp_stageConjDiff_le (2 ^ (k + 2)) (k + 1) (k + 2)
      Nat.one_le_two_pow (Nat.succ_pos k))

private noncomputable def stageTermConst (q : ℕ → ℕ) (hq : ∀ i, 20 ≤ q i) (k : ℕ)
    (w : Fin k → Bool) : ℝ :=
  max
    (normStepConst1 k (cumulConjRaw (fun _ ↦ 1) (fun _ ↦ le_rfl) q hq (wordExtend w) k))
    (normStepConst2 k (cumulConjRaw (fun i ↦ 2 ^ (i + 2)) (fun _ ↦ Nat.one_le_two_pow) q hq
      (wordExtend w) k))

private noncomputable def stageMaxConst (q : ℕ → ℕ) (hq : ∀ i, 20 ≤ q i) (k : ℕ) : ℝ :=
  Finset.univ.sup' ⟨fun _ ↦ false, Finset.mem_univ _⟩ (stageTermConst q hq k)

private lemma one_le_stageMaxConst (q : ℕ → ℕ) (hq : ∀ i, 20 ≤ q i) (k : ℕ) :
    1 ≤ stageMaxConst q hq k := by
  unfold stageMaxConst
  let w0 : Fin k → Bool := fun _ ↦ false
  have h1 : 1 ≤ normStepConst1 k
      (cumulConjRaw (fun _ ↦ 1) (fun _ ↦ le_rfl) q hq (wordExtend w0) k) :=
    (Classical.choose_spec
      (exists_symmCkNorm_comp_stageConjDiff_le 1 (k + 1) (k + 2) le_rfl (Nat.succ_pos k))).1 _
  have h2 : normStepConst1 k
      (cumulConjRaw (fun _ ↦ 1) (fun _ ↦ le_rfl) q hq (wordExtend w0) k) ≤
      stageTermConst q hq k w0 := le_max_left _ _
  exact h1.trans (h2.trans (Finset.le_sup' (stageTermConst q hq k) (Finset.mem_univ w0)))

private lemma symmCkNorm_cumul_le_stageMaxConst (q : ℕ → ℕ) (hq : ∀ i, 20 ≤ q i) (k : ℕ)
    (a : ℕ → Bool) :
    symmCkNorm (k + 2) (cumulConjRaw (fun _ ↦ 1) (fun _ ↦ le_rfl) q hq a (k + 1)) ≤
        stageMaxConst q hq k * (q k : ℝ) ^ ((k + 2) * stageNormExp (k + 1) (k + 2)) ∧
      symmCkNorm (k + 2)
          (cumulConjRaw (fun i ↦ 2 ^ (i + 2)) (fun _ ↦ Nat.one_le_two_pow) q hq a (k + 1)) ≤
        stageMaxConst q hq k * (q k : ℝ) ^ ((k + 2) * stageNormExp (k + 1) (k + 2)) := by
  let w : Fin k → Bool := fun j ↦ a j
  have ha_eq : ∀ i < k, a i = wordExtend w i := fun i hi ↦ by simp [wordExtend, hi, w]
  have hspec₁ := Classical.choose_spec
    (exists_symmCkNorm_comp_stageConjDiff_le 1 (k + 1) (k + 2) le_rfl (Nat.succ_pos k))
  have hspec₂ := Classical.choose_spec
    (exists_symmCkNorm_comp_stageConjDiff_le (2 ^ (k + 2)) (k + 1) (k + 2)
      Nat.one_le_two_pow (Nat.succ_pos k))
  have hsup : stageTermConst q hq k w ≤ stageMaxConst q hq k :=
    Finset.le_sup' (stageTermConst q hq k) (Finset.mem_univ w)
  have hq_nn : 0 ≤ (q k : ℝ) ^ ((k + 2) * stageNormExp (k + 1) (k + 2)) := by positivity
  constructor
  · simp only [cumulConjRaw]
    rw [cumulConjRaw_congr (hq₂ := hq) (fun _ _ ↦ rfl) ha_eq]
    refine (hspec₁.2 _ (hq k) (a k)).trans (mul_le_mul_of_nonneg_right ?_ hq_nn)
    exact (le_max_left _ _).trans hsup
  · simp only [cumulConjRaw]
    rw [cumulConjRaw_congr (hq₂ := hq) (fun _ _ ↦ rfl) ha_eq]
    refine (hspec₂.2 _ (hq k) (a k)).trans (mul_le_mul_of_nonneg_right ?_ hq_nn)
    exact (le_max_right _ _).trans hsup

private structure LiouvillePrefixState (α : ℝ) (m : ℕ) where
  p : ℕ → ℤ
  q : ℕ → ℕ
  hq128 : ∀ i, 128 ≤ q i
  herr_pos : ∀ i < m, 0 < |α - (p i : ℝ) / (q i : ℝ)|

private noncomputable def liouvilleNextChoice {α : ℝ} (hα : Liouville α) (k : ℕ)
    (st : LiouvillePrefixState α k) :
    { pq : ℤ × ℕ //
      let hq20 : ∀ i, 20 ≤ st.q i := fun i ↦ (by norm_num : 20 ≤ 128).trans (st.hq128 i)
      let Q_prev : ℕ := if k = 0 then 1 else st.q (k - 1)
      let B_k : ℕ :=
        if k = 0 then 128
        else max 128 (64 * 2 ^ ((k - 1) + 3) * abcDerivBase ^ (2 * k) *
          ∏ i ∈ Finset.range k, (st.q i) ^ (16 * (i + 1)))
      let ε_prev : ℝ :=
        if k = 0 then 1 else |α - (st.p (k - 1) : ℝ) / (st.q (k - 1) : ℝ)|
      let C_hat : ℝ := stageMaxConst st.q hq20 k
      let E_k : ℕ := (k + 2) * stageNormExp (k + 1) (k + 2) * (k + 2)
      let K_k : ℝ := 2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) * C_hat ^ (k + 2)
      B_k ≤ pq.2 ∧ Q_prev ∣ pq.2 ∧ 0 < |α - (pq.1 : ℝ) / (pq.2 : ℝ)| ∧
        |α - (pq.1 : ℝ) / (pq.2 : ℝ)| < min ε_prev (1 / (K_k * (pq.2 : ℝ) ^ E_k)) } := by
  let hq20 : ∀ i, 20 ≤ st.q i := fun i ↦ (by norm_num : 20 ≤ 128).trans (st.hq128 i)
  let Q_prev : ℕ := if k = 0 then 1 else st.q (k - 1)
  have hQ : 1 ≤ Q_prev := by
    dsimp only [Q_prev]; split_ifs
    · exact le_rfl
    · exact (by norm_num : 1 ≤ 128).trans (st.hq128 _)
  let B_k : ℕ :=
    if k = 0 then 128
    else max 128 (64 * 2 ^ ((k - 1) + 3) * abcDerivBase ^ (2 * k) *
      ∏ i ∈ Finset.range k, (st.q i) ^ (16 * (i + 1)))
  let ε_prev : ℝ :=
    if k = 0 then 1 else |α - (st.p (k - 1) : ℝ) / (st.q (k - 1) : ℝ)|
  have hε : 0 < ε_prev := by
    dsimp only [ε_prev]; split_ifs with hk
    · exact zero_lt_one
    · exact st.herr_pos (k - 1) (by omega)
  let C_hat : ℝ := stageMaxConst st.q hq20 k
  let E_k : ℕ := (k + 2) * stageNormExp (k + 1) (k + 2) * (k + 2)
  let K_k : ℝ := 2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) * C_hat ^ (k + 2)
  have hK1 : 1 ≤ K_k := by
    dsimp only [K_k]
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 (one_le_conjRotConst (k + 1)))
      (one_le_pow₀ (one_le_stageMaxConst st.q hq20 k))
  let step_ex := exists_liouville_rat_step hα Q_prev B_k E_k hQ hε hK1
  let p_new : ℤ := Classical.choose step_ex
  let q_new : ℕ := Classical.choose (Classical.choose_spec step_ex)
  exact ⟨(p_new, q_new), Classical.choose_spec (Classical.choose_spec step_ex)⟩

private noncomputable def liouvilleNextState {α : ℝ} (hα : Liouville α) (k : ℕ)
    (st : LiouvillePrefixState α k) : LiouvillePrefixState α (k + 1) :=
  let ch := liouvilleNextChoice hα k st
  { p := Function.update st.p k ch.1.1
    q := Function.update st.q k ch.1.2
    hq128 := fun i ↦ by
      by_cases hik : i = k
      · rw [hik, Function.update_self]
        have hB : 128 ≤ ch.1.2 := by
          have h1 := ch.2.1
          dsimp only at h1
          split_ifs at h1
          · exact h1
          · exact (le_max_left 128 _).trans h1
        exact hB
      · rw [Function.update_of_ne hik]; exact st.hq128 i
    herr_pos := fun i hi ↦ by
      by_cases hik : i = k
      · rw [hik, Function.update_self, Function.update_self]; exact ch.2.2.2.1
      · rw [Function.update_of_ne hik, Function.update_of_ne hik]
        exact st.herr_pos i (by omega) }

private noncomputable def liouvillePrefixStep {α : ℝ} (hα : Liouville α) :
    ∀ m : ℕ, LiouvillePrefixState α m
  | 0 =>
    { p := fun _ ↦ 0
      q := fun _ ↦ 128
      hq128 := fun _ ↦ le_rfl
      herr_pos := fun _ hi ↦ absurd hi (Nat.not_lt_zero _) }
  | k + 1 => liouvilleNextState hα k (liouvillePrefixStep hα k)

private lemma liouvillePrefixStep_eq_of_lt {α : ℝ} (hα : Liouville α) {i m : ℕ} (him : i < m) :
    (liouvillePrefixStep hα m).p i = (liouvillePrefixStep hα (i + 1)).p i ∧
      (liouvillePrefixStep hα m).q i = (liouvillePrefixStep hα (i + 1)).q i := by
  induction m with
  | zero => exact absurd him (Nat.not_lt_zero _)
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp him) with rfl | hlt
    · exact ⟨rfl, rfl⟩
    · have hne : i ≠ m := hlt.ne
      have h1 : (liouvillePrefixStep hα (m + 1)).p i = (liouvillePrefixStep hα m).p i :=
        Function.update_of_ne hne _ _
      have h2 : (liouvillePrefixStep hα (m + 1)).q i = (liouvillePrefixStep hα m).q i :=
        Function.update_of_ne hne _ _
      exact ⟨h1.trans (ih hlt).1, h2.trans (ih hlt).2⟩

/-- Bundled Liouville AbC approximation data for both the singular ($s_k = 1$) and absolutely
continuous ($s_k = 2^{k+2}$) conjugation families sharing the same sequence $(p_k, q_k)$. -/
structure LiouvilleAbCData (α : ℝ) where
  /-- Numerator sequence $p_{k+1} \in \mathbb{Z}$. -/
  p : ℕ → ℤ
  /-- Denominator sequence $q_{k+1} \in \mathbb{N}$. -/
  q : ℕ → ℕ
  /-- Singular-family (`scale _ = 1`) stage package. -/
  singularDenom : AbCScaleDenom
  /-- Absolutely-continuous-family (`scale k = 2 ^ (k + 2)`) stage package. -/
  absContDenom : AbCScaleDenom
  /-- Shared denominator sequence for `singularDenom`. -/
  singular_q_eq : singularDenom.q = q
  /-- Scale `1` for `singularDenom`. -/
  singular_scale_eq : singularDenom.scale = fun _ ↦ 1
  /-- Shared denominator sequence for `absContDenom`. -/
  absCont_q_eq : absContDenom.q = q
  /-- Scale `2 ^ (k + 2)` for `absContDenom`. -/
  absCont_scale_eq : absContDenom.scale = fun k ↦ 2 ^ (k + 2)
  /-- Monotonicity $|\alpha - p_{k+1}/q_{k+1}| < |\alpha - p_k/q_k|$ of approximation errors. -/
  err_strictAnti : ∀ k : ℕ,
    |α - (p (k + 1) : ℝ) / (q (k + 1) : ℝ)| < |α - (p k : ℝ) / (q k : ℝ)|
  /-- Simultaneous fast-convergence inequality `eq:alpha` for `singularDenom`. -/
  err_singular_le : ∀ (a : ℕ → Bool) (k : ℕ),
    |α - (p k : ℝ) / (q k : ℝ)| ≤
      1 / (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) *
        (symmCkNorm (k + 2) (cumulConjDiff singularDenom a (k + 1))) ^ (k + 2))
  /-- Simultaneous fast-convergence inequality `eq:alpha` for `absContDenom`. -/
  err_absCont_le : ∀ (a : ℕ → Bool) (k : ℕ),
    |α - (p k : ℝ) / (q k : ℝ)| ≤
      1 / (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) *
        (symmCkNorm (k + 2) (cumulConjDiff absContDenom a (k + 1))) ^ (k + 2))

/-- Constructive existence of `LiouvilleAbCData α` for every Liouville number $\alpha$. -/
noncomputable def buildLiouvilleAbCData {α : ℝ} (hα : Liouville α) : LiouvilleAbCData α := by
  let p_seq : ℕ → ℤ := fun k ↦ (liouvillePrefixStep hα (k + 1)).p k
  let q_seq : ℕ → ℕ := fun k ↦ (liouvillePrefixStep hα (k + 1)).q k
  have hp_agree : ∀ {i k : ℕ}, i < k → (liouvillePrefixStep hα k).p i = p_seq i :=
    fun hi ↦ (liouvillePrefixStep_eq_of_lt hα hi).1
  have hq_agree : ∀ {i k : ℕ}, i < k → (liouvillePrefixStep hα k).q i = q_seq i :=
    fun hi ↦ (liouvillePrefixStep_eq_of_lt hα hi).2
  have hstep_props : ∀ k : ℕ,
      let st := liouvillePrefixStep hα k
      let hq20 : ∀ i, 20 ≤ st.q i := fun i ↦ (by norm_num : 20 ≤ 128).trans (st.hq128 i)
      let Q_prev : ℕ := if k = 0 then 1 else st.q (k - 1)
      let B_k : ℕ :=
        if k = 0 then 128
        else max 128 (64 * 2 ^ ((k - 1) + 3) * abcDerivBase ^ (2 * k) *
          ∏ i ∈ Finset.range k, (st.q i) ^ (16 * (i + 1)))
      let ε_prev : ℝ :=
        if k = 0 then 1 else |α - (st.p (k - 1) : ℝ) / (st.q (k - 1) : ℝ)|
      let C_hat : ℝ := stageMaxConst st.q hq20 k
      let E_k : ℕ := (k + 2) * stageNormExp (k + 1) (k + 2) * (k + 2)
      let K_k : ℝ := 2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) * C_hat ^ (k + 2)
      B_k ≤ q_seq k ∧ Q_prev ∣ q_seq k ∧ 0 < |α - (p_seq k : ℝ) / (q_seq k : ℝ)| ∧
        |α - (p_seq k : ℝ) / (q_seq k : ℝ)| <
          min ε_prev (1 / (K_k * (q_seq k : ℝ) ^ E_k)) := fun k ↦ by
    have hp_self : p_seq k = (liouvilleNextChoice hα k (liouvillePrefixStep hα k)).1.1 :=
      Function.update_self k _ _
    have hq_self : q_seq k = (liouvilleNextChoice hα k (liouvillePrefixStep hα k)).1.2 :=
      Function.update_self k _ _
    dsimp only
    rw [hp_self, hq_self]
    exact (liouvilleNextChoice hα k (liouvillePrefixStep hα k)).2
  have hq0_ge : 128 ≤ q_seq 0 := (hstep_props 0).1
  have hq_dvd : ∀ k : ℕ, q_seq k ∣ q_seq (k + 1) := fun k ↦ by
    have hd := (hstep_props (k + 1)).2.1
    simpa [hq_agree (Nat.lt_succ_self k)] using hd
  have hq_growth : ∀ k : ℕ,
      64 * 2 ^ (k + 3) * abcDerivBase ^ (2 * (k + 1)) *
        (∏ i ∈ Finset.range (k + 1), (q_seq i) ^ (16 * (i + 1))) ≤ q_seq (k + 1) := fun k ↦ by
    have hb := (le_max_right 128 _).trans (hstep_props (k + 1)).1
    have hprod : (∏ i ∈ Finset.range (k + 1),
          ((liouvillePrefixStep hα (k + 1)).q i) ^ (16 * (i + 1))) =
        ∏ i ∈ Finset.range (k + 1), (q_seq i) ^ (16 * (i + 1)) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [hq_agree (Finset.mem_range.mp hi)]
    simpa [hprod] using hb
  let P_sing : AbCScaleDenom :=
    { scale := fun _ ↦ 1
      q := q_seq
      one_le_scale := fun _ ↦ le_rfl
      scale_le_two_pow := fun _ ↦ Nat.one_le_two_pow
      q0_ge := hq0_ge
      q_dvd := hq_dvd
      q_growth := hq_growth }
  let P_ac : AbCScaleDenom :=
    { scale := fun k ↦ 2 ^ (k + 2)
      q := q_seq
      one_le_scale := fun _ ↦ Nat.one_le_two_pow
      scale_le_two_pow := fun _ ↦ le_rfl
      q0_ge := hq0_ge
      q_dvd := hq_dvd
      q_growth := hq_growth }
  have herr_anti : ∀ k : ℕ,
      |α - (p_seq (k + 1) : ℝ) / (q_seq (k + 1) : ℝ)| <
        |α - (p_seq k : ℝ) / (q_seq k : ℝ)| := fun k ↦ by
    have hlt := ((hstep_props (k + 1)).2.2.2).trans_le (min_le_left _ _)
    simpa [hp_agree (Nat.lt_succ_self k), hq_agree (Nat.lt_succ_self k)] using hlt
  have herr_both : ∀ (a : ℕ → Bool) (k : ℕ),
      |α - (p_seq k : ℝ) / (q_seq k : ℝ)| ≤
        1 / (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) *
          (symmCkNorm (k + 2) (cumulConjDiff P_sing a (k + 1))) ^ (k + 2)) ∧
      |α - (p_seq k : ℝ) / (q_seq k : ℝ)| ≤
        1 / (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) *
          (symmCkNorm (k + 2) (cumulConjDiff P_ac a (k + 1))) ^ (k + 2)) := fun a k ↦ by
    let st := liouvillePrefixStep hα k
    let hq20 : ∀ i, 20 ≤ st.q i := fun i ↦ (by norm_num : 20 ≤ 128).trans (st.hq128 i)
    let q_upd : ℕ → ℕ := Function.update st.q k (q_seq k)
    have hq_upd20 : ∀ i, 20 ≤ q_upd i := fun i ↦ by
      dsimp only [q_upd]
      by_cases hik : i = k
      · rw [hik, Function.update_self]; exact P_sing.twenty_le_q k
      · rw [Function.update_of_ne hik]; exact hq20 i
    have hq_upd_eq : ∀ i < k + 1, q_upd i = q_seq i := fun i hi ↦ by
      dsimp only [q_upd]
      by_cases hik : i = k
      · rw [hik, Function.update_self]
      · rw [Function.update_of_ne hik]; exact hq_agree (by omega)
    have hChat_eq : stageMaxConst q_upd hq_upd20 k = stageMaxConst st.q hq20 k := by
      unfold stageMaxConst stageTermConst
      refine Finset.sup'_congr _ rfl fun w _ ↦ ?_
      have h1 : cumulConjRaw (fun _ ↦ 1) (fun _ ↦ le_rfl) q_upd hq_upd20 (wordExtend w) k =
          cumulConjRaw (fun _ ↦ 1) (fun _ ↦ le_rfl) st.q hq20 (wordExtend w) k :=
        cumulConjRaw_congr (hq₂ := hq20)
          (fun i hi ↦ Function.update_of_ne hi.ne _ _) (fun _ _ ↦ rfl)
      have h2 : cumulConjRaw (fun i ↦ 2 ^ (i + 2)) (fun _ ↦ Nat.one_le_two_pow) q_upd hq_upd20
            (wordExtend w) k =
          cumulConjRaw (fun i ↦ 2 ^ (i + 2)) (fun _ ↦ Nat.one_le_two_pow) st.q hq20
            (wordExtend w) k :=
        cumulConjRaw_congr (hq₂ := hq20)
          (fun i hi ↦ Function.update_of_ne hi.ne _ _) (fun _ _ ↦ rfl)
      rw [h1, h2]
    obtain ⟨hnorm1, hnorm2⟩ := symmCkNorm_cumul_le_stageMaxConst q_upd hq_upd20 k a
    have hqupd_k : q_upd k = q_seq k := Function.update_self k _ _
    rw [hqupd_k, hChat_eq] at hnorm1 hnorm2
    have hcum1 : cumulConjRaw (fun _ ↦ 1) (fun _ ↦ le_rfl) q_upd hq_upd20 a (k + 1) =
        cumulConjDiff P_sing a (k + 1) :=
      cumulConjRaw_congr (hq₂ := P_sing.twenty_le_q) hq_upd_eq (fun _ _ ↦ rfl)
    have hcum2 : cumulConjRaw (fun i ↦ 2 ^ (i + 2)) (fun _ ↦ Nat.one_le_two_pow) q_upd hq_upd20
          a (k + 1) =
        cumulConjDiff P_ac a (k + 1) :=
      cumulConjRaw_congr (hq₂ := P_ac.twenty_le_q) hq_upd_eq (fun _ _ ↦ rfl)
    rw [hcum1] at hnorm1
    rw [hcum2] at hnorm2
    have hlt_K := ((hstep_props k).2.2.2).trans_le (min_le_right _ _)
    have hpow_id : (stageMaxConst st.q hq20 k *
          (q_seq k : ℝ) ^ ((k + 2) * stageNormExp (k + 1) (k + 2))) ^ (k + 2) =
        (stageMaxConst st.q hq20 k) ^ (k + 2) *
          (q_seq k : ℝ) ^ ((k + 2) * stageNormExp (k + 1) (k + 2) * (k + 2)) := by
      rw [mul_pow, ← pow_mul]
    have hbound_of_norm : ∀ H : SmoothCircleDiff,
        symmCkNorm (k + 2) H ≤ stageMaxConst st.q hq20 k *
          (q_seq k : ℝ) ^ ((k + 2) * stageNormExp (k + 1) (k + 2)) →
        |α - (p_seq k : ℝ) / (q_seq k : ℝ)| ≤
          1 / (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) *
            (symmCkNorm (k + 2) H) ^ (k + 2)) := fun H hH ↦ by
      refine hlt_K.le.trans (one_div_le_one_div_of_le ?_ ?_)
      · have hS1 := one_le_symmCkNorm (by omega : 1 ≤ k + 2) H
        have hC1 := one_le_conjRotConst (k + 1)
        positivity
      · have hS_nn : 0 ≤ symmCkNorm (k + 2) H :=
          zero_le_one.trans (one_le_symmCkNorm (by omega) H)
        have hpref_nn : 0 ≤ 2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) := by
          have := one_le_conjRotConst (k + 1); positivity
        calc 2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) * (symmCkNorm (k + 2) H) ^ (k + 2)
            ≤ 2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) *
                (stageMaxConst st.q hq20 k *
                  (q_seq k : ℝ) ^ ((k + 2) * stageNormExp (k + 1) (k + 2))) ^ (k + 2) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hS_nn hH _) hpref_nn
          _ = (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) *
                (stageMaxConst st.q hq20 k) ^ (k + 2)) *
                (q_seq k : ℝ) ^ ((k + 2) * stageNormExp (k + 1) (k + 2) * (k + 2)) := by
              rw [hpow_id]; ring
    exact ⟨hbound_of_norm _ hnorm1, hbound_of_norm _ hnorm2⟩
  exact
    { p := p_seq
      q := q_seq
      singularDenom := P_sing
      absContDenom := P_ac
      singular_q_eq := rfl
      singular_scale_eq := rfl
      absCont_q_eq := rfl
      absCont_scale_eq := rfl
      err_strictAnti := herr_anti
      err_singular_le := fun a k ↦ (herr_both a k).1
      err_absCont_le := fun a k ↦ (herr_both a k).2 }

/-- Verification of the step and target hypotheses of `abc_convergence_of_step_bounds` from a
monotone error bound `eq:alpha`. -/
theorem step_and_hat_bounds_of_err_le (P : AbCScaleDenom) (p : ℕ → ℤ) (α : ℝ)
    (hanti : ∀ k : ℕ, |α - (p (k + 1) : ℝ) / (P.q (k + 1) : ℝ)| <
      |α - (p k : ℝ) / (P.q k : ℝ)|)
    (herr : ∀ (a : ℕ → Bool) (k : ℕ),
      |α - (p k : ℝ) / (P.q k : ℝ)| ≤
        1 / (2 * ((k : ℝ) + 1) ^ 2 * conjRotConst (k + 1) *
          (symmCkNorm (k + 2) (cumulConjDiff P a (k + 1))) ^ (k + 2))) :
    (∀ (a : ℕ → Bool) (n : ℕ),
      ckDist (n + 1) (abcStageDiff P p a (n + 1)) (abcStageDiff P p a n) ≤
        1 / ((n : ℝ) + 1) ^ 2) ∧
    (∀ (a : ℕ → Bool) (n : ℕ),
      ckDist (n + 1) (abcStageDiff P p a (n + 1)) (abcHatDiff P α a (n + 1)) ≤
        1 / ((n : ℝ) + 1) ^ 2) := by
  constructor
  · intro a n
    have htri : |((p (n + 1) : ℝ) / (P.q (n + 1) : ℝ)) - ((p n : ℝ) / (P.q n : ℝ))| ≤
        2 * |α - (p n : ℝ) / (P.q n : ℝ)| := by
      have h1 := abs_sub_le ((p (n + 1) : ℝ) / (P.q (n + 1) : ℝ)) α ((p n : ℝ) / (P.q n : ℝ))
      rw [abs_sub_comm _ α] at h1
      linarith [hanti n]
    let W := conjRotConst (n + 1) *
      (symmCkNorm (n + 2) (cumulConjDiff P a (n + 1))) ^ (n + 2)
    have hW_pos : 0 < W := by
      dsimp only [W]
      have := one_le_conjRotConst (n + 1)
      have := one_le_symmCkNorm (by omega : 1 ≤ n + 2) (cumulConjDiff P a (n + 1))
      positivity
    have herr' : |α - (p n : ℝ) / (P.q n : ℝ)| ≤ 1 / (2 * ((n : ℝ) + 1) ^ 2 * W) := by
      dsimp only [W]; rw [← mul_assoc]; exact herr a n
    calc ckDist (n + 1) (abcStageDiff P p a (n + 1)) (abcStageDiff P p a n)
        ≤ W * |((p (n + 1) : ℝ) / (P.q (n + 1) : ℝ)) - ((p n : ℝ) / (P.q n : ℝ))| :=
          ckDist_abcStageDiff_succ_le P p a (n + 1) n
      _ ≤ W * (2 * |α - (p n : ℝ) / (P.q n : ℝ)|) :=
          mul_le_mul_of_nonneg_left htri hW_pos.le
      _ ≤ W * (2 * (1 / (2 * ((n : ℝ) + 1) ^ 2 * W))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left herr' (by norm_num)) hW_pos.le
      _ = 1 / ((n : ℝ) + 1) ^ 2 := by field_simp [hW_pos.ne']
  · intro a n
    let W := conjRotConst (n + 1) *
      (symmCkNorm (n + 2) (cumulConjDiff P a (n + 1))) ^ (n + 2)
    have hW_pos : 0 < W := by
      dsimp only [W]
      have := one_le_conjRotConst (n + 1)
      have := one_le_symmCkNorm (by omega : 1 ≤ n + 2) (cumulConjDiff P a (n + 1))
      positivity
    have herr' : |α - (p n : ℝ) / (P.q n : ℝ)| ≤ 1 / (2 * ((n : ℝ) + 1) ^ 2 * W) := by
      dsimp only [W]; rw [← mul_assoc]; exact herr a n
    have hlt_err : |((p (n + 1) : ℝ) / (P.q (n + 1) : ℝ)) - α| ≤
        |α - (p n : ℝ) / (P.q n : ℝ)| := by
      rw [abs_sub_comm]; exact (hanti n).le
    calc ckDist (n + 1) (abcStageDiff P p a (n + 1)) (abcHatDiff P α a (n + 1))
        ≤ W * |((p (n + 1) : ℝ) / (P.q (n + 1) : ℝ)) - α| :=
          ckDist_conj_rot_le (n + 1) (cumulConjDiff P a (n + 1)) _ _
      _ ≤ W * |α - (p n : ℝ) / (P.q n : ℝ)| :=
          mul_le_mul_of_nonneg_left hlt_err hW_pos.le
      _ ≤ W * (1 / (2 * ((n : ℝ) + 1) ^ 2 * W)) :=
          mul_le_mul_of_nonneg_left herr' hW_pos.le
      _ = 1 / (2 * ((n : ℝ) + 1) ^ 2) := by field_simp [hW_pos.ne']
      _ ≤ 1 / ((n : ℝ) + 1) ^ 2 :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- **Lemma 4.9 (`lem:conv`)**: for every Liouville number $\alpha$, the rational sequence
$\alpha_n = p_n / q_n$ from `buildLiouvilleAbCData hα` satisfies $q_{n+1} \ge q_n^{2n}$
(`eq:qGrowth`) and:
1. For every $\mathbf{a} \in \{0, 1\}^\mathbb{N}$, $(T_{\mathbf{a}, n})_{n \in \mathbb{N}}$
   converges in `SmoothCircleDiff` to a smooth circle diffeomorphism $T_{\mathbf{a}}$;
2. $(\hat{T}_{\mathbf{a}, n})_{n \in \mathbb{N}}$ also converges to $T_{\mathbf{a}}$ in
   `SmoothCircleDiff`, and $T_{\mathbf{a}} \in \mathcal{H}^\infty_\alpha$;
3. For every $\varepsilon > 0$ there is $N \in \mathbb{N}$ such that $a_i = b_i$ ($\forall i < N$)
   implies $d_\infty(T_{\mathbf{a}}, T_{\mathbf{b}}) < \varepsilon$ (in particular, $\mathbf{a}
   \mapsto T_{\mathbf{a}}$ is continuous). -/
theorem lem_conv_liouville {α : ℝ} (hα : Liouville α) :
    let D := buildLiouvilleAbCData hα
    (∀ k : ℕ, (D.q k) ^ (2 * (k + 1)) ≤ D.q (k + 1)) ∧
    ∃ T : (ℕ → Bool) → SmoothCircleDiff,
      (∀ a : ℕ → Bool, Tendsto (abcStageDiff D.singularDenom D.p a) atTop (𝓝 (T a))) ∧
      (∀ a : ℕ → Bool, Tendsto (abcHatDiff D.singularDenom α a) atTop (𝓝 (T a))) ∧
      (∀ a : ℕ → Bool, circleRotationNumber (T a) = Int.fract α) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ a b : ℕ → Bool, (∀ i < N, a i = b i) →
        cInftyDist (T a) (T b) < ε) ∧
      Continuous T := by
  let D := buildLiouvilleAbCData hα
  have hq : ∀ k : ℕ, (D.q k) ^ (2 * (k + 1)) ≤ D.q (k + 1) := fun k ↦ by
    simpa only [D.singular_q_eq] using D.singularDenom.pow_le_q_succ k
  obtain ⟨hstep, hhat⟩ := step_and_hat_bounds_of_err_le D.singularDenom D.p α
    (fun k ↦ by simpa only [D.singular_q_eq] using D.err_strictAnti k)
    (fun a k ↦ by simpa only [D.singular_q_eq] using D.err_singular_le a k)
  obtain ⟨T, htend, _, hhat_tend, hrot, hunif, hcont⟩ :=
    abc_convergence_of_step_bounds D.singularDenom D.p α hstep hhat
  exact ⟨hq, T, htend, hhat_tend, hrot, hunif, hcont⟩

end LiouvilleParameterSequenceAndLemma49

end Papers.arxiv_2209_02137
