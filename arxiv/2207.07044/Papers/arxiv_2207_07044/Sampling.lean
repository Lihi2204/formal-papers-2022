module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Giuseppe Carleo, David
   Gosset, Yinchen Liu, "A rapidly mixing Markov chain from any gapped quantum many-body
   system", arXiv:2207.07044, https://arxiv.org/abs/2207.07044, DOI:
   https://doi.org/10.22331/q-2023-11-07-1173. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07044.Defs
public import Papers.arxiv_2207_07044.FixedNodeAndMixing
public import Papers.arxiv_2207_07044.Gillespie

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Off-Diagonal Norm Bound, Ground-State Sampling (Theorem 2), and Appendix C Autocorrelation

Formalizes Section 2.2 (`main.tex` L712–750), Theorem 2 (`thm:main`, `main.tex` L248–260), and
Appendix C (`main.tex` L1075–1081) of Bravyi, Carleo, Gosset, and Liu (`arXiv:2207.07044`):

1. **Eq. `(norm_od)` (`main.tex` L715–718)**:
   $-\langle \psi | F_{\mathsf{od}} | \psi \rangle \le n^k \|H\|$ for any $k$-local $n$-qubit
   Hamiltonian ($n \ge 1$).
2. **Theorem 2 (Ground state sampling, `thm:main`, `main.tex` L248–260, L726–750)**:
   truncated Gillespie's algorithm with cutoff $K = \lceil 4 \epsilon^{-1} t n^k \|H\| \rceil$
   and evolution time $t = \gamma^{-1} \log(2 / (\epsilon \sqrt{\pi^*}))$ makes at most
   $T \le 12 \epsilon^{-1} n^{2k} \|H\| \gamma^{-1} \log(1 / (\epsilon \pi^*))$ amplitude-oracle
   calls, has a nonempty set $S_\epsilon$ of starting states with error prob. $\le \epsilon/4$,
   and for every $x_{in} \in S_\epsilon$ its conditional output distribution is
   $\epsilon$-close to $\pi$ in $\ell_1$ distance (and hence in total variation distance).
3. **Appendix C (`main.tex` L1075–1081)**: exact estimator variance / integrated autocorrelation
   time identity.
-/

public section

namespace Papers.arxiv_2207_07044

open scoped Matrix.Norms.L2Operator BigOperators Matrix

/-! ### 1. Off-Diagonal Norm Bound Eq. `(norm_od)` -/

section SamplingAlgorithm

/-- **Eq. `(norm_od)` (`main.tex` L715–718)**:
For any $k$-local $n$-qubit ($n \ge 1$) real Hamiltonian $H$ and unit vector $\psi$,
$$-\langle \psi | F_{\mathsf{od}} | \psi \rangle \le n^k \|H\|.$$ -/
theorem neg_fixedNodeOffDiag_quadForm_le {n k : ℕ} (hn : 1 ≤ n)
    {H : Matrix (BitString n) (BitString n) ℝ} (hloc : IsKLocalHamiltonian k H)
    {ψ : EuclideanSpace ℝ (BitString n)} (hnorm : ‖ψ‖ = 1) :
    -(inner ℝ ψ ((fixedNodeOffDiag H ψ.ofLp).toEuclideanLin ψ)) ≤ (n : ℝ) ^ k * ‖H‖ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change -(∑ x : BitString n,
    (∑ y : BitString n, fixedNodeOffDiag H ψ.ofLp x y * ψ.ofLp y) * ψ.ofLp x) ≤ (n : ℝ) ^ k * ‖H‖
  have h1 :
      -(∑ x : BitString n,
        (∑ y : BitString n, fixedNodeOffDiag H ψ.ofLp x y * ψ.ofLp y) * ψ.ofLp x) ≤
      ∑ x : BitString n, ∑ y ∈ offDiagHammingBall k x,
        |ψ.ofLp x| * |ψ.ofLp y| * ‖H‖ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    have hsplit : ∑ y : BitString n, -(fixedNodeOffDiag H ψ.ofLp x y * ψ.ofLp y * ψ.ofLp x) =
        ∑ y ∈ offDiagHammingBall k x,
          -(fixedNodeOffDiag H ψ.ofLp x y * ψ.ofLp y * ψ.ofLp x) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hnot ↦ ?_).symm
      rw [mem_offDiagHammingBall] at hnot
      rw [fixedNodeOffDiag_apply]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ↓reduceIte]
        have hgt : k < hammingDist x y := by
          have hyx : y ≠ x := Ne.symm hxy
          by_contra hle
          exact hnot ⟨hyx, not_lt.mp hle⟩
        have hH0 : H x y = 0 := hloc.apply_eq_zero_of_hammingDist_gt hgt
        by_cases hp : 0 < ψ.ofLp x * H x y * ψ.ofLp y
        · rw [fixedNodeHamiltonian_apply_of_signPos hxy hp]; simp
        · rw [fixedNodeHamiltonian_apply_of_signNonpos hxy (not_lt.mp hp), hH0]; simp
    rw [hsplit]
    refine Finset.sum_le_sum fun y hy ↦ ?_
    rw [mem_offDiagHammingBall] at hy
    have hxy : x ≠ y := Ne.symm hy.1
    rw [fixedNodeOffDiag_apply, ite_eq_right_iff.mpr fun h ↦ (hxy h).elim]
    by_cases hp : 0 < ψ.ofLp x * H x y * ψ.ofLp y
    · rw [fixedNodeHamiltonian_apply_of_signPos hxy hp]
      simp only [zero_mul, neg_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (norm_nonneg H)
    · rw [fixedNodeHamiltonian_apply_of_signNonpos hxy (not_lt.mp hp)]
      have hentry : |H x y| ≤ ‖H‖ := by
        simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm H x y
      have habs : -(H x y * ψ.ofLp y * ψ.ofLp x) ≤ |ψ.ofLp x| * |ψ.ofLp y| * |H x y| := by
        have hle := neg_le_abs (H x y * ψ.ofLp y * ψ.ofLp x)
        rw [abs_mul, abs_mul] at hle
        linarith
      exact habs.trans (mul_le_mul_of_nonneg_left hentry
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have h2 : ∑ x : BitString n, ∑ y ∈ offDiagHammingBall k x, |ψ.ofLp x| * |ψ.ofLp y| ≤
      (n : ℝ) ^ k := by
    have hamgm : ∀ x y : BitString n,
        |ψ.ofLp x| * |ψ.ofLp y| ≤ (1 / 2 : ℝ) * ((ψ.ofLp x) ^ 2 + (ψ.ofLp y) ^ 2) := fun x y ↦ by
      have hsq : 0 ≤ (|ψ.ofLp x| - |ψ.ofLp y|) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (ψ.ofLp x), sq_abs (ψ.ofLp y)]
    have hsum_le : ∑ x : BitString n, ∑ y ∈ offDiagHammingBall k x, |ψ.ofLp x| * |ψ.ofLp y| ≤
        (1 / 2 : ℝ) *
          (∑ x : BitString n, ∑ y ∈ offDiagHammingBall k x, (ψ.ofLp x) ^ 2 +
           ∑ x : BitString n, ∑ y ∈ offDiagHammingBall k x, (ψ.ofLp y) ^ 2) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ ↦ hamgm x y
    have hball_eq : ∀ x : BitString n,
        offDiagHammingBall k x = Finset.univ.filter fun y ↦ y ≠ x ∧ hammingDist x y ≤ k := by
      intro x
      ext y
      simp [mem_offDiagHammingBall]
    have hsym : ∑ x : BitString n, ∑ y ∈ offDiagHammingBall k x, (ψ.ofLp y) ^ 2 =
        ∑ x : BitString n, ∑ y ∈ offDiagHammingBall k x, (ψ.ofLp x) ^ 2 := by
      simp_rw [hball_eq, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
      have hiff : (y ≠ x ∧ hammingDist x y ≤ k) ↔ (x ≠ y ∧ hammingDist y x ≤ k) := by
        rw [ne_comm, hammingDist_comm]
      by_cases h : y ≠ x ∧ hammingDist x y ≤ k
      · simp [h, hiff.mp h]
      · simp [h, mt hiff.mpr h]
    rw [hsym] at hsum_le
    have hsum_sq : ∑ x : BitString n, (ψ.ofLp x) ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq ψ
      rw [hnorm, one_pow] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
    have hcard_le : ∑ x : BitString n, ∑ _y ∈ offDiagHammingBall k x, (ψ.ofLp x) ^ 2 ≤
        (n : ℝ) ^ k := by
      calc ∑ x : BitString n, ∑ _y ∈ offDiagHammingBall k x, (ψ.ofLp x) ^ 2
          = ∑ x : BitString n, ((offDiagHammingBall k x).card : ℝ) * (ψ.ofLp x) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ ↦ by simp
        _ ≤ ∑ x : BitString n, (n : ℝ) ^ k * (ψ.ofLp x) ^ 2 := by
            refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast card_offDiagHammingBall_le_pow hn k x
        _ = (n : ℝ) ^ k * ∑ x : BitString n, (ψ.ofLp x) ^ 2 := by rw [← Finset.mul_sum]
        _ = (n : ℝ) ^ k := by rw [hsum_sq, mul_one]
    linarith
  calc -(∑ x : BitString n,
        (∑ y : BitString n, fixedNodeOffDiag H ψ.ofLp x y * ψ.ofLp y) * ψ.ofLp x)
      ≤ ∑ x : BitString n, ∑ y ∈ offDiagHammingBall k x, |ψ.ofLp x| * |ψ.ofLp y| * ‖H‖ := h1
    _ = (∑ x : BitString n, ∑ y ∈ offDiagHammingBall k x, |ψ.ofLp x| * |ψ.ofLp y|) * ‖H‖ := by
        simp_rw [← Finset.sum_mul]
    _ ≤ (n : ℝ) ^ k * ‖H‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg H)

/-! ### 2. Truncated Gillespie's Algorithm and Theorem 2 (`thm:main`) -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Output distribution of the $K$-truncated Gillespie algorithm (`main.tex` L727–736):
`some y` is returned if fewer than `K` flips occur by time `t` and the state at time `t` is `y`;
`none` (error declared) is returned if at least `K` flips occur by time `t`. -/
noncomputable def truncatedGillespieDist (G : Matrix ι ι ℝ) (K : ℕ) (t : ℝ) (x_in : ι) :
    Option ι → ℝ
  | some y => ∑ k ∈ Finset.range K, gillespieFlipMatrix G k t y x_in
  | none => 1 - ∑ y : ι, ∑ k ∈ Finset.range K, gillespieFlipMatrix G k t y x_in

/-- Error probability $P(E, x_{in}, t) = \Pr[m(x_{in}, t) \ge K]$ of the $K$-truncated Gillespie
algorithm (`main.tex` L732). -/
noncomputable def truncatedGillespieErrorProb (G : Matrix ι ι ℝ) (K : ℕ) (t : ℝ) (x_in : ι) : ℝ :=
  truncatedGillespieDist G K t x_in none

/-- Conditional output distribution $\tilde{\pi}_t(y)$ of the $K$-truncated Gillespie algorithm
given that no error is declared (`main.tex` L731–736). -/
noncomputable def truncatedGillespieCondDist (G : Matrix ι ι ℝ) (K : ℕ) (t : ℝ) (x_in : ι)
    (y : ι) : ℝ :=
  truncatedGillespieDist G K t x_in (some y) / (1 - truncatedGillespieErrorProb G K t x_in)

theorem truncatedGillespieErrorProb_eq_tsum {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) (x_in : ι) :
    truncatedGillespieErrorProb G K t x_in =
      ∑' k : ℕ, gillespieFlipCountProb G (k + K) t x_in := by
  have hhs := hasSum_gillespieFlipCountProb hM hcol ht x_in
  have hsplit := hhs.summable.sum_add_tsum_nat_add K
  rw [hhs.tsum_eq] at hsplit
  have hswap : ∑ y : ι, ∑ k ∈ Finset.range K, gillespieFlipMatrix G k t y x_in =
      ∑ k ∈ Finset.range K, gillespieFlipCountProb G k t x_in := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ (gillespieFlipCountProb_eq G k t x_in).symm
  unfold truncatedGillespieErrorProb truncatedGillespieDist
  rw [hswap]
  linarith

theorem truncatedGillespieErrorProb_nonneg {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) (x_in : ι) :
    0 ≤ truncatedGillespieErrorProb G K t x_in := by
  rw [truncatedGillespieErrorProb_eq_tsum hM hcol K ht x_in]
  exact tsum_nonneg fun k ↦ gillespieFlipCountProb_nonneg hM (k + K) ht x_in

/-- Markov's inequality for the flip count $m(x_{in}, t)$:
$K \cdot P(E, x_{in}, t) \le \mathbb{E}[m(x_{in}, t)]$. -/
theorem markov_truncatedGillespieErrorProb {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) (x_in : ι) :
    (K : ℝ) * truncatedGillespieErrorProb G K t x_in ≤ expectedFlips G x_in t := by
  rw [truncatedGillespieErrorProb_eq_tsum hM hcol K ht x_in, expectedFlips_eq]
  have hsumm_p := (hasSum_gillespieFlipCountProb hM hcol ht x_in).summable
  have hsumm_m := summable_mul_gillespieFlipCountProb hM hcol ht x_in
  have h1 : (K : ℝ) * ∑' k : ℕ, gillespieFlipCountProb G (k + K) t x_in =
      ∑' k : ℕ, (K : ℝ) * gillespieFlipCountProb G (k + K) t x_in := by
    rw [tsum_mul_left]
  rw [h1]
  have htail_le : ∑' k : ℕ, (K : ℝ) * gillespieFlipCountProb G (k + K) t x_in ≤
      ∑' k : ℕ, ((k + K : ℕ) : ℝ) * gillespieFlipCountProb G (k + K) t x_in := by
    refine (((summable_nat_add_iff K).mpr hsumm_p).mul_left (K : ℝ)).tsum_le_tsum (fun k ↦ ?_)
      ((summable_nat_add_iff K).mpr hsumm_m)
    refine mul_le_mul_of_nonneg_right ?_ (gillespieFlipCountProb_nonneg hM (k + K) ht x_in)
    exact_mod_cast Nat.le_add_left K k
  have hsplit := hsumm_m.sum_add_tsum_nat_add K
  have hhead_nn : 0 ≤ ∑ k ∈ Finset.range K, (k : ℝ) * gillespieFlipCountProb G k t x_in :=
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg (Nat.cast_nonneg k) (gillespieFlipCountProb_nonneg hM k ht x_in)
  linarith

/-- Conditioning $\ell_1$ perturbation bound (`main.tex` L734–739):
if $p = P(E, x_{in}, t) < 1$, then $\|\tilde{\pi}_t - \pi_t\|_1 \le 2 p$. -/
theorem l1Dist_truncatedGillespieCondDist_le {G : Matrix ι ι ℝ} (hM : G.IsMetzler)
    (hcol : ∀ y : ι, ∑ x : ι, G x y = 0) (K : ℕ) {t : ℝ} (ht : 0 ≤ t) (x_in : ι)
    (hlt : truncatedGillespieErrorProb G K t x_in < 1) :
    l1Dist (truncatedGillespieCondDist G K t x_in) (ctmcDist G x_in t) ≤
      2 * truncatedGillespieErrorProb G K t x_in := by
  let p := truncatedGillespieErrorProb G K t x_in
  have hp_nn : 0 ≤ p := truncatedGillespieErrorProb_nonneg hM hcol K ht x_in
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hlt
  -- Decompose `π_t y = trunc y + rem y`, where `rem y = ∑' k, P_{k+K}(t) y x_in ≥ 0`.
  let trunc : ι → ℝ := fun y ↦ truncatedGillespieDist G K t x_in (some y)
  let rem : ι → ℝ := fun y ↦ ∑' k : ℕ, gillespieFlipMatrix G (k + K) t y x_in
  have htrunc_nn : ∀ y : ι, 0 ≤ trunc y := fun y ↦
    Finset.sum_nonneg fun k _ ↦ gillespieFlipMatrix_nonneg hM k ht y x_in
  have hrem_nn : ∀ y : ι, 0 ≤ rem y := fun y ↦
    tsum_nonneg fun k ↦ gillespieFlipMatrix_nonneg hM (k + K) ht y x_in
  have hdecomp : ∀ y : ι, ctmcDist G x_in t y = trunc y + rem y := by
    intro y
    rw [ctmcDist_apply]
    have hhs := (fact_gillespie_output hM hcol ht y x_in).1
    have hsplit := hhs.summable.sum_add_tsum_nat_add K
    rw [hhs.tsum_eq] at hsplit
    exact hsplit.symm
  have hsum_trunc : ∑ y : ι, trunc y = 1 - p := by
    dsimp only [p, truncatedGillespieErrorProb, truncatedGillespieDist, trunc]
    ring
  have hsum_rem : ∑ y : ι, rem y = p := by
    have h1 : ∑ y : ι, ctmcDist G x_in t y = 1 := by
      simpa [ctmcDist_apply] using sum_col_exp_eq_one hcol t x_in
    have h2 : ∑ y : ι, ctmcDist G x_in t y = ∑ y : ι, trunc y + ∑ y : ι, rem y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ ↦ hdecomp y
    linarith
  rw [l1Dist_eq]
  calc ∑ y : ι, |truncatedGillespieCondDist G K t x_in y - ctmcDist G x_in t y|
      = ∑ y : ι, |p * (trunc y / (1 - p)) - rem y| := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hdecomp y]
        change |trunc y / (1 - p) - (trunc y + rem y)| = _
        congr 1
        field_simp [h1mp_pos.ne']
        ring
    _ ≤ ∑ y : ι, (p * (trunc y / (1 - p)) + rem y) := by
        refine Finset.sum_le_sum fun y _ ↦ ?_
        have h1 : 0 ≤ p * (trunc y / (1 - p)) :=
          mul_nonneg hp_nn (div_nonneg (htrunc_nn y) h1mp_pos.le)
        exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg h1, abs_of_nonneg (hrem_nn y)])
    _ = p * ((∑ y : ι, trunc y) / (1 - p)) + ∑ y : ι, rem y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    _ = 2 * p := by
        rw [hsum_trunc, hsum_rem, div_self h1mp_pos.ne']
        ring

/-- **Theorem 2 (Ground state sampling, `thm:main`, `main.tex` L248–260, L726–750)**:
For any $k$-local $n$-qubit ($n \ge 1$) real Hamiltonian $H$ with unique ground state $\psi$
satisfying Eq. `(eq:pos)` and spectral gap $\gamma > 0$, let $\pi(x) = \psi(x)^2$ and
$\pi^* = \min_x \pi(x)$. For any precision $\epsilon \in (0, 1]$:
- Let $t = \gamma^{-1} \log(2 / (\epsilon \sqrt{\pi^*}))$ and cutoff
  $K = \lceil 4 \epsilon^{-1} t n^k \|H\| \rceil$.
- The $K$-truncated Gillespie algorithm makes at most $T = K \cdot n^k$ amplitude-oracle calls
  (at most $n^k$ off-diagonal neighbors queried per flip iteration), satisfying
  $$T \le 12 \epsilon^{-1} n^{2k} \|H\| \gamma^{-1} \log(1 / (\epsilon \pi^*)).$$
- The set $S_\epsilon = \{x_{in} : P(\text{error} \mid x_{in}) \le \epsilon / 4\}$ is nonempty.
- For every $x_{in} \in S_\epsilon$, the conditional output distribution $\tilde{\pi}_t$ given no
  error is well-defined (`P(error) < 1`), sums to `1`, is nonnegative, and satisfies
  $\|\tilde{\pi}_t - \pi\|_1 \le \epsilon$. -/
theorem theorem_ground_state_sampling {n k : ℕ} (hn : 1 ≤ n)
    {H : Matrix (BitString n) (BitString n) ℝ} (hloc : IsKLocalHamiltonian k H)
    {ψ : EuclideanSpace ℝ (BitString n)} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp) {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    let G := fixedNodeGenerator H ψ.ofLp
    let π := realGroundStateDist ψ.ofLp
    let π_star := minProb π
    let γ := spectralGap hgs.isHermitian hgs.card_ge_two
    let t := γ⁻¹ * Real.log (2 / (ε * Real.sqrt π_star))
    let K : ℕ := Nat.ceil (4 * ε⁻¹ * t * (n : ℝ) ^ k * ‖H‖)
    let T : ℕ := K * n ^ k
    let S_eps : Set (BitString n) := {x_in | truncatedGillespieErrorProb G K t x_in ≤ ε / 4}
    ((T : ℝ) ≤ (12 * ε⁻¹ * (n : ℝ) ^ (2 * k) * ‖H‖ / γ) * Real.log (1 / (ε * π_star))) ∧
    S_eps.Nonempty ∧
    (∀ x_in ∈ S_eps,
      truncatedGillespieErrorProb G K t x_in < 1 ∧
      (∀ y : BitString n, 0 ≤ truncatedGillespieCondDist G K t x_in y) ∧
      (∑ y : BitString n, truncatedGillespieCondDist G K t x_in y = 1) ∧
      l1Dist (truncatedGillespieCondDist G K t x_in) π ≤ ε) := by
  let G := fixedNodeGenerator H ψ.ofLp
  let π := realGroundStateDist ψ.ofLp
  let π_star := minProb π
  let γ := spectralGap hgs.isHermitian hgs.card_ge_two
  let t := γ⁻¹ * Real.log (2 / (ε * Real.sqrt π_star))
  let M_cut : ℝ := 4 * ε⁻¹ * t * (n : ℝ) ^ k * ‖H‖
  let K : ℕ := Nat.ceil M_cut
  have hγ_pos : 0 < γ := hgs.spectralGap_pos
  have hH_pos : 0 < ‖H‖ := norm_pos_of_spectralGap_pos hgs.isHermitian hgs.card_ge_two hγ_pos
  have hH_ge : γ ≤ 2 * ‖H‖ := spectralGap_le_two_mul_norm hgs.isHermitian hgs.card_ge_two
  have hπ_pos : ∀ x : BitString n, 0 < π x := fun x ↦ realGroundStateDist_pos hpos x
  have hπ_sum : ∑ x : BitString n, π x = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq ψ
    rw [hgs.norm_eq_one, one_pow] at hsq
    simpa [π, realGroundStateDist_apply, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hπstar_pos : 0 < π_star := minProb_pos hπ_pos
  have hπstar_le_half : π_star ≤ (2 : ℝ)⁻¹ := by
    have hle := minProb_le_inv_card hπ_sum
    have hcard : (2 : ℝ) ≤ (Fintype.card (BitString n) : ℝ) := by
      exact_mod_cast hgs.card_ge_two
    exact hle.trans (inv_anti₀ (by norm_num) hcard)
  have hsqrt_le_one : Real.sqrt π_star ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have harg_ge_two : (2 : ℝ) ≤ 2 / (ε * Real.sqrt π_star) := by
    rw [le_div_iff₀ (mul_pos hε_pos (Real.sqrt_pos.mpr hπstar_pos))]
    have hprod_le : ε * Real.sqrt π_star ≤ 1 := by nlinarith [Real.sqrt_nonneg π_star]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (2 / (ε * Real.sqrt π_star)) :=
    Real.log_le_log (by norm_num) harg_ge_two
  have ht_ge : γ⁻¹ * Real.log 2 ≤ t :=
    mul_le_mul_of_nonneg_left hlog_ge (inv_nonneg.mpr hγ_pos.le)
  have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos (inv_pos.mpr hγ_pos) hlog2_pos) ht_ge
  -- Compare `log (2 / (ε * √π*)) ≤ (3 / 2) * log (1 / (ε * π*))`.
  have hlog_cmp : Real.log (2 / (ε * Real.sqrt π_star)) ≤
      (3 / 2 : ℝ) * Real.log (1 / (ε * π_star)) := by
    have hinv_pi_ge : (2 : ℝ) ≤ 1 / π_star := by
      rw [le_div_iff₀ hπstar_pos]
      linarith
    have hlog_inv_pi : Real.log 2 ≤ Real.log (1 / π_star) :=
      Real.log_le_log (by norm_num) hinv_pi_ge
    have hlog_inv_eps : 0 ≤ Real.log (1 / ε) :=
      Real.log_nonneg ((one_le_div hε_pos).mpr hε_le)
    have h1 : Real.log (2 / (ε * Real.sqrt π_star)) =
        Real.log 2 + Real.log (1 / ε) + (1 / 2 : ℝ) * Real.log (1 / π_star) := by
      rw [Real.log_div (by norm_num) (mul_pos hε_pos (Real.sqrt_pos.mpr hπstar_pos)).ne',
        Real.log_mul hε_pos.ne' (Real.sqrt_pos.mpr hπstar_pos).ne',
        Real.log_sqrt hπstar_pos.le, Real.log_div one_ne_zero hε_pos.ne',
        Real.log_div one_ne_zero hπstar_pos.ne', Real.log_one]
      ring
    have h2 : Real.log (1 / (ε * π_star)) = Real.log (1 / ε) + Real.log (1 / π_star) := by
      rw [Real.log_div one_ne_zero (mul_pos hε_pos hπstar_pos).ne',
        Real.log_mul hε_pos.ne' hπstar_pos.ne',
        Real.log_div one_ne_zero hε_pos.ne', Real.log_div one_ne_zero hπstar_pos.ne',
        Real.log_one]
      ring
    rw [h1, h2]
    linarith
  -- Show `1 ≤ M_cut` so `K = ⌈M_cut⌉ ≤ 2 * M_cut`.
  have hM_ge_one : 1 ≤ M_cut := by
    have h2log2 : (1 : ℝ) ≤ 2 * Real.log 2 := by
      have hexp : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hlog4 : (1 : ℝ) < Real.log 4 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (Real.exp_pos 1) hexp
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        have hsq : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
        rw [hsq, Real.log_pow]
        norm_num
      linarith
    have hnk_ge : (1 : ℝ) ≤ (n : ℝ) ^ k := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact one_le_pow₀ hn1
    have hinv_eps_ge : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε_pos).mpr hε_le
    have hprod_H : γ⁻¹ * ‖H‖ ≥ (2 : ℝ)⁻¹ := by
      rw [ge_iff_le, inv_mul_eq_div, le_div_iff₀ hγ_pos]
      linarith
    calc (1 : ℝ) ≤ 2 * Real.log 2 := h2log2
      _ = 4 * 1 * (Real.log 2 * (2 : ℝ)⁻¹) * 1 := by ring
      _ ≤ 4 * ε⁻¹ * (t * ‖H‖) * (n : ℝ) ^ k := by
          have htH : Real.log 2 * (2 : ℝ)⁻¹ ≤ t * ‖H‖ := by
            calc Real.log 2 * (2 : ℝ)⁻¹
                ≤ Real.log 2 * (γ⁻¹ * ‖H‖) :=
                  mul_le_mul_of_nonneg_left hprod_H hlog2_pos.le
              _ = (γ⁻¹ * Real.log 2) * ‖H‖ := by ring
              _ ≤ t * ‖H‖ := mul_le_mul_of_nonneg_right ht_ge hH_pos.le
          have h4e : 4 * 1 ≤ 4 * ε⁻¹ := by linarith
          have h12 : 4 * 1 * (Real.log 2 * (2 : ℝ)⁻¹) ≤ 4 * ε⁻¹ * (t * ‖H‖) :=
            mul_le_mul h4e htH (mul_nonneg hlog2_pos.le (by norm_num)) (by positivity)
          exact mul_le_mul h12 hnk_ge zero_le_one (by positivity)
      _ = M_cut := by dsimp only [M_cut]; ring
  have hK_le : (K : ℝ) ≤ 2 * M_cut := by
    have hlt : (K : ℝ) < M_cut + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  -- Part 1: Explicit query complexity bound.
  have hT_bound :
      ((K * n ^ k : ℕ) : ℝ) ≤
        (12 * ε⁻¹ * (n : ℝ) ^ (2 * k) * ‖H‖ / γ) * Real.log (1 / (ε * π_star)) := by
    rw [Nat.cast_mul, Nat.cast_pow]
    have hpow2 : (n : ℝ) ^ k * (n : ℝ) ^ k = (n : ℝ) ^ (2 * k) := by
      rw [← pow_add, two_mul]
    have hM_le : M_cut ≤ (6 * ε⁻¹ * (n : ℝ) ^ k * ‖H‖ / γ) * Real.log (1 / (ε * π_star)) := by
      dsimp only [M_cut, t]
      have hfac : 4 * ε⁻¹ * (γ⁻¹ * Real.log (2 / (ε * Real.sqrt π_star))) * (n : ℝ) ^ k * ‖H‖ =
          (4 * ε⁻¹ * (n : ℝ) ^ k * ‖H‖ / γ) * Real.log (2 / (ε * Real.sqrt π_star)) := by
        rw [div_eq_mul_inv]; ring
      rw [hfac]
      calc (4 * ε⁻¹ * (n : ℝ) ^ k * ‖H‖ / γ) * Real.log (2 / (ε * Real.sqrt π_star))
          ≤ (4 * ε⁻¹ * (n : ℝ) ^ k * ‖H‖ / γ) *
              ((3 / 2 : ℝ) * Real.log (1 / (ε * π_star))) := by
            refine mul_le_mul_of_nonneg_left hlog_cmp ?_
            positivity
        _ = (6 * ε⁻¹ * (n : ℝ) ^ k * ‖H‖ / γ) * Real.log (1 / (ε * π_star)) := by ring
    calc (K : ℝ) * (n : ℝ) ^ k
        ≤ (2 * M_cut) * (n : ℝ) ^ k := mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ ≤ (2 * ((6 * ε⁻¹ * (n : ℝ) ^ k * ‖H‖ / γ) * Real.log (1 / (ε * π_star)))) * (n : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le (by norm_num)) (by positivity)
      _ = (12 * ε⁻¹ * ((n : ℝ) ^ k * (n : ℝ) ^ k) * ‖H‖ / γ) * Real.log (1 / (ε * π_star)) := by
          ring
      _ = (12 * ε⁻¹ * (n : ℝ) ^ (2 * k) * ‖H‖ / γ) * Real.log (1 / (ε * π_star)) := by
          rw [hpow2]
  -- Part 2: Nonemptiness of `S_eps` via Lemma 4 + Eq. (norm_od) + Markov's inequality.
  have hS_nonempty :
      ({x_in : BitString n | truncatedGillespieErrorProb G K t x_in ≤ ε / 4}).Nonempty := by
    have hK_pos : (0 : ℝ) < (K : ℝ) :=
      lt_of_lt_of_le zero_lt_one (hM_ge_one.trans (Nat.le_ceil M_cut))
    have havg : ∑ x : BitString n, π x * truncatedGillespieErrorProb G K t x ≤ ε / 4 := by
      have hK_mul : (K : ℝ) * ∑ x : BitString n, π x * truncatedGillespieErrorProb G K t x ≤
          t * (n : ℝ) ^ k * ‖H‖ := by
        rw [Finset.mul_sum]
        calc ∑ x : BitString n, (K : ℝ) * (π x * truncatedGillespieErrorProb G K t x)
            = ∑ x : BitString n, π x * ((K : ℝ) * truncatedGillespieErrorProb G K t x) := by
              refine Finset.sum_congr rfl fun x _ ↦ by ring
          _ ≤ ∑ x : BitString n, π x * expectedFlips G x t := by
              refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
                (markov_truncatedGillespieErrorProb (isMetzler_fixedNodeGenerator H ψ.ofLp)
                  (sum_col_fixedNodeGenerator H ψ.ofLp) K ht_pos.le x) (hπ_pos x).le
          _ = -t * inner ℝ ψ ((fixedNodeOffDiag H ψ.ofLp).toEuclideanLin ψ) :=
              lemma_average_flips hgs hpos ht_pos.le
          _ = t * (-(inner ℝ ψ ((fixedNodeOffDiag H ψ.ofLp).toEuclideanLin ψ))) := by ring
          _ ≤ t * ((n : ℝ) ^ k * ‖H‖) :=
              mul_le_mul_of_nonneg_left
                (neg_fixedNodeOffDiag_quadForm_le hn hloc hgs.norm_eq_one) ht_pos.le
          _ = t * (n : ℝ) ^ k * ‖H‖ := by ring
      have hM_le_K : M_cut ≤ (K : ℝ) := Nat.le_ceil M_cut
      have h1 : (K : ℝ) * (∑ x : BitString n, π x * truncatedGillespieErrorProb G K t x) ≤
          (K : ℝ) * (ε / 4) := by
        calc (K : ℝ) * (∑ x : BitString n, π x * truncatedGillespieErrorProb G K t x)
            ≤ t * (n : ℝ) ^ k * ‖H‖ := hK_mul
          _ = M_cut * (ε / 4) := by
              dsimp only [M_cut]
              field_simp [hε_pos.ne']
          _ ≤ (K : ℝ) * (ε / 4) := mul_le_mul_of_nonneg_right hM_le_K (by positivity)
      exact le_of_mul_le_mul_left h1 hK_pos
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hall_gt : ∀ x : BitString n, ε / 4 < truncatedGillespieErrorProb G K t x := by
      intro x
      by_contra hle
      have hmem : x ∈ ({x_in : BitString n | truncatedGillespieErrorProb G K t x_in ≤ ε / 4}) :=
        not_lt.mp hle
      rw [hempty] at hmem
      exact hmem
    have hstrict : ε / 4 < ∑ x : BitString n, π x * truncatedGillespieErrorProb G K t x := by
      calc ε / 4 = ∑ x : BitString n, π x * (ε / 4) := by rw [← Finset.sum_mul, hπ_sum, one_mul]
        _ < ∑ x : BitString n, π x * truncatedGillespieErrorProb G K t x :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ ↦
              mul_lt_mul_of_pos_left (hall_gt x) (hπ_pos x)
    linarith
  -- Part 3: Conditional accuracy for every `x_in ∈ S_eps`.
  refine ⟨hT_bound, hS_nonempty, fun x_in hx_in ↦ ?_⟩
  have herr_le : truncatedGillespieErrorProb G K t x_in ≤ ε / 4 := hx_in
  have herr_lt : truncatedGillespieErrorProb G K t x_in < 1 := by linarith
  have h1mp_pos : 0 < 1 - truncatedGillespieErrorProb G K t x_in := sub_pos.mpr herr_lt
  have hcond_nn : ∀ y : BitString n, 0 ≤ truncatedGillespieCondDist G K t x_in y := fun y ↦
    div_nonneg (Finset.sum_nonneg fun j _ ↦
      gillespieFlipMatrix_nonneg (isMetzler_fixedNodeGenerator H ψ.ofLp) j ht_pos.le y x_in)
      h1mp_pos.le
  have hcond_sum : ∑ y : BitString n, truncatedGillespieCondDist G K t x_in y = 1 := by
    unfold truncatedGillespieCondDist
    rw [← Finset.sum_div]
    have hnum : ∑ y : BitString n, truncatedGillespieDist G K t x_in (some y) =
        1 - truncatedGillespieErrorProb G K t x_in := by
      unfold truncatedGillespieErrorProb truncatedGillespieDist
      ring
    rw [hnum, div_self h1mp_pos.ne']
  have htrunc_dist :
      l1Dist (truncatedGillespieCondDist G K t x_in) (ctmcDist G x_in t) ≤ ε / 2 := by
    have h := l1Dist_truncatedGillespieCondDist_le (isMetzler_fixedNodeGenerator H ψ.ofLp)
      (sum_col_fixedNodeGenerator H ψ.ofLp) K ht_pos.le x_in herr_lt
    linarith
  have hmix_dist : l1Dist (ctmcDist G x_in t) π ≤ ε / 2 := by
    have h1 := (theorem_rapid_mixing hgs hpos).2.2.2 t ht_pos.le x_in
    have hpi_ge : Real.sqrt π_star ≤ Real.sqrt (π x_in) :=
      Real.sqrt_le_sqrt (minProb_le π x_in)
    have hexp_eq : Real.exp (-(γ * t)) = ε * Real.sqrt π_star / 2 := by
      have hgt : -(γ * t) = -Real.log (2 / (ε * Real.sqrt π_star)) := by
        dsimp only [t]
        field_simp [hγ_pos.ne']
      rw [hgt, Real.exp_neg, Real.exp_log (div_pos (by norm_num)
        (mul_pos hε_pos (Real.sqrt_pos.mpr hπstar_pos))), inv_div]
    have hbound : Real.exp (-(γ * t)) / Real.sqrt (π x_in) ≤ ε / 2 := by
      rw [hexp_eq]
      have hdiv : ε * Real.sqrt π_star / 2 / Real.sqrt (π x_in) ≤
          ε * Real.sqrt (π x_in) / 2 / Real.sqrt (π x_in) := by
        refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpi_ge hε_pos.le) (by norm_num)
      refine hdiv.trans_eq ?_
      have hsq_ne : Real.sqrt (π x_in) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos x_in)).ne'
      field_simp [hsq_ne]
    exact h1.trans hbound
  exact ⟨herr_lt, hcond_nn, hcond_sum,
    (l1Dist_triangle _ (ctmcDist G x_in t) π).trans (by linarith)⟩

end SamplingAlgorithm

/-! ### 3. Appendix C: Autocorrelation Variance Formula (`main.tex` L1075–1081) -/

section Autocorrelation

/-- Exact finite-sum variance / integrated autocorrelation time identity from Appendix C
(`main.tex` L1075–1081): if $\mathrm{cov}(i, j) = \sigma^2 \mathrm{cor}(i, j)$ and
$\sum_{j=1}^N \mathrm{cor}(i, j) = \tau_f$ is independent of $i$, then
$\frac{1}{N^2} \sum_{i, j} \mathrm{cov}(i, j) = \frac{\sigma^2 \tau_f}{N}$. -/
theorem estimator_variance_eq_autocorrelation {N : ℕ} (hN : 0 < N) (σ_sq τ_f : ℝ)
    (cov cor : Fin N → Fin N → ℝ)
    (hcov : ∀ i j : Fin N, cov i j = σ_sq * cor i j)
    (hτ : ∀ i : Fin N, ∑ j : Fin N, cor i j = τ_f) :
    ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, cov i j = σ_sq * τ_f / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ i : Fin N, ∑ j : Fin N, cov i j = (N : ℝ) * (σ_sq * τ_f) := by
    simp_rw [hcov, ← Finset.mul_sum, hτ]
    simp [Finset.sum_const, Fintype.card_fin]
    ring
  rw [hsum]
  field_simp [hN_ne]

end Autocorrelation

end Papers.arxiv_2207_07044
