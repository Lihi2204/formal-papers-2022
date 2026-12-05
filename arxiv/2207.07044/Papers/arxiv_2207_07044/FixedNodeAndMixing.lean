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

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.StatisticalDistance.TotalVariation
public import Papers.arxiv_2207_07044.Defs
public import Papers.arxiv_2207_07044.RealReduction

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Fixed-Node Hamiltonian, CTMC Generator, and Rapid Mixing (Lemmas 2–3 & Theorem 1)

Formalizes the fixed-node Hamiltonian construction and rapid mixing proof of Bravyi, Carleo,
Gosset, and Liu, *"A rapidly mixing Markov chain from any gapped quantum many-body system"*
(`arXiv:2207.07044`, `main.tex` L222–238, L331–586):

1. **Lemma 2 (`lemma:fixed_node`, `main.tex` L368–425)**: the fixed-node Hamiltonian $F$ is real
   symmetric, stoquastic after the sign-flip basis change
   $|x\rangle \mapsto \mathrm{sign}(\psi_x)|x\rangle$, satisfies $F|\psi\rangle = H|\psi\rangle$
   (Eq. `(eq1)`) and $F \ge H$ via the exact sum-of-squares identity (Eq. `(eq2)`), shares the
   unique ground state $\psi$ and ground energy $\lambda_1(F) = \lambda_1(H)$, and obeys
   $\gamma_F \ge \gamma_H$ (Eq. `(eq3)`).
2. **Lemma 3 (`lemma:gen`, `main.tex` L484–518)**: the generator $G = D(\lambda_1(F) I - F)D^{-1}$
   (Eqs. `(G)`, `(Gxy)`) has real non-positive eigenvalues with largest $0$ and second-largest
   $-\gamma_F$, strictly negative diagonal entries $G_{xx} < 0$, column-stochastic exponential
   $e^{Gt}$ for all $t \ge 0$ (via `PaperLib.LinearAlgebra.Matrix.Metzler`), and unique steady
   state $\pi(x) = \psi(x)^2$.
3. **Theorem 1 (`thm:main1`, `main.tex` L222–238, L521–586)**: $e^{Gt}$ obeys detailed balance
   (Eq. `(db)`) and rapid mixing
   $\|\pi_t - \pi\|_1 \le e^{-\gamma_F t} / \sqrt{\pi(x_{in})}
   \le e^{-\gamma t} / \sqrt{\pi(x_{in})}$ (Eqs. `(eq:gfbound)`, `(eq:dist_t)`).

## Main results

- `fixedNodeHamiltonian_sub_quadForm_eq`: exact sum-of-squares formula Eq. `(eq2)`.
- `lemma_fixed_node`: Lemma 2 (`lemma:fixed_node`).
- `fixedNodeGenerator_eq_conj`: equivalence of Eqs. `(Gxy)` and `(G)` ($G = D M D^{-1}$).
- `fixedNodeGenerator_diag_neg`: strict positivity of exit rates $|G_{xx}| = -G_{xx} > 0$.
- `lemma_generator_matrix`: Lemma 3 (`lemma:gen`).
- `ctmc_detailed_balance`: detailed balance Eq. `(db)`.
- `theorem_rapid_mixing_fixedNode`, `theorem_rapid_mixing`: Theorem 1 (`thm:main1`,
  Eq. `(eq:dist_t)`).
-/

public section

namespace Papers.arxiv_2207_07044

open scoped Matrix.Norms.L2Operator BigOperators Matrix Cslib.Probability.PMF

section FixedNode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry of the fixed-node Hamiltonian $F$ (`F.IsHermitian`). -/
theorem fixedNodeHamiltonian_isHermitian {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (ψ : ι → ℝ) :
    (fixedNodeHamiltonian H ψ).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, star_trivial]
  have hxy : H y x = H x y := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq x) y
  by_cases h : x = y
  · subst h; rfl
  · have h' : y ≠ x := Ne.symm h
    have hprod : ψ y * H y x * ψ x = ψ x * H x y * ψ y := by rw [hxy]; ring
    by_cases hpos : 0 < ψ x * H x y * ψ y
    · rw [fixedNodeHamiltonian_apply_of_signPos h' (by linarith),
        fixedNodeHamiltonian_apply_of_signPos h hpos]
    · have hnp : ψ x * H x y * ψ y ≤ 0 := not_lt.mp hpos
      rw [fixedNodeHamiltonian_apply_of_signNonpos h' (by linarith),
        fixedNodeHamiltonian_apply_of_signNonpos h hnp, hxy]

/-- After the diagonal basis change $|x\rangle \mapsto \mathrm{sign}(\psi(x))|x\rangle$, every
off-diagonal entry of $F$ is nonpositive (`main.tex` L365–366). -/
theorem fixedNodeHamiltonian_sign_change_stoquastic {H : Matrix ι ι ℝ} {ψ : ι → ℝ}
    (hpos : HasPositiveSupport ψ) {x y : ι} (hne : x ≠ y) :
    (if 0 < ψ x then (1 : ℝ) else -1) * fixedNodeHamiltonian H ψ x y *
      (if 0 < ψ y then 1 else -1) ≤ 0 := by
  by_cases hp : 0 < ψ x * H x y * ψ y
  · rw [fixedNodeHamiltonian_apply_of_signPos hne hp]
    simp
  · have hnp : ψ x * H x y * ψ y ≤ 0 := not_lt.mp hp
    rw [fixedNodeHamiltonian_apply_of_signNonpos hne hnp]
    have hx_ne : ψ x ≠ 0 := hpos.apply x
    have hy_ne : ψ y ≠ 0 := hpos.apply y
    have hsx : (if 0 < ψ x then (1 : ℝ) else -1) = ψ x / |ψ x| := by
      by_cases h : 0 < ψ x
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, abs_of_pos h, div_self hx_ne]
      · have hneg : ψ x < 0 := lt_of_le_of_ne (not_lt.mp h) hx_ne
        rw [ite_eq_right_iff.mpr fun hp' ↦ (h hp').elim, abs_of_neg hneg, div_neg, div_self hx_ne]
    have hsy : (if 0 < ψ y then (1 : ℝ) else -1) = ψ y / |ψ y| := by
      by_cases h : 0 < ψ y
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim, abs_of_pos h, div_self hy_ne]
      · have hneg : ψ y < 0 := lt_of_le_of_ne (not_lt.mp h) hy_ne
        rw [ite_eq_right_iff.mpr fun hp' ↦ (h hp').elim, abs_of_neg hneg, div_neg, div_self hy_ne]
    rw [hsx, hsy]
    have heq : (ψ x / |ψ x|) * H x y * (ψ y / |ψ y|) = (ψ x * H x y * ψ y) / (|ψ x| * |ψ y|) := by
      ring
    rw [heq]
    exact div_nonpos_of_nonpos_of_nonneg hnp (mul_nonneg (abs_nonneg _) (abs_nonneg _))

/-- Eq. `(eq1)` (`main.tex` L378): $F|\psi\rangle = H|\psi\rangle$. -/
theorem fixedNodeHamiltonian_mulVec_groundState {H : Matrix ι ι ℝ} {ψ : ι → ℝ}
    (hpos : HasPositiveSupport ψ) :
    fixedNodeHamiltonian H ψ *ᵥ ψ = H *ᵥ ψ := by
  ext x
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.add_sum_erase Finset.univ (fun y ↦ fixedNodeHamiltonian H ψ x y * ψ y)
      (Finset.mem_univ x),
    ← Finset.add_sum_erase Finset.univ (fun y ↦ H x y * ψ y) (Finset.mem_univ x)]
  rw [fixedNodeHamiltonian_apply_eq, add_mul, Finset.sum_mul, add_assoc]
  congr 1
  have hmul : ∑ z ∈ Finset.univ.filter (fun z ↦ z ≠ x ∧ 0 < ψ x * H x z * ψ z),
      H x z * (ψ z / ψ x) * ψ x =
      ∑ z ∈ (Finset.univ.erase x).filter (fun z ↦ 0 < ψ x * H x z * ψ z), H x z * ψ z := by
    have hfilt : Finset.univ.filter (fun z ↦ z ≠ x ∧ 0 < ψ x * H x z * ψ z) =
        (Finset.univ.erase x).filter (fun z ↦ 0 < ψ x * H x z * ψ z) := by
      ext z; simp [and_comm]
    rw [hfilt]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hx : ψ x ≠ 0 := hpos.apply x
    field_simp [hx]
  rw [hmul]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase x)
    (fun z ↦ 0 < ψ x * H x z * ψ z) (fun z ↦ H x z * ψ z)).symm
  rw [hsplit]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase x)
    (fun z ↦ 0 < ψ x * H x z * ψ z) (fun z ↦ fixedNodeHamiltonian H ψ x z * ψ z)]
  have hzero : ∑ z ∈ (Finset.univ.erase x).filter (fun z ↦ 0 < ψ x * H x z * ψ z),
      fixedNodeHamiltonian H ψ x z * ψ z = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_erase] at hz
    rw [fixedNodeHamiltonian_apply_of_signPos (Ne.symm hz.1.1) hz.2, zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_erase, not_lt] at hz
  rw [fixedNodeHamiltonian_apply_of_signNonpos (Ne.symm hz.1.1) hz.2]

omit [DecidableEq ι] in
/-- Local energy identity (`main.tex` L477): for any eigenvector $H\psi = E\psi$ with
$\psi(x) \ne 0$, $E = \sum_y H_{xy} \frac{\psi(y)}{\psi(x)}$. -/
theorem local_energy_eq {H : Matrix ι ι ℝ} {ψ : ι → ℝ} {E : ℝ}
    (heig : H *ᵥ ψ = E • ψ) (hpos : HasPositiveSupport ψ) (x : ι) :
    E = ∑ y : ι, H x y * (ψ y / ψ x) := by
  have hx : ψ x ≠ 0 := hpos.apply x
  have hrow : ∑ y : ι, H x y * ψ y = E * ψ x := by
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congr_fun heig x
  have hsum : (∑ y : ι, H x y * (ψ y / ψ x)) * ψ x = E * ψ x := by
    rw [Finset.sum_mul, ← hrow]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    field_simp [hx]
  exact mul_right_cancel₀ hx hsum.symm

/-- Exact sum-of-squares identity Eq. `(eq2)` (`main.tex` L407–408):
$$\langle \phi, (F - H) \phi \rangle = \frac{1}{2} \sum_{(x,y) \in S^+} |H_{xy}|
  \left(\sqrt{\frac{|\psi_y|}{|\psi_x|}} \phi_x -
    \mathrm{sign}(H_{xy}) \sqrt{\frac{|\psi_x|}{|\psi_y|}} \phi_y\right)^2.$$ -/
theorem fixedNodeHamiltonian_sub_quadForm_eq {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {ψ : ι → ℝ} (hpos : HasPositiveSupport ψ) (φ : ι → ℝ) :
    dotProduct φ ((fixedNodeHamiltonian H ψ - H) *ᵥ φ) =
      (1 / 2 : ℝ) *
        ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2 ∧ 0 < ψ p.1 * H p.1 p.2 * ψ p.2),
          |H p.1 p.2| *
            (Real.sqrt (|ψ p.2| / |ψ p.1|) * φ p.1 -
              (if 0 < H p.1 p.2 then 1 else -1) *
                Real.sqrt (|ψ p.1| / |ψ p.2|) * φ p.2) ^ 2 := by
  let S : Finset (ι × ι) :=
    Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2 ∧ 0 < ψ p.1 * H p.1 p.2 * ψ p.2)
  have hsym_H : ∀ x y : ι, H y x = H x y := fun x y ↦ by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq x) y
  have hlhs : dotProduct φ ((fixedNodeHamiltonian H ψ - H) *ᵥ φ) =
      ∑ p ∈ S, H p.1 p.2 * ((ψ p.2 / ψ p.1) * (φ p.1) ^ 2 - φ p.1 * φ p.2) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
    calc ∑ x : ι, φ x * ∑ y : ι, (fixedNodeHamiltonian H ψ x y - H x y) * φ y
        = ∑ x : ι, (φ x * ((fixedNodeHamiltonian H ψ x x - H x x) * φ x) +
            ∑ y ∈ Finset.univ.erase x,
              φ x * ((fixedNodeHamiltonian H ψ x y - H x y) * φ y)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), mul_add, Finset.mul_sum]
      _ = ∑ x : ι, ∑ y ∈ Finset.univ.filter (fun y ↦ y ≠ x ∧ 0 < ψ x * H x y * ψ y),
            H x y * ((ψ y / ψ x) * (φ x) ^ 2 - φ x * φ y) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hdiag : φ x * ((fixedNodeHamiltonian H ψ x x - H x x) * φ x) =
              ∑ y ∈ Finset.univ.filter (fun y ↦ y ≠ x ∧ 0 < ψ x * H x y * ψ y),
                H x y * ((ψ y / ψ x) * (φ x) ^ 2) := by
            rw [fixedNodeHamiltonian_apply_eq, add_sub_cancel_left, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ by ring
          have hoff : ∑ y ∈ Finset.univ.erase x,
              φ x * ((fixedNodeHamiltonian H ψ x y - H x y) * φ y) =
              ∑ y ∈ Finset.univ.filter (fun y ↦ y ≠ x ∧ 0 < ψ x * H x y * ψ y),
                -(H x y * (φ x * φ y)) := by
            rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase x)
              (fun y ↦ 0 < ψ x * H x y * ψ y)]
            have hnp_zero : ∑ y ∈ (Finset.univ.erase x).filter
                (fun y ↦ ¬ 0 < ψ x * H x y * ψ y),
                φ x * ((fixedNodeHamiltonian H ψ x y - H x y) * φ y) = 0 := by
              refine Finset.sum_eq_zero fun y hy ↦ ?_
              simp only [Finset.mem_filter, Finset.mem_erase, not_lt] at hy
              rw [fixedNodeHamiltonian_apply_of_signNonpos (Ne.symm hy.1.1) hy.2, sub_self,
                zero_mul, mul_zero]
            rw [hnp_zero, add_zero]
            have hfilt : (Finset.univ.erase x).filter (fun y ↦ 0 < ψ x * H x y * ψ y) =
                Finset.univ.filter (fun y ↦ y ≠ x ∧ 0 < ψ x * H x y * ψ y) := by
              ext y; simp [and_comm]
            rw [hfilt]
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            rw [fixedNodeHamiltonian_apply_of_signPos (Ne.symm hy.1) hy.2]
            ring
          rw [hdiag, hoff, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ by ring
      _ = ∑ p ∈ S, H p.1 p.2 * ((ψ p.2 / ψ p.1) * (φ p.1) ^ 2 - φ p.1 * φ p.2) := by
          trans (∑ p : ι × ι, if p ∈ S then
              H p.1 p.2 * ((ψ p.2 / ψ p.1) * (φ p.1) ^ 2 - φ p.1 * φ p.2) else 0)
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            have hiff : (y ≠ x ∧ 0 < ψ x * H x y * ψ y) ↔ (x, y) ∈ S := by
              simp [S, ne_comm]
            by_cases h : (x, y) ∈ S
            · simp [h, hiff.mpr h]
            · simp [h, mt hiff.mp h]
          · rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  have hterm : ∀ p ∈ S,
      |H p.1 p.2| *
        (Real.sqrt (|ψ p.2| / |ψ p.1|) * φ p.1 -
          (if 0 < H p.1 p.2 then 1 else -1) * Real.sqrt (|ψ p.1| / |ψ p.2|) * φ p.2) ^ 2 =
      H p.1 p.2 * (ψ p.2 / ψ p.1) * (φ p.1) ^ 2 +
        H p.2 p.1 * (ψ p.1 / ψ p.2) * (φ p.2) ^ 2 - 2 * (H p.1 p.2 * φ p.1 * φ p.2) := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hx_ne : ψ p.1 ≠ 0 := hpos.apply p.1
    have hy_ne : ψ p.2 ≠ 0 := hpos.apply p.2
    have hratio_pos : 0 < H p.1 p.2 * (ψ p.2 / ψ p.1) := by
      have h1 : H p.1 p.2 * (ψ p.2 / ψ p.1) = (ψ p.1 * H p.1 p.2 * ψ p.2) / (ψ p.1) ^ 2 := by
        field_simp [hx_ne]
      rw [h1]
      exact div_pos hp.2 (sq_pos_of_ne_zero hx_ne)
    have hratio_pos' : 0 < H p.2 p.1 * (ψ p.1 / ψ p.2) := by
      have h1 : H p.2 p.1 * (ψ p.1 / ψ p.2) = (ψ p.1 * H p.1 p.2 * ψ p.2) / (ψ p.2) ^ 2 := by
        rw [hsym_H]
        field_simp [hy_ne]
      rw [h1]
      exact div_pos hp.2 (sq_pos_of_ne_zero hy_ne)
    have h1 : |H p.1 p.2| * (|ψ p.2| / |ψ p.1|) = H p.1 p.2 * (ψ p.2 / ψ p.1) := by
      rw [← abs_div, ← abs_mul, abs_of_pos hratio_pos]
    have h2 : |H p.1 p.2| * (|ψ p.1| / |ψ p.2|) = H p.2 p.1 * (ψ p.1 / ψ p.2) := by
      rw [← hsym_H p.1 p.2, ← abs_div, ← abs_mul, abs_of_pos hratio_pos']
    have hH_ne : H p.1 p.2 ≠ 0 := by
      intro h0
      rw [h0, mul_zero, zero_mul] at hp
      exact lt_irrefl 0 hp.2
    have hsgn_mul : |H p.1 p.2| * (if 0 < H p.1 p.2 then (1 : ℝ) else -1) = H p.1 p.2 := by
      by_cases hHpos : 0 < H p.1 p.2
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hHpos).elim, abs_of_pos hHpos, mul_one]
      · have hHneg : H p.1 p.2 < 0 := lt_of_le_of_ne (not_lt.mp hHpos) hH_ne
        rw [ite_eq_right_iff.mpr fun hp' ↦ (hHpos hp').elim, abs_of_neg hHneg]
        ring
    have hsgn_sq : (if 0 < H p.1 p.2 then (1 : ℝ) else -1) ^ 2 = 1 := by
      split_ifs <;> norm_num
    have hsqrt1 : Real.sqrt (|ψ p.2| / |ψ p.1|) ^ 2 = |ψ p.2| / |ψ p.1| :=
      Real.sq_sqrt (div_nonneg (abs_nonneg _) (abs_nonneg _))
    have hsqrt2 : Real.sqrt (|ψ p.1| / |ψ p.2|) ^ 2 = |ψ p.1| / |ψ p.2| :=
      Real.sq_sqrt (div_nonneg (abs_nonneg _) (abs_nonneg _))
    have hsqrt_prod : Real.sqrt (|ψ p.2| / |ψ p.1|) * Real.sqrt (|ψ p.1| / |ψ p.2|) = 1 := by
      rw [← Real.sqrt_mul (div_nonneg (abs_nonneg _) (abs_nonneg _))]
      have hdiv : (|ψ p.2| / |ψ p.1|) * (|ψ p.1| / |ψ p.2|) = 1 := by
        have h1' : |ψ p.1| ≠ 0 := abs_ne_zero.mpr hx_ne
        have h2' : |ψ p.2| ≠ 0 := abs_ne_zero.mpr hy_ne
        field_simp [h1', h2']
      rw [hdiv, Real.sqrt_one]
    have hexpand :
        |H p.1 p.2| *
          (Real.sqrt (|ψ p.2| / |ψ p.1|) * φ p.1 -
            (if 0 < H p.1 p.2 then 1 else -1) * Real.sqrt (|ψ p.1| / |ψ p.2|) * φ p.2) ^ 2 =
        (|H p.1 p.2| * Real.sqrt (|ψ p.2| / |ψ p.1|) ^ 2) * (φ p.1) ^ 2 +
          (|H p.1 p.2| * Real.sqrt (|ψ p.1| / |ψ p.2|) ^ 2) *
            ((if 0 < H p.1 p.2 then 1 else -1) ^ 2) * (φ p.2) ^ 2 -
          2 * ((|H p.1 p.2| * (if 0 < H p.1 p.2 then 1 else -1)) *
            (Real.sqrt (|ψ p.2| / |ψ p.1|) * Real.sqrt (|ψ p.1| / |ψ p.2|)) *
            φ p.1 * φ p.2) := by ring
    rw [hexpand, hsqrt1, hsqrt2, hsgn_sq, hsqrt_prod, h1, h2, hsgn_mul]
    ring
  have hswap : ∑ p ∈ S, H p.2 p.1 * (ψ p.1 / ψ p.2) * (φ p.2) ^ 2 =
      ∑ p ∈ S, H p.1 p.2 * (ψ p.2 / ψ p.1) * (φ p.1) ^ 2 := by
    refine Finset.sum_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
        at hp ⊢
      refine ⟨hp.1.symm, ?_⟩
      rw [hsym_H]
      linarith
    · intro p₁ _ p₂ _ hEq
      exact Prod.swap_injective hEq
    · intro p hp
      refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap]
        at hp ⊢
      refine ⟨hp.1.symm, ?_⟩
      rw [hsym_H]
      linarith
    · intro p _
      rfl
  rw [hlhs, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Eq. `(eq2)` (`main.tex` L390): $\langle \phi, F \phi \rangle \ge \langle \phi, H \phi \rangle$
for every real vector $\phi$. -/
theorem fixedNodeHamiltonian_quadForm_ge {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {ψ : ι → ℝ} (hpos : HasPositiveSupport ψ) (φ : EuclideanSpace ℝ ι) :
    inner ℝ φ (H.toEuclideanLin φ) ≤ inner ℝ φ ((fixedNodeHamiltonian H ψ).toEuclideanLin φ) := by
  have hdiff : inner ℝ φ ((fixedNodeHamiltonian H ψ).toEuclideanLin φ) -
      inner ℝ φ (H.toEuclideanLin φ) =
      dotProduct φ.ofLp ((fixedNodeHamiltonian H ψ - H) *ᵥ φ.ofLp) := by
    rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct_comm]
    rfl
  have hnonneg : 0 ≤ dotProduct φ.ofLp ((fixedNodeHamiltonian H ψ - H) *ᵥ φ.ofLp) := by
    rw [fixedNodeHamiltonian_sub_quadForm_eq hH hpos φ.ofLp]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ ?_)
    exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  linarith

/-- Loewner order $F \ge H$: `(fixedNodeHamiltonian H ψ - H).PosSemidef`. -/
theorem fixedNodeHamiltonian_sub_posSemidef {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {ψ : ι → ℝ} (hpos : HasPositiveSupport ψ) :
    (fixedNodeHamiltonian H ψ - H).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(fixedNodeHamiltonian_isHermitian hH ψ).sub hH, fun x ↦ ?_⟩
  simp only [star_trivial]
  rw [fixedNodeHamiltonian_sub_quadForm_eq hH hpos x]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun p _ ↦ ?_)
  exact mul_nonneg (abs_nonneg _) (sq_nonneg _)

/-- **Lemma 2 (Fixed-node Hamiltonian, `lemma:fixed_node`, `main.tex` L368–425)**:
If $H$ is a real symmetric Hamiltonian with unique ground state $\psi$ satisfying Eq. `(eq:pos)`,
then the fixed-node Hamiltonian $F = \mathrm{fixedNodeHamiltonian}\ H\ \psi$ has the same unique
ground state $\psi$, the same ground energy $\lambda_1(F) = \lambda_1(H)$, and spectral gap
$\gamma_F \ge \gamma_H$ (with $\lambda_2(F) \ge \lambda_2(H)$). -/
theorem lemma_fixed_node [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι}
    (hgs : IsUniqueGroundState H ψ) (hpos : HasPositiveSupport ψ.ofLp) :
    let F := fixedNodeHamiltonian H ψ.ofLp
    ∃ hF : F.IsHermitian,
      IsUniqueGroundState F ψ ∧
      groundEnergy hF = groundEnergy hgs.isHermitian ∧
      secondEigenvalue hgs.isHermitian hgs.card_ge_two ≤ secondEigenvalue hF hgs.card_ge_two ∧
      spectralGap hgs.isHermitian hgs.card_ge_two ≤ spectralGap hF hgs.card_ge_two := by
  have hF : (fixedNodeHamiltonian H ψ.ofLp).IsHermitian :=
    fixedNodeHamiltonian_isHermitian hgs.isHermitian ψ.ofLp
  have hFeig : (fixedNodeHamiltonian H ψ.ofLp).toEuclideanLin ψ =
      groundEnergy hgs.isHermitian • ψ := by
    have heq : (fixedNodeHamiltonian H ψ.ofLp).toEuclideanLin ψ = H.toEuclideanLin ψ := by
      ext x
      exact congr_fun (fixedNodeHamiltonian_mulVec_groundState hpos) x
    rw [heq, hgs.isEigenvector]
    simp
  have hray : ∀ w : EuclideanSpace ℝ ι, inner ℝ ψ w = 0 →
      (groundEnergy hgs.isHermitian + spectralGap hgs.isHermitian hgs.card_ge_two) * ‖w‖ ^ 2 ≤
        inner ℝ w ((fixedNodeHamiltonian H ψ.ofLp).toEuclideanLin w) := by
    intro w horth
    have hHray := hgs.secondEigenvalue_mul_norm_sq_le_re_inner horth
    rw [RCLike.re_to_real] at hHray
    have hge := fixedNodeHamiltonian_quadForm_ge hgs.isHermitian hpos w
    rw [spectralGap_eq]
    linarith
  have hres := isUniqueGroundState_of_rayleigh_orth hF hgs.card_ge_two hgs.norm_eq_one
    hgs.spectralGap_pos hFeig hray
  refine ⟨hF, hres.2.2.1, hres.1, ?_, hres.2.2.2⟩
  have h2 := hres.2.1
  rw [spectralGap_eq] at h2
  linarith

end FixedNode

/-! ### 2. Generator Matrix $G$ and Lemma 3 (`lemma:gen`) -/

section Generator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Diagonal amplitude matrix $D$ with $D_{xx} = \psi(x)$ (`main.tex` L494, L529). -/
def ampDiag (ψ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal ψ

/-- Inverse diagonal amplitude matrix $D^{-1}$ with $(D^{-1})_{xx} = \psi(x)^{-1}$. -/
noncomputable def ampDiagInv (ψ : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun x ↦ (ψ x)⁻¹

/-- Symmetric negative-semidefinite matrix $M = \lambda_1(F) I - F$ (`main.tex` L533). -/
noncomputable def shiftedNegFixedNode [Nonempty ι] (H : Matrix ι ι ℝ) (ψ : ι → ℝ)
    (hF : (fixedNodeHamiltonian H ψ).IsHermitian) : Matrix ι ι ℝ :=
  groundEnergy hF • (1 : Matrix ι ι ℝ) - fixedNodeHamiltonian H ψ

theorem ampDiag_mul_ampDiagInv {ψ : ι → ℝ} (hpos : HasPositiveSupport ψ) :
    ampDiag ψ * ampDiagInv ψ = 1 := by
  ext x y
  unfold ampDiag ampDiagInv
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : x = y
  · subst h; simp [mul_inv_cancel₀ (hpos.apply x)]
  · simp [h]

theorem ampDiagInv_mul_ampDiag {ψ : ι → ℝ} (hpos : HasPositiveSupport ψ) :
    ampDiagInv ψ * ampDiag ψ = 1 := by
  ext x y
  unfold ampDiag ampDiagInv
  rw [Matrix.diagonal_mul_diagonal]
  by_cases h : x = y
  · subst h; simp [inv_mul_cancel₀ (hpos.apply x)]
  · simp [h]

theorem isUnit_ampDiag {ψ : ι → ℝ} (hpos : HasPositiveSupport ψ) :
    IsUnit (ampDiag ψ) :=
  ⟨⟨ampDiag ψ, ampDiagInv ψ, ampDiag_mul_ampDiagInv hpos, ampDiagInv_mul_ampDiag hpos⟩, rfl⟩

theorem ampDiag_nonsing_inv {ψ : ι → ℝ} (hpos : HasPositiveSupport ψ) :
    (ampDiag ψ)⁻¹ = ampDiagInv ψ :=
  Matrix.inv_eq_right_inv (ampDiag_mul_ampDiagInv hpos)

theorem shiftedNegFixedNode_isHermitian [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : ι → ℝ}
    (hF : (fixedNodeHamiltonian H ψ).IsHermitian) :
    (shiftedNegFixedNode H ψ hF).IsHermitian := by
  unfold shiftedNegFixedNode
  have h1 : (groundEnergy hF • (1 : Matrix ι ι ℝ)).IsHermitian := by
    ext x y
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  exact h1.sub hF

/-- Equivalence of Eq. `(Gxy)` and Eq. `(G)` (`main.tex` L470, L495):
$G = D(\lambda_1(F) I - F) D^{-1}$. -/
theorem fixedNodeGenerator_eq_conj [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι}
    (hgs : IsUniqueGroundState H ψ) (hpos : HasPositiveSupport ψ.ofLp)
    (hF : (fixedNodeHamiltonian H ψ.ofLp).IsHermitian) :
    fixedNodeGenerator H ψ.ofLp =
      ampDiag ψ.ofLp * shiftedNegFixedNode H ψ.ofLp hF * ampDiagInv ψ.ofLp := by
  obtain ⟨hF', _, hE_eq, _, _⟩ := lemma_fixed_node hgs hpos
  have hE : groundEnergy hF = groundEnergy hgs.isHermitian := by simpa using hE_eq
  have hFeig : fixedNodeHamiltonian H ψ.ofLp *ᵥ ψ.ofLp = groundEnergy hF • ψ.ofLp := by
    rw [fixedNodeHamiltonian_mulVec_groundState hpos, hE]
    ext x
    have h := congr_fun (congr_arg WithLp.ofLp hgs.isEigenvector) x
    simpa [Matrix.toEuclideanLin] using h
  have hoff : ∀ x y : ι, x ≠ y →
      fixedNodeGenerator H ψ.ofLp x y =
        (ampDiag ψ.ofLp * shiftedNegFixedNode H ψ.ofLp hF * ampDiagInv ψ.ofLp) x y := by
    intro x y hne
    have hrhs : (ampDiag ψ.ofLp * shiftedNegFixedNode H ψ.ofLp hF * ampDiagInv ψ.ofLp) x y =
        -(fixedNodeHamiltonian H ψ.ofLp x y) * (ψ.ofLp x / ψ.ofLp y) := by
      simp only [ampDiag, ampDiagInv, shiftedNegFixedNode, Matrix.mul_diagonal,
        Matrix.diagonal_mul, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
        smul_zero, zero_sub]
      ring
    rw [hrhs, fixedNodeGenerator_apply_ne H ψ.ofLp hne]
    have hy_ne : ψ.ofLp y ≠ 0 := hpos.apply y
    by_cases hp : 0 < ψ.ofLp x * H x y * ψ.ofLp y
    · rw [fixedNodeHamiltonian_apply_of_signPos hne hp]
      have hneg : -(H x y * (ψ.ofLp x / ψ.ofLp y)) < 0 := by
        have h1 : H x y * (ψ.ofLp x / ψ.ofLp y) =
            (ψ.ofLp x * H x y * ψ.ofLp y) / (ψ.ofLp y) ^ 2 := by
          field_simp [hy_ne]
        rw [h1]
        linarith [div_pos hp (sq_pos_of_ne_zero hy_ne)]
      simp [max_eq_left hneg.le]
    · have hnp : ψ.ofLp x * H x y * ψ.ofLp y ≤ 0 := not_lt.mp hp
      rw [fixedNodeHamiltonian_apply_of_signNonpos hne hnp]
      have hnn : 0 ≤ -(H x y * (ψ.ofLp x / ψ.ofLp y)) := by
        have h1 : H x y * (ψ.ofLp x / ψ.ofLp y) =
            (ψ.ofLp x * H x y * ψ.ofLp y) / (ψ.ofLp y) ^ 2 := by
          field_simp [hy_ne]
        rw [h1]
        linarith [div_nonpos_of_nonpos_of_nonneg hnp (sq_nonneg (ψ.ofLp y))]
      rw [max_eq_right hnn]
      ring
  have hcol_rhs : ∀ y : ι,
      ∑ x : ι, (ampDiag ψ.ofLp * shiftedNegFixedNode H ψ.ofLp hF * ampDiagInv ψ.ofLp) x y = 0 := by
    intro y
    have hFrow : ∑ x : ι, ψ.ofLp x * fixedNodeHamiltonian H ψ.ofLp x y =
        groundEnergy hF * ψ.ofLp y := by
      have h := congr_fun hFeig y
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsym : fixedNodeHamiltonian H ψ.ofLp x y = fixedNodeHamiltonian H ψ.ofLp y x := by
        simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hF.eq y) x
      rw [hsym, mul_comm]
    calc ∑ x : ι, (ampDiag ψ.ofLp * shiftedNegFixedNode H ψ.ofLp hF * ampDiagInv ψ.ofLp) x y
        = ∑ x : ι, (ψ.ofLp x * (groundEnergy hF * (1 : Matrix ι ι ℝ) x y -
            fixedNodeHamiltonian H ψ.ofLp x y) * (ψ.ofLp y)⁻¹) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp [ampDiag, ampDiagInv, shiftedNegFixedNode, Matrix.mul_diagonal, Matrix.diagonal_mul]
      _ = (∑ x : ι, ψ.ofLp x * (groundEnergy hF * (1 : Matrix ι ι ℝ) x y) -
            ∑ x : ι, ψ.ofLp x * fixedNodeHamiltonian H ψ.ofLp x y) * (ψ.ofLp y)⁻¹ := by
          rw [← Finset.sum_mul, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (ψ.ofLp y * groundEnergy hF - groundEnergy hF * ψ.ofLp y) * (ψ.ofLp y)⁻¹ := by
          rw [hFrow]
          congr 2
          rw [Finset.sum_eq_single y]
          · simp
          · intro x _ hxy
            simp [Matrix.one_apply_ne hxy]
          · intro hy; exact (hy (Finset.mem_univ y)).elim
      _ = 0 := by ring
  ext x y
  by_cases h : x = y
  · subst h
    have h1 := sum_col_fixedNodeGenerator H ψ.ofLp x
    have h2 := hcol_rhs x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h1 h2
    have hrest : ∑ z ∈ Finset.univ.erase x, fixedNodeGenerator H ψ.ofLp z x =
        ∑ z ∈ Finset.univ.erase x,
          (ampDiag ψ.ofLp * shiftedNegFixedNode H ψ.ofLp hF * ampDiagInv ψ.ofLp) z x := by
      refine Finset.sum_congr rfl fun z hz ↦ hoff z x (Finset.mem_erase.mp hz).1
    linarith
  · exact hoff x y h

/-- Entrywise Eq. `(G)` (`main.tex` L470):
$G_{xy} = \lambda_1(F) \delta_{x,y} - F_{xy} \frac{\psi(x)}{\psi(y)}$. -/
theorem fixedNodeGenerator_apply_eq_formula [Nonempty ι] {H : Matrix ι ι ℝ}
    {ψ : EuclideanSpace ℝ ι} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp)
    (hF : (fixedNodeHamiltonian H ψ.ofLp).IsHermitian) (x y : ι) :
    fixedNodeGenerator H ψ.ofLp x y =
      (if x = y then groundEnergy hF else 0) -
        fixedNodeHamiltonian H ψ.ofLp x y * (ψ.ofLp x / ψ.ofLp y) := by
  rw [fixedNodeGenerator_eq_conj hgs hpos hF]
  simp only [ampDiag, ampDiagInv, shiftedNegFixedNode, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : x = y
  · subst h
    have hx : ψ.ofLp x ≠ 0 := hpos.apply x
    simp only [↓reduceIte, mul_one]
    field_simp [hx]
  · simp only [h, ↓reduceIte, mul_zero, zero_sub]
    ring

/-- Conjugacy for the matrix exponential (`main.tex` L536):
$e^{t G} = D e^{t M} D^{-1}$ for every $t \in \mathbb{R}$. -/
theorem exp_fixedNodeGenerator_eq_conj [Nonempty ι] {H : Matrix ι ι ℝ}
    {ψ : EuclideanSpace ℝ ι} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp)
    (hF : (fixedNodeHamiltonian H ψ.ofLp).IsHermitian) (t : ℝ) :
    NormedSpace.exp (t • fixedNodeGenerator H ψ.ofLp) =
      ampDiag ψ.ofLp * NormedSpace.exp (t • shiftedNegFixedNode H ψ.ofLp hF) *
        ampDiagInv ψ.ofLp := by
  rw [fixedNodeGenerator_eq_conj hgs hpos hF]
  have hsmul : t • (ampDiag ψ.ofLp * shiftedNegFixedNode H ψ.ofLp hF * ampDiagInv ψ.ofLp) =
      ampDiag ψ.ofLp * (t • shiftedNegFixedNode H ψ.ofLp hF) * (ampDiag ψ.ofLp)⁻¹ := by
    rw [ampDiag_nonsing_inv hpos, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsmul, Matrix.exp_conj (ampDiag ψ.ofLp) _ (isUnit_ampDiag hpos), ampDiag_nonsing_inv hpos]

/-- Characteristic polynomial equality: $G$ and $M = \lambda_1(F) I - F$ have the same
characteristic polynomial (hence identical real non-positive eigenvalues). -/
theorem charpoly_fixedNodeGenerator [Nonempty ι] {H : Matrix ι ι ℝ}
    {ψ : EuclideanSpace ℝ ι} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp)
    (hF : (fixedNodeHamiltonian H ψ.ofLp).IsHermitian) :
    (fixedNodeGenerator H ψ.ofLp).charpoly = (shiftedNegFixedNode H ψ.ofLp hF).charpoly := by
  rw [fixedNodeGenerator_eq_conj hgs hpos hF, ← ampDiag_nonsing_inv hpos]
  have hdet : IsUnit (ampDiag ψ.ofLp).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_ampDiag hpos)
  exact Matrix.charpoly_mul_comm (ampDiag ψ.ofLp * shiftedNegFixedNode H ψ.ofLp hF)
    (ampDiag ψ.ofLp)⁻¹ |>.trans (by
      rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul])

/-- Spectral decomposition of `shiftedNegFixedNode`:
$M = U \, \mathrm{diag}(\lambda_1(F) - \lambda_j(F)) \, U^T$ for $U$ the eigenbasis unitary. -/
theorem shiftedNegFixedNode_spectral [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : ι → ℝ}
    (hF : (fixedNodeHamiltonian H ψ).IsHermitian) :
    shiftedNegFixedNode H ψ hF =
      (hF.eigenvectorUnitary : Matrix ι ι ℝ) *
        Matrix.diagonal (fun j ↦ groundEnergy hF - hF.eigenvalues j) *
        star (hF.eigenvectorUnitary : Matrix ι ι ℝ) := by
  have hFspec := hF.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hFspec
  have hUU : (hF.eigenvectorUnitary : Matrix ι ι ℝ) *
      star (hF.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
    Unitary.coe_mul_star_self hF.eigenvectorUnitary
  have hdiag : Matrix.diagonal (fun j ↦ groundEnergy hF - hF.eigenvalues j) =
      groundEnergy hF • (1 : Matrix ι ι ℝ) -
        Matrix.diagonal (RCLike.ofReal ∘ hF.eigenvalues) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]
  rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hUU, ← hFspec]
  rfl

/-- Exact spectral formula for the matrix exponential of $t M$:
$(e^{t M})_{x y} = \sum_j e^{t (\lambda_1(F) - \lambda_j(F))} U_{x j} U_{y j}$. -/
theorem exp_shiftedNegFixedNode_apply [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : ι → ℝ}
    (hF : (fixedNodeHamiltonian H ψ).IsHermitian) (t : ℝ) (x y : ι) :
    NormedSpace.exp (t • shiftedNegFixedNode H ψ hF) x y =
      ∑ j : ι, Real.exp (t * (groundEnergy hF - hF.eigenvalues j)) *
        (hF.eigenvectorUnitary : Matrix ι ι ℝ) x j *
        (hF.eigenvectorUnitary : Matrix ι ι ℝ) y j := by
  let U : Matrix ι ι ℝ := hF.eigenvectorUnitary
  have hU_mul : U * star U = 1 := Unitary.coe_mul_star_self hF.eigenvectorUnitary
  have hstar_mul : star U * U = 1 := Unitary.coe_star_mul_self hF.eigenvectorUnitary
  have hU_unit : IsUnit U := ⟨⟨U, star U, hU_mul, hstar_mul⟩, rfl⟩
  have hU_inv : U⁻¹ = star U := Matrix.inv_eq_right_inv hU_mul
  have htM : t • shiftedNegFixedNode H ψ hF =
      U * Matrix.diagonal (fun j ↦ t * (groundEnergy hF - hF.eigenvalues j)) * U⁻¹ := by
    rw [shiftedNegFixedNode_spectral hF, hU_inv]
    change t • (U * Matrix.diagonal (fun j ↦ groundEnergy hF - hF.eigenvalues j) * star U) = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [htM, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, hU_inv]
  have hexp_fn : NormedSpace.exp (fun j : ι ↦ t * (groundEnergy hF - hF.eigenvalues j)) =
      fun j ↦ Real.exp (t * (groundEnergy hF - hF.eigenvalues j)) := by
    ext j
    rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    have hsum : Summable fun k : ℕ ↦
        ((k.factorial : ℝ)⁻¹) • (fun j : ι ↦ t * (groundEnergy hF - hF.eigenvalues j)) ^ k := by
      refine Pi.summable.mpr fun j' ↦ ?_
      simpa [smul_eq_mul, div_eq_inv_mul] using
        Real.summable_pow_div_factorial (t * (groundEnergy hF - hF.eigenvalues j'))
    rw [Pi.tsum_apply hsum]
    simp
  rw [hexp_fn, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.mul_diagonal, Matrix.star_apply, star_trivial, U]
  ring

/-- Every eigenvalue of $M = \lambda_1(F) I - F$ is non-positive; its largest eigenvalue is $0$
and its second-largest eigenvalue is $-\gamma_F$. -/
theorem shiftedNegFixedNode_eigenvalues [Nonempty ι] {H : Matrix ι ι ℝ}
    {ψ : EuclideanSpace ℝ ι} (hgs : IsUniqueGroundState H ψ)
    (hF : (fixedNodeHamiltonian H ψ.ofLp).IsHermitian) :
    let hM := shiftedNegFixedNode_isHermitian hF
    (∀ j : ι, hM.eigenvalues j ≤ 0) ∧
    hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 ∧
    hM.eigenvalues₀ ⟨1, by have := hgs.card_ge_two; omega⟩ = -spectralGap hF hgs.card_ge_two := by
  let M := shiftedNegFixedNode H ψ.ofLp hF
  have hM : M.IsHermitian := shiftedNegFixedNode_isHermitian hF
  have hroots : ∀ i : Fin (Fintype.card ι),
      hM.eigenvalues₀ i = groundEnergy hF - sortedEigenvalue hF i := by
    have hchar : M.charpoly =
        (Matrix.diagonal fun j : ι ↦ groundEnergy hF - hF.eigenvalues j).charpoly := by
      rw [show M = _ from shiftedNegFixedNode_spectral hF]
      rw [Matrix.charpoly_mul_comm]
      have hmul : star (hF.eigenvectorUnitary : Matrix ι ι ℝ) *
          (hF.eigenvectorUnitary : Matrix ι ι ℝ) = 1 :=
        Unitary.coe_star_mul_self hF.eigenvectorUnitary
      rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
    have hlist_M : List.ofFn hM.eigenvalues₀ =
        (M.charpoly.roots.map RCLike.re).sort (· ≥ ·) :=
      hM.sort_roots_charpoly_eq_eigenvalues₀.symm
    have hroots_D : M.charpoly.roots =
        Multiset.map (fun j : ι ↦ groundEnergy hF - hF.eigenvalues j) Finset.univ.val := by
      rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
      · trans (Finset.univ.val.bind fun a : ι ↦ {groundEnergy hF - hF.eigenvalues a})
        · refine congr_arg Finset.univ.val.bind ?_
          funext a
          exact Polynomial.roots_X_sub_C (groundEnergy hF - hF.eigenvalues a)
        · simp
      · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.X_sub_C_ne_zero _
    have hmultiset_eq : M.charpoly.roots.map RCLike.re =
        ((List.ofFn fun k : Fin (Fintype.card ι) ↦
          groundEnergy hF - sortedEigenvalue hF k) : Multiset ℝ) := by
      rw [hroots_D, Multiset.map_map]
      have hcomp : (RCLike.re ∘ fun j : ι ↦ groundEnergy hF - hF.eigenvalues j) =
          fun j : ι ↦ groundEnergy hF - hF.eigenvalues j := rfl
      rw [hcomp]
      have hbij : Finset.univ.val.map (fun j : ι ↦ groundEnergy hF - hF.eigenvalues j) =
          (Finset.univ : Finset (Fin (Fintype.card ι))).val.map
            (fun k ↦ groundEnergy hF - sortedEigenvalue hF k) := by
        have hmap : Finset.univ.val =
            (Finset.univ : Finset (Fin (Fintype.card ι))).val.map (ascendingEigIndex ι) :=
          congr_arg Finset.val (Finset.map_univ_equiv (ascendingEigIndex ι)).symm
        rw [hmap, Multiset.map_map]
        refine Multiset.map_congr rfl fun k _ ↦ ?_
        simp only [Function.comp_apply, eigenvalues_ascendingEigIndex]
      rw [hbij]
      have hfin : (Finset.univ : Finset (Fin (Fintype.card ι))).val =
          (List.finRange (Fintype.card ι) : Multiset (Fin (Fintype.card ι))) := rfl
      rw [hfin, Multiset.map_coe, List.ofFn_eq_map]
    have hsorted : (List.ofFn fun k : Fin (Fintype.card ι) ↦
        groundEnergy hF - sortedEigenvalue hF k).Pairwise (· ≥ ·) := by
      rw [List.pairwise_ofFn]
      intro a b hab
      have hle := sortedEigenvalue_monotone hF (le_of_lt hab)
      linarith
    have hperm : ((M.charpoly.roots.map RCLike.re).sort (· ≥ ·)).Perm
        (List.ofFn fun k : Fin (Fintype.card ι) ↦ groundEnergy hF - sortedEigenvalue hF k) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hmultiset_eq]
    have hsort_eq : (M.charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn fun k : Fin (Fintype.card ι) ↦ groundEnergy hF - sortedEigenvalue hF k :=
      hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1)
        (Multiset.pairwise_sort _ _) hsorted
    have hofFn : List.ofFn hM.eigenvalues₀ =
        List.ofFn fun k : Fin (Fintype.card ι) ↦ groundEnergy hF - sortedEigenvalue hF k :=
      hlist_M.trans hsort_eq
    intro i
    have hget := congr_arg (fun l ↦ l[i.val]?) hofFn
    simpa using hget
  refine ⟨fun j ↦ ?_, ?_, ?_⟩
  · let i := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).symm j
    have hij : hM.eigenvalues j = hM.eigenvalues₀ i := by
      rw [← hM.eigenvalues_apply_equivOfCardEq i, Equiv.apply_symm_apply]
    rw [hij, hroots i]
    have hle : sortedEigenvalue hF ⟨0, Fintype.card_pos⟩ ≤ sortedEigenvalue hF i :=
      sortedEigenvalue_monotone hF (Fin.zero_le i)
    rw [← groundEnergy_eq_sortedEigenvalue hF] at hle
    linarith
  · rw [hroots ⟨0, Fintype.card_pos⟩, ← groundEnergy_eq_sortedEigenvalue hF, sub_self]
  · rw [hroots ⟨1, by have := hgs.card_ge_two; omega⟩,
      ← secondEigenvalue_eq_sortedEigenvalue hF hgs.card_ge_two, spectralGap_eq]
    ring

/-- Strictly negative diagonal of $G$ (strictly positive exit rate $|G_{xx}| = -G_{xx} > 0$)
for every state $x$: follows from $\gamma_F \ge \gamma > 0$, $|S| \ge 2$, and $\psi(x) \ne 0$. -/
theorem fixedNodeGenerator_diag_neg [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι}
    (hgs : IsUniqueGroundState H ψ) (hpos : HasPositiveSupport ψ.ofLp) (x : ι) :
    fixedNodeGenerator H ψ.ofLp x x < 0 := by
  have hle : fixedNodeGenerator H ψ.ofLp x x ≤ 0 := by
    rw [fixedNodeGenerator_apply_eq]
    exact neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _)
  refine lt_of_le_of_ne hle fun hzero ↦ ?_
  obtain ⟨hF, hFgs, _, _, _⟩ := lemma_fixed_node hgs hpos
  rw [fixedNodeGenerator_apply_eq, neg_eq_zero] at hzero
  have hoff_G : ∀ z : ι, z ≠ x → fixedNodeGenerator H ψ.ofLp z x = 0 := by
    intro z hzx
    rw [fixedNodeGenerator_apply_ne H ψ.ofLp hzx]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ le_max_left 0 _).mp hzero z
      (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hzx⟩)
  have hoff_F : ∀ z : ι, z ≠ x → fixedNodeHamiltonian H ψ.ofLp z x = 0 := by
    intro z hzx
    have hG := hoff_G z hzx
    rw [fixedNodeGenerator_apply_eq_formula hgs hpos hF z x,
      ite_eq_right_iff.mpr fun h ↦ (hzx h).elim, zero_sub, neg_eq_zero] at hG
    have hratio : ψ.ofLp z / ψ.ofLp x ≠ 0 := div_ne_zero (hpos.apply z) (hpos.apply x)
    exact (mul_eq_zero.mp hG).resolve_right hratio
  have hFxx : fixedNodeHamiltonian H ψ.ofLp x x = groundEnergy hF := by
    have hGxx := fixedNodeGenerator_apply_eq_formula hgs hpos hF x x
    rw [fixedNodeGenerator_apply_eq, neg_eq_zero.mpr hzero] at hGxx
    simp only [↓reduceIte, div_self (hpos.apply x), mul_one] at hGxx
    linarith
  let ex : EuclideanSpace ℝ ι := EuclideanSpace.single x 1
  have hex_eig : (fixedNodeHamiltonian H ψ.ofLp).toEuclideanLin ex = groundEnergy hF • ex := by
    ext z
    change (fixedNodeHamiltonian H ψ.ofLp *ᵥ ex.ofLp) z = groundEnergy hF * ex.ofLp z
    have hex_ofLp : ex.ofLp = Pi.single x 1 := by
      ext w
      simp [ex, PiLp.single_apply, Pi.single_apply]
    rw [hex_ofLp, Matrix.mulVec_single_one]
    by_cases hzx : z = x
    · subst hzx; simp [hFxx]
    · simp [hoff_F z hzx, Pi.single_eq_of_ne hzx]
  have hsmul := hFgs.eq_smul_of_isEigenvector hex_eig
  have hexists_ne : ∃ y : ι, y ≠ x := by
    by_contra hall
    push Not at hall
    have hcard1 : Fintype.card ι ≤ 1 := by
      have hsub : (Finset.univ : Finset ι) ⊆ {x} := fun y _ ↦ Finset.mem_singleton.mpr (hall y)
      simpa using Finset.card_le_card hsub
    have := hgs.card_ge_two
    omega
  obtain ⟨y, hyx⟩ := hexists_ne
  have hy_eq := congr_fun (congr_arg WithLp.ofLp hsmul) y
  have hey : ex.ofLp y = 0 := by simp [ex, hyx]
  rw [hey] at hy_eq
  simp only [PiLp.smul_apply, smul_eq_mul] at hy_eq
  have hcoeff0 : inner ℝ ψ ex = 0 := (mul_eq_zero.mp hy_eq.symm).resolve_right (hpos.apply y)
  have hx_eq := congr_fun (congr_arg WithLp.ofLp hsmul) x
  have hex1 : ex.ofLp x = 1 := by simp [ex]
  rw [hex1, hcoeff0] at hx_eq
  simp at hx_eq

/-- Column-sum preservation for `NormedSpace.exp (t • G)`: if every column of `G` sums to `0`,
then every column of `exp (t • G)` sums to `1`. -/
theorem sum_col_exp_eq_one {G : Matrix ι ι ℝ} (hcol : ∀ y : ι, ∑ x : ι, G x y = 0)
    (t : ℝ) (y : ι) :
    ∑ x : ι, NormedSpace.exp (t • G) x y = 1 := by
  let f : ℝ → ℝ := fun u ↦ ∑ x : ι, NormedSpace.exp (u • Gᵀ) y x
  have hderiv : ∀ u : ℝ, HasDerivAt f 0 u := by
    intro u
    have hsum : HasDerivAt f (∑ x : ι, (NormedSpace.exp (u • Gᵀ) * Gᵀ) y x) u :=
      HasDerivAt.fun_sum fun x _ ↦ Matrix.hasDerivAt_exp_smul_const_apply Gᵀ u y x
    have hzero : ∑ x : ι, (NormedSpace.exp (u • Gᵀ) * Gᵀ) y x = 0 := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [← Finset.mul_sum, hcol z, mul_zero]
    exact hzero ▸ hsum
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0
  have hf_eq : f t = ∑ x : ι, NormedSpace.exp (t • G) x y := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Matrix.transpose_smul, Matrix.exp_transpose, Matrix.transpose_apply]
  rw [← hf_eq, hconst]
  simp [f, Matrix.one_apply]

/-- A matrix `P : Matrix ι ι ℝ` is column-stochastic if all entries are nonnegative and every
column sums to `1` (`main.tex` L450–458). -/
def IsColumnStochastic (P : Matrix ι ι ℝ) : Prop :=
  (∀ x y : ι, 0 ≤ P x y) ∧ (∀ y : ι, ∑ x : ι, P x y = 1)

theorem exp_fixedNodeGenerator_isColumnStochastic (H : Matrix ι ι ℝ) (ψ : ι → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    IsColumnStochastic (NormedSpace.exp (t • fixedNodeGenerator H ψ)) := by
  refine ⟨?_, sum_col_exp_eq_one (sum_col_fixedNodeGenerator H ψ) t⟩
  exact (Matrix.isMetzler_iff_forall_exp_nonneg (fixedNodeGenerator H ψ)).mp
    (isMetzler_fixedNodeGenerator H ψ) t ht

/-- Steady-state equation Eq. `(steady_state)` (`main.tex` L462, L512–515):
$G \pi = 0$. -/
theorem fixedNodeGenerator_mulVec_pi [Nonempty ι] {H : Matrix ι ι ℝ}
    {ψ : EuclideanSpace ℝ ι} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp) :
    fixedNodeGenerator H ψ.ofLp *ᵥ realGroundStateDist ψ.ofLp = 0 := by
  obtain ⟨hF, hFgs, _, _, _⟩ := lemma_fixed_node hgs hpos
  rw [fixedNodeGenerator_eq_conj hgs hpos hF]
  have hDinv_pi : ampDiagInv ψ.ofLp *ᵥ realGroundStateDist ψ.ofLp = ψ.ofLp := by
    ext x
    simp only [ampDiagInv, Matrix.mulVec_diagonal, realGroundStateDist_apply, sq]
    field_simp [hpos.apply x]
  have hM_psi : shiftedNegFixedNode H ψ.ofLp hF *ᵥ ψ.ofLp = 0 := by
    unfold shiftedNegFixedNode
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hFeig : fixedNodeHamiltonian H ψ.ofLp *ᵥ ψ.ofLp = groundEnergy hF • ψ.ofLp := by
      ext x
      have h := congr_fun (congr_arg WithLp.ofLp hFgs.isEigenvector) x
      simpa [Matrix.toEuclideanLin] using h
    rw [hFeig, sub_self]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDinv_pi, hM_psi, Matrix.mulVec_zero]

/-- Invariance of $\pi$ under the CTMC semigroup: $e^{t G} \pi = \pi$ for all $t \in \mathbb{R}$. -/
theorem exp_fixedNodeGenerator_mulVec_pi [Nonempty ι] {H : Matrix ι ι ℝ}
    {ψ : EuclideanSpace ℝ ι} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp) (t : ℝ) :
    NormedSpace.exp (t • fixedNodeGenerator H ψ.ofLp) *ᵥ realGroundStateDist ψ.ofLp =
      realGroundStateDist ψ.ofLp := by
  let G := fixedNodeGenerator H ψ.ofLp
  let π := realGroundStateDist ψ.ofLp
  have hGpi : G *ᵥ π = 0 := fixedNodeGenerator_mulVec_pi hgs hpos
  ext x
  let f : ℝ → ℝ := fun u ↦ (NormedSpace.exp (u • G) *ᵥ π) x
  have hderiv : ∀ u : ℝ, HasDerivAt f 0 u := by
    intro u
    have hsum : HasDerivAt f (∑ y : ι, (NormedSpace.exp (u • G) * G) x y * π y) u := by
      change HasDerivAt (fun u ↦ ∑ y : ι, NormedSpace.exp (u • G) x y * π y) _ u
      exact HasDerivAt.fun_sum fun y _ ↦
        (Matrix.hasDerivAt_exp_smul_const_apply G u x y).mul_const (π y)
    have hzero : ∑ y : ι, (NormedSpace.exp (u • G) * G) x y * π y = 0 := by
      have hassoc : ∑ y : ι, (NormedSpace.exp (u • G) * G) x y * π y =
          (NormedSpace.exp (u • G) *ᵥ (G *ᵥ π)) x := by
        change ((NormedSpace.exp (u • G) * G) *ᵥ π) x = _
        rw [Matrix.mulVec_mulVec]
      rw [hassoc, hGpi, Matrix.mulVec_zero]
      rfl
    exact hzero ▸ hsum
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0
  simpa [f] using hconst

/-- Uniqueness of the steady state of $G$: any vector $\eta$ with $\sum_x \eta(x) = 1$ and
$G \eta = 0$ equals $\pi$. -/
theorem eq_pi_of_fixedNodeGenerator_mulVec_eq_zero [Nonempty ι] {H : Matrix ι ι ℝ}
    {ψ : EuclideanSpace ℝ ι} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp) {η : ι → ℝ}
    (hsum : ∑ x : ι, η x = 1) (hstat : fixedNodeGenerator H ψ.ofLp *ᵥ η = 0) :
    η = realGroundStateDist ψ.ofLp := by
  obtain ⟨hF, hFgs, _, _, _⟩ := lemma_fixed_node hgs hpos
  rw [fixedNodeGenerator_eq_conj hgs hpos hF] at hstat
  let φ : EuclideanSpace ℝ ι := WithLp.toLp 2 (ampDiagInv ψ.ofLp *ᵥ η)
  have hMφ : shiftedNegFixedNode H ψ.ofLp hF *ᵥ φ.ofLp = 0 := by
    have h1 := congr_arg (fun v ↦ ampDiagInv ψ.ofLp *ᵥ v) hstat
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ampDiagInv_mul_ampDiag hpos, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    exact h1
  have hFφ : (fixedNodeHamiltonian H ψ.ofLp).toEuclideanLin φ = groundEnergy hF • φ := by
    ext x
    have hx := congr_fun hMφ x
    unfold shiftedNegFixedNode at hx
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hx
    change (fixedNodeHamiltonian H ψ.ofLp *ᵥ φ.ofLp) x = groundEnergy hF * φ.ofLp x
    linarith
  have hsmul := hFgs.eq_smul_of_isEigenvector hFφ
  let c := inner ℝ ψ φ
  have hη_eq : ∀ x : ι, η x = c * realGroundStateDist ψ.ofLp x := by
    intro x
    have hx := congr_fun (congr_arg WithLp.ofLp hsmul) x
    change (ampDiagInv ψ.ofLp *ᵥ η) x = c * ψ.ofLp x at hx
    simp only [ampDiagInv, Matrix.mulVec_diagonal] at hx
    have hψ_ne : ψ.ofLp x ≠ 0 := hpos.apply x
    rw [realGroundStateDist_apply, sq]
    calc η x = ψ.ofLp x * ((ψ.ofLp x)⁻¹ * η x) := by field_simp [hψ_ne]
      _ = ψ.ofLp x * (c * ψ.ofLp x) := by rw [hx]
      _ = c * (ψ.ofLp x * ψ.ofLp x) := by ring
  have hsum_pi : ∑ x : ι, realGroundStateDist ψ.ofLp x = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq ψ
    rw [hgs.norm_eq_one, one_pow] at hsq
    simpa [realGroundStateDist_apply, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hc1 : c = 1 := by
    have h1 : (1 : ℝ) = ∑ x : ι, c * realGroundStateDist ψ.ofLp x := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun x _ ↦ hη_eq x
    rw [← Finset.mul_sum, hsum_pi, mul_one] at h1
    exact h1.symm
  ext x
  rw [hη_eq x, hc1, one_mul]

/-- Uniqueness of the steady state of $e^{t G}$ for any $t > 0$: any normalized vector $\eta$
satisfying $e^{t G} \eta = \eta$ equals $\pi$. -/
theorem eq_pi_of_exp_fixedNodeGenerator_mulVec_eq [Nonempty ι] {H : Matrix ι ι ℝ}
    {ψ : EuclideanSpace ℝ ι} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp) {t : ℝ} (ht : 0 < t) {η : ι → ℝ}
    (hsum : ∑ x : ι, η x = 1)
    (hstat : NormedSpace.exp (t • fixedNodeGenerator H ψ.ofLp) *ᵥ η = η) :
    η = realGroundStateDist ψ.ofLp := by
  obtain ⟨hF, hFgs, _, _, _⟩ := lemma_fixed_node hgs hpos
  let φ : EuclideanSpace ℝ ι := WithLp.toLp 2 (ampDiagInv ψ.ofLp *ᵥ η)
  have hexpφ : NormedSpace.exp (t • shiftedNegFixedNode H ψ.ofLp hF) *ᵥ φ.ofLp = φ.ofLp := by
    rw [exp_fixedNodeGenerator_eq_conj hgs hpos hF t] at hstat
    have h1 := congr_arg (fun v ↦ ampDiagInv ψ.ofLp *ᵥ v) hstat
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ampDiagInv_mul_ampDiag hpos, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h1
    exact h1
  -- Show `φ` is orthogonal to every excited eigenvector of `F`, hence is a multiple of `ψ`.
  let U : Matrix ι ι ℝ := hF.eigenvectorUnitary
  let j₀ := ascendingEigIndex ι ⟨0, Fintype.card_pos⟩
  have hFφ : (fixedNodeHamiltonian H ψ.ofLp).toEuclideanLin φ = groundEnergy hF • φ := by
    -- Express `exp(t M) φ = φ` in `hF.eigenvectorBasis`.
    have hcoord : ∀ j : ι, j ≠ j₀ → inner ℝ (hF.eigenvectorBasis j) φ = 0 := by
      intro j hj
      have hlam_neg : t * (groundEnergy hF - hF.eigenvalues j) < 0 := by
        have hge := secondEigenvalue_le_eigenvalues_of_ne_ground hF hgs.card_ge_two hj
        have hgap := hFgs.spectralGap_pos
        rw [spectralGap_eq] at hgap
        nlinarith
      have hexp_lt : Real.exp (t * (groundEnergy hF - hF.eigenvalues j)) < 1 :=
        Real.exp_lt_one_iff.mpr hlam_neg
      have hinner_eq :
          inner ℝ (hF.eigenvectorBasis j)
            (WithLp.toLp 2 (NormedSpace.exp (t • shiftedNegFixedNode H ψ.ofLp hF) *ᵥ φ.ofLp)) =
          Real.exp (t * (groundEnergy hF - hF.eigenvalues j)) *
            inner ℝ (hF.eigenvectorBasis j) φ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, Matrix.mulVec]
        -- Use `exp_shiftedNegFixedNode_apply` and orthonormality of columns of `U`.
        have hcol : ∀ k : ι,
            ∑ x : ι, U x k * (hF.eigenvectorBasis j).ofLp x = if k = j then 1 else 0 := by
          intro k
          have hUk : ∀ x : ι, U x k = (hF.eigenvectorBasis k).ofLp x := fun x ↦
            hF.eigenvectorUnitary_apply x k
          simp_rw [hUk]
          have horth : inner ℝ (hF.eigenvectorBasis j) (hF.eigenvectorBasis k) =
              if j = k then 1 else 0 := by
            by_cases hjk : j = k
            · subst hjk
              simp [hF.eigenvectorBasis.norm_eq_one]
            · simp [hjk, hF.eigenvectorBasis.orthonormal.2 hjk]
          rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
          simp only [dotProduct, star_trivial] at horth
          rw [horth]
          by_cases hkj : k = j
          · simp [hkj]
          · simp [hkj, Ne.symm hkj]
        calc ∑ x : ι, (∑ y : ι, NormedSpace.exp (t • shiftedNegFixedNode H ψ.ofLp hF) x y *
                φ.ofLp y) * (hF.eigenvectorBasis j).ofLp x
            = ∑ x : ι, ∑ y : ι, ∑ k : ι,
                Real.exp (t * (groundEnergy hF - hF.eigenvalues k)) * U x k * U y k *
                  φ.ofLp y * (hF.eigenvectorBasis j).ofLp x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [exp_shiftedNegFixedNode_apply, Finset.sum_mul, Finset.sum_mul]
          _ = ∑ k : ι, Real.exp (t * (groundEnergy hF - hF.eigenvalues k)) *
                (∑ x : ι, U x k * (hF.eigenvectorBasis j).ofLp x) *
                (∑ y : ι, φ.ofLp y * U y k) := by
              rw [Finset.sum_comm]
              conv_lhs =>
                arg 2; ext y
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ ↦ by ring
          _ = Real.exp (t * (groundEnergy hF - hF.eigenvalues j)) *
                (∑ y : ι, φ.ofLp y * (hF.eigenvectorBasis j).ofLp y) := by
              rw [Finset.sum_eq_single j]
              · rw [hcol j]
                simp only [↓reduceIte, mul_one]
                congr 1
              · intro k _ hkj
                rw [hcol k, ite_eq_right_iff.mpr fun h ↦ (hkj h).elim, mul_zero, zero_mul]
              · intro hj'; exact (hj' (Finset.mem_univ j)).elim
      rw [hexpφ] at hinner_eq
      change inner ℝ (hF.eigenvectorBasis j) φ =
        Real.exp (t * (groundEnergy hF - hF.eigenvalues j)) *
          inner ℝ (hF.eigenvectorBasis j) φ at hinner_eq
      nlinarith
    have hφ_eq : φ = inner ℝ (hF.eigenvectorBasis j₀) φ • hF.eigenvectorBasis j₀ := by
      have hsum' := (hF.eigenvectorBasis.sum_repr' φ).symm
      rw [Finset.sum_eq_single j₀] at hsum'
      · exact hsum'
      · intro j _ hj; simp [hcoord j hj]
      · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
    conv_lhs => rw [hφ_eq]
    rw [map_smul, hF.toEuclideanLin_eigenvectorBasis j₀,
      eigenvalues_ascendingEigIndex hF ⟨0, Fintype.card_pos⟩,
      ← groundEnergy_eq_sortedEigenvalue hF]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    conv_rhs => rw [hφ_eq]
    rw [smul_comm]
  have hMφ : shiftedNegFixedNode H ψ.ofLp hF *ᵥ φ.ofLp = 0 := by
    ext x
    unfold shiftedNegFixedNode
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    have hx := congr_fun (congr_arg WithLp.ofLp hFφ) x
    change groundEnergy hF * φ.ofLp x - (fixedNodeHamiltonian H ψ.ofLp *ᵥ φ.ofLp) x = 0
    have hx' : (fixedNodeHamiltonian H ψ.ofLp *ᵥ φ.ofLp) x = groundEnergy hF * φ.ofLp x := hx
    linarith
  have hGη : fixedNodeGenerator H ψ.ofLp *ᵥ η = 0 := by
    rw [fixedNodeGenerator_eq_conj hgs hpos hF, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change ampDiag ψ.ofLp *ᵥ (shiftedNegFixedNode H ψ.ofLp hF *ᵥ φ.ofLp) = 0
    rw [hMφ, Matrix.mulVec_zero]
  exact eq_pi_of_fixedNodeGenerator_mulVec_eq_zero hgs hpos hsum hGη

/-- **Lemma 3 (Generator matrix, `lemma:gen`, `main.tex` L484–518)**:
The generator matrix $G = \mathrm{fixedNodeGenerator}\ H\ \psi$ has the same characteristic
polynomial as $M = \lambda_1(F) I - F$ (hence real non-positive eigenvalues with largest $0$ and
second-largest $-\gamma_F$), $e^{t G}$ is column-stochastic for every $t \ge 0$, and $\pi$ is the
unique steady state of both $G$ and $e^{t G}$ (for every $t > 0$). -/
theorem lemma_generator_matrix [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι}
    (hgs : IsUniqueGroundState H ψ) (hpos : HasPositiveSupport ψ.ofLp) :
    let G := fixedNodeGenerator H ψ.ofLp
    let π := realGroundStateDist ψ.ofLp
    ∃ hF : (fixedNodeHamiltonian H ψ.ofLp).IsHermitian,
      let M := shiftedNegFixedNode H ψ.ofLp hF
      let hM := shiftedNegFixedNode_isHermitian hF
      G.charpoly = M.charpoly ∧
      (∀ j : ι, hM.eigenvalues j ≤ 0) ∧
      hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 ∧
      hM.eigenvalues₀ ⟨1, by have := hgs.card_ge_two; omega⟩ = -spectralGap hF hgs.card_ge_two ∧
      (∀ t : ℝ, 0 ≤ t → IsColumnStochastic (NormedSpace.exp (t • G))) ∧
      G *ᵥ π = 0 ∧
      (∀ η : ι → ℝ, ∑ x : ι, η x = 1 → G *ᵥ η = 0 → η = π) ∧
      (∀ t : ℝ, 0 < t → ∀ η : ι → ℝ, ∑ x : ι, η x = 1 →
        NormedSpace.exp (t • G) *ᵥ η = η → η = π) := by
  obtain ⟨hF, _, _, _, _⟩ := lemma_fixed_node hgs hpos
  obtain ⟨hnonpos, h0, h1⟩ := shiftedNegFixedNode_eigenvalues hgs hF
  refine ⟨hF, charpoly_fixedNodeGenerator hgs hpos hF, hnonpos, h0, h1,
    fun t ht ↦ exp_fixedNodeGenerator_isColumnStochastic H ψ.ofLp ht,
    fixedNodeGenerator_mulVec_pi hgs hpos,
    fun η hsum hstat ↦ eq_pi_of_fixedNodeGenerator_mulVec_eq_zero hgs hpos hsum hstat,
    fun t ht η hsum hstat ↦ eq_pi_of_exp_fixedNodeGenerator_mulVec_eq hgs hpos ht hsum hstat⟩

end Generator

/-! ### 3. Detailed Balance and Theorem 1 (Rapid Mixing, `thm:main1`) -/

section RapidMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Detailed balance condition Eq. `(db)` (`main.tex` L527):
$\pi(z) \langle y | e^{t G} | z \rangle = \pi(y) \langle z | e^{t G} | y \rangle$. -/
theorem ctmc_detailed_balance [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι}
    (hgs : IsUniqueGroundState H ψ) (hpos : HasPositiveSupport ψ.ofLp)
    (t : ℝ) (y z : ι) :
    realGroundStateDist ψ.ofLp z * NormedSpace.exp (t • fixedNodeGenerator H ψ.ofLp) y z =
      realGroundStateDist ψ.ofLp y * NormedSpace.exp (t • fixedNodeGenerator H ψ.ofLp) z y := by
  obtain ⟨hF, _, _, _, _⟩ := lemma_fixed_node hgs hpos
  rw [exp_fixedNodeGenerator_eq_conj hgs hpos hF t]
  have hM_symm : (NormedSpace.exp (t • shiftedNegFixedNode H ψ.ofLp hF)).IsSymm := by
    have hMs : (t • shiftedNegFixedNode H ψ.ofLp hF).IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_smul]
      congr 1
      ext a b
      simpa [Matrix.conjTranspose_apply] using
        congr_fun (congr_fun (shiftedNegFixedNode_isHermitian hF).eq a) b
    exact Matrix.IsSymm.exp hMs
  have hsym_yz : NormedSpace.exp (t • shiftedNegFixedNode H ψ.ofLp hF) y z =
      NormedSpace.exp (t • shiftedNegFixedNode H ψ.ofLp hF) z y :=
    (congr_fun (congr_fun hM_symm y) z).symm
  simp only [ampDiag, ampDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul,
    realGroundStateDist_apply, sq]
  rw [hsym_yz]
  have hy : ψ.ofLp y ≠ 0 := hpos.apply y
  have hz : ψ.ofLp z ≠ 0 := hpos.apply z
  field_simp [hy, hz]

omit [DecidableEq ι] in
/-- Cauchy-Schwarz chi-squared bound Eq. `(mixing_eq1)` (`main.tex` L545–547):
for any probability distributions $p, \pi$ with $\pi(y) > 0$,
$\|p - \pi\|_1^2 \le -1 + \sum_y \frac{p(y)^2}{\pi(y)}$. -/
theorem l1Dist_sq_le_chiSq {p π : ι → ℝ} (hp : ∑ y : ι, p y = 1)
    (hπ_sum : ∑ y : ι, π y = 1) (hπ_pos : ∀ y : ι, 0 < π y) :
    (l1Dist p π) ^ 2 ≤ -1 + ∑ y : ι, (p y) ^ 2 / π y := by
  rw [l1Dist_eq]
  have hcs : (∑ y : ι, |p y - π y|) ^ 2 ≤
      (∑ y : ι, π y) * (∑ y : ι, (p y - π y) ^ 2 / π y) := by
    have hrewrite : ∀ y : ι, |p y - π y| =
        Real.sqrt (π y) * (|p y - π y| / Real.sqrt (π y)) := fun y ↦ by
      have hsq : Real.sqrt (π y) ≠ 0 := (Real.sqrt_pos.mpr (hπ_pos y)).ne'
      field_simp [hsq]
    rw [Finset.sum_congr rfl fun y _ ↦ hrewrite y]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun y : ι ↦ Real.sqrt (π y)) (fun y : ι ↦ |p y - π y| / Real.sqrt (π y))
    refine h.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt (hπ_pos y).le
    · refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [div_pow, sq_abs, Real.sq_sqrt (hπ_pos y).le]
  rw [hπ_sum, one_mul] at hcs
  have hexpand : ∑ y : ι, (p y - π y) ^ 2 / π y = -1 + ∑ y : ι, (p y) ^ 2 / π y := by
    have hterm : ∀ y : ι, (p y - π y) ^ 2 / π y = (p y) ^ 2 / π y - 2 * p y + π y := fun y ↦ by
      have hy : π y ≠ 0 := (hπ_pos y).ne'
      field_simp [hy]
      ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hp, hπ_sum]
    ring
  linarith

/-- Eq. `(eq:gfbound)` (`main.tex` L581–583):
$\|\pi_t - \pi\|_1 \le \frac{e^{-\gamma_F t}}{\sqrt{\pi(x_{in})}}$ for all $t \ge 0$ and
all $x_{in}$. -/
theorem theorem_rapid_mixing_fixedNode [Nonempty ι] {H : Matrix ι ι ℝ}
    {ψ : EuclideanSpace ℝ ι} (hgs : IsUniqueGroundState H ψ)
    (hpos : HasPositiveSupport ψ.ofLp)
    (hF : (fixedNodeHamiltonian H ψ.ofLp).IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (x_in : ι) :
    l1Dist (ctmcDist (fixedNodeGenerator H ψ.ofLp) x_in t) (realGroundStateDist ψ.ofLp) ≤
      Real.exp (-(spectralGap hF hgs.card_ge_two * t)) /
        Real.sqrt (realGroundStateDist ψ.ofLp x_in) := by
  let G := fixedNodeGenerator H ψ.ofLp
  let M := shiftedNegFixedNode H ψ.ofLp hF
  let π := realGroundStateDist ψ.ofLp
  let π_t := ctmcDist G x_in t
  obtain ⟨hF', hFgs, _, _, _⟩ := lemma_fixed_node hgs hpos
  have hπ_pos : ∀ y : ι, 0 < π y := fun y ↦ realGroundStateDist_pos hpos y
  have hπ_sum : ∑ y : ι, π y = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq ψ
    rw [hgs.norm_eq_one, one_pow] at hsq
    simpa [π, realGroundStateDist_apply, Real.norm_eq_abs, sq_abs] using hsq.symm
  have hπt_sum : ∑ y : ι, π_t y = 1 := by
    simpa [π_t, ctmcDist_apply] using
      sum_col_exp_eq_one (sum_col_fixedNodeGenerator H ψ.ofLp) t x_in
  -- Step 1: Eq. (mixing_eq1)
  have hsq1 : (l1Dist π_t π) ^ 2 ≤ -1 + ∑ y : ι, (π_t y) ^ 2 / π y :=
    l1Dist_sq_le_chiSq hπt_sum hπ_sum hπ_pos
  -- Step 2: Detailed balance Eqs. (mixing_eq2)–(mixing_eq3)
  have hchi : ∑ y : ι, (π_t y) ^ 2 / π y =
      NormedSpace.exp ((2 * t) • M) x_in x_in / π x_in := by
    have hterm : ∀ y : ι, (π_t y) ^ 2 / π y =
        (NormedSpace.exp (t • G) x_in y * NormedSpace.exp (t • G) y x_in) / π x_in := by
      intro y
      have hdb := ctmc_detailed_balance hgs hpos t y x_in
      have hy : π y ≠ 0 := (hπ_pos y).ne'
      have hx : π x_in ≠ 0 := (hπ_pos x_in).ne'
      dsimp only [π_t]
      rw [ctmcDist_apply]
      field_simp [hy, hx]
      linear_combination (NormedSpace.exp (t • G) y x_in) * hdb
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_div]
    congr 1
    have hmul : ∑ y : ι, NormedSpace.exp (t • G) x_in y * NormedSpace.exp (t • G) y x_in =
        (NormedSpace.exp (t • G) * NormedSpace.exp (t • G)) x_in x_in := rfl
    rw [hmul, ← Matrix.exp_add_of_commute (t • G) (t • G) (Commute.refl _)]
    have h2t : t • G + t • G = (2 * t) • G := by rw [two_mul, add_smul]
    rw [h2t]
    dsimp only [G, M]
    rw [exp_fixedNodeGenerator_eq_conj hgs hpos hF (2 * t)]
    simp only [ampDiag, ampDiagInv, Matrix.mul_diagonal, Matrix.diagonal_mul]
    field_simp [hpos.apply x_in]
  -- Step 3: Spectral decomposition of `exp ((2 * t) • M) x_in x_in`
  have hdiag_bound : NormedSpace.exp ((2 * t) • M) x_in x_in ≤
      π x_in + Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t)) := by
    rw [exp_shiftedNegFixedNode_apply hF (2 * t) x_in x_in]
    let j₀ := ascendingEigIndex ι ⟨0, Fintype.card_pos⟩
    let U : Matrix ι ι ℝ := hF.eigenvectorUnitary
    -- Show `(U x_in j₀)^2 = π x_in`.
    have hu0_sq : (U x_in j₀) ^ 2 = π x_in := by
      have hj₀_eig : (fixedNodeHamiltonian H ψ.ofLp).toEuclideanLin (hF.eigenvectorBasis j₀) =
          groundEnergy hF • hF.eigenvectorBasis j₀ := by
        have h := hF.toEuclideanLin_eigenvectorBasis j₀
        rw [eigenvalues_ascendingEigIndex hF ⟨0, Fintype.card_pos⟩,
          ← groundEnergy_eq_sortedEigenvalue hF] at h
        simpa using h
      have hsmul := hFgs.eq_smul_of_isEigenvector hj₀_eig
      have hnorm : ‖hF.eigenvectorBasis j₀‖ = 1 := hF.eigenvectorBasis.norm_eq_one j₀
      have hc_sq : (inner ℝ ψ (hF.eigenvectorBasis j₀)) ^ 2 = 1 := by
        have hn := congr_arg (fun v ↦ ‖v‖) hsmul
        rw [hnorm, norm_smul, Real.norm_eq_abs, hgs.norm_eq_one, mul_one] at hn
        have habs : |inner ℝ ψ (hF.eigenvectorBasis j₀)| ^ 2 = 1 := by rw [← hn]; norm_num
        rwa [sq_abs] at habs
      have hx := congr_fun (congr_arg WithLp.ofLp hsmul) x_in
      rw [← hF.eigenvectorUnitary_apply x_in j₀] at hx
      change U x_in j₀ = inner ℝ ψ (hF.eigenvectorBasis j₀) * ψ.ofLp x_in at hx
      rw [hx, mul_pow, hc_sq, one_mul, ← realGroundStateDist_apply]
    -- Show `∑ j, (U x_in j)^2 = 1`.
    have hrow_sq : ∑ j : ι, (U x_in j) ^ 2 = 1 := by
      have hUU : (U * star U) x_in x_in = 1 := by
        dsimp only [U]
        rw [← Unitary.coe_star, Unitary.coe_mul_star_self hF.eigenvectorUnitary,
          Matrix.one_apply_eq]
      rw [← hUU]
      simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, sq]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hj₀_term :
        Real.exp (2 * t * (groundEnergy hF - hF.eigenvalues j₀)) * U x_in j₀ * U x_in j₀ =
          π x_in := by
      rw [eigenvalues_ascendingEigIndex hF ⟨0, Fintype.card_pos⟩,
        ← groundEnergy_eq_sortedEigenvalue hF, sub_self, mul_zero, Real.exp_zero, one_mul,
        ← sq, hu0_sq]
    rw [hj₀_term]
    gcongr
    calc ∑ j ∈ Finset.univ.erase j₀,
            Real.exp (2 * t * (groundEnergy hF - hF.eigenvalues j)) * U x_in j * U x_in j
        ≤ ∑ j ∈ Finset.univ.erase j₀,
            Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t)) * (U x_in j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          have hge := secondEigenvalue_le_eigenvalues_of_ne_ground hF hgs.card_ge_two hne
          have hexp_le : Real.exp (2 * t * (groundEnergy hF - hF.eigenvalues j)) ≤
              Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t)) := by
            apply Real.exp_le_exp.mpr
            rw [spectralGap_eq]
            nlinarith
          have hrw : Real.exp (2 * t * (groundEnergy hF - hF.eigenvalues j)) * U x_in j *
              U x_in j =
              Real.exp (2 * t * (groundEnergy hF - hF.eigenvalues j)) * (U x_in j) ^ 2 := by ring
          rw [hrw]
          exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _)
      _ = Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t)) *
            ∑ j ∈ Finset.univ.erase j₀, (U x_in j) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ (U x_in j) ^ 2)
            (Finset.mem_univ j₀)
          rw [hrow_sq, hu0_sq] at hsplit
          linarith [hπ_pos x_in]
      _ = Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t)) := mul_one _
  -- Step 4: Combine and take square roots.
  have hsq_final : (l1Dist π_t π) ^ 2 ≤
      (Real.exp (-(spectralGap hF hgs.card_ge_two * t)) / Real.sqrt (π x_in)) ^ 2 := by
    have hdiv : -1 + NormedSpace.exp ((2 * t) • M) x_in x_in / π x_in ≤
        Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t)) / π x_in := by
      have hx_pos : 0 < π x_in := hπ_pos x_in
      have h1 : NormedSpace.exp ((2 * t) • M) x_in x_in / π x_in ≤
          (π x_in + Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t))) / π x_in :=
        div_le_div_of_nonneg_right hdiag_bound hx_pos.le
      rw [add_div, div_self hx_pos.ne'] at h1
      linarith
    have hrhs : (Real.exp (-(spectralGap hF hgs.card_ge_two * t)) / Real.sqrt (π x_in)) ^ 2 =
        Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t)) / π x_in := by
      rw [div_pow, Real.sq_sqrt (hπ_pos x_in).le, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [hrhs]
    calc (l1Dist π_t π) ^ 2 ≤ -1 + ∑ y : ι, (π_t y) ^ 2 / π y := hsq1
      _ = -1 + NormedSpace.exp ((2 * t) • M) x_in x_in / π x_in := by rw [hchi]
      _ ≤ Real.exp (-(2 * spectralGap hF hgs.card_ge_two * t)) / π x_in := hdiv
  have hlhs_nn : 0 ≤ l1Dist π_t π := l1Dist_nonneg _ _
  have hrhs_nn : 0 ≤ Real.exp (-(spectralGap hF hgs.card_ge_two * t)) / Real.sqrt (π x_in) :=
    div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  nlinarith

/-- **Theorem 1 (Rapid mixing, `thm:main1`, `main.tex` L222–238, general real-Hamiltonian form)**:
For any real symmetric Hamiltonian $H$ with unique ground state $\psi$ satisfying Eq. `(eq:pos)`
and spectral gap $\gamma = \mathrm{spectralGap}\ H$, the CTMC with generator
$G = \mathrm{fixedNodeGenerator}\ H\ \psi$ has unique steady distribution $\pi(x) = \psi(x)^2$,
column-stochastic $e^{Gt}$, and satisfies Eq. `(eq:dist_t)`:
$$\|\pi_t - \pi\|_1 \le \frac{e^{-\gamma t}}{\sqrt{\pi(x_{in})}}$$
for all $t \ge 0$ and all starting states $x_{in}$. -/
theorem theorem_rapid_mixing [Nonempty ι] {H : Matrix ι ι ℝ} {ψ : EuclideanSpace ℝ ι}
    (hgs : IsUniqueGroundState H ψ) (hpos : HasPositiveSupport ψ.ofLp) :
    let G := fixedNodeGenerator H ψ.ofLp
    let π := realGroundStateDist ψ.ofLp
    (∀ t : ℝ, 0 ≤ t → IsColumnStochastic (NormedSpace.exp (t • G))) ∧
    G *ᵥ π = 0 ∧
    (∀ η : ι → ℝ, ∑ x : ι, η x = 1 → G *ᵥ η = 0 → η = π) ∧
    (∀ (t : ℝ), 0 ≤ t → ∀ x_in : ι,
      l1Dist (ctmcDist G x_in t) π ≤
        Real.exp (-(spectralGap hgs.isHermitian hgs.card_ge_two * t)) /
          Real.sqrt (π x_in)) := by
  obtain ⟨hF, _, _, _, hgap_le⟩ := lemma_fixed_node hgs hpos
  refine ⟨fun t ht ↦ exp_fixedNodeGenerator_isColumnStochastic H ψ.ofLp ht,
    fixedNodeGenerator_mulVec_pi hgs hpos,
    fun η hsum hstat ↦ eq_pi_of_fixedNodeGenerator_mulVec_eq_zero hgs hpos hsum hstat,
    fun t ht x_in ↦ ?_⟩
  have h1 := theorem_rapid_mixing_fixedNode hgs hpos hF ht x_in
  refine h1.trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
  nlinarith

/-- Bridge: any nonnegative normalized function `p : ι → ℝ` defines a `PMF ι`. -/
noncomputable def pmfOfRealDist (p : ι → ℝ) (hnn : ∀ x : ι, 0 ≤ p x)
    (hsum : ∑ x : ι, p x = 1) : PMF ι :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), hsum, ENNReal.ofReal_one])

omit [DecidableEq ι] in
/-- Total variation distance in `Cslib.Probability.PMF` is bounded by the $\ell_1$ distance. -/
theorem cslib_dist_pmfOfRealDist_le {p q : ι → ℝ} (hp_nn : ∀ x, 0 ≤ p x)
    (hp_sum : ∑ x, p x = 1) (hq_nn : ∀ x, 0 ≤ q x) (hq_sum : ∑ x, q x = 1) :
    dist (pmfOfRealDist p hp_nn hp_sum) (pmfOfRealDist q hq_nn hq_sum) ≤ l1Dist p q := by
  have h1 : ENNReal.ofReal (dist (pmfOfRealDist p hp_nn hp_sum) (pmfOfRealDist q hq_nn hq_sum)) ≤
      ENNReal.ofReal (l1Dist p q) := by
    rw [Cslib.Probability.PMF.ofReal_dist, tsum_fintype, l1Dist_eq,
      ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ abs_nonneg _)]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    simp only [pmfOfRealDist, PMF.ofFintype_apply]
    rw [← ENNReal.ofReal_sub _ (hq_nn x)]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (ENNReal.ofReal_le_ofReal_iff (l1Dist_nonneg p q)).mp h1

end RapidMixing

end Papers.arxiv_2207_07044
