module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir S. Gerdjikov, Georgi G. Grahovski,
   Alexander A. Stefanov, "Real Hamiltonian forms of affine Toda field theories: spectral
   aspects", arXiv:2205.03844 (v1), https://arxiv.org/abs/2205.03844, DOI:
   https://doi.org/10.1134/S0040577922080037. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03844.ExceptionalFG
public import Papers.arxiv_2205_03844.ExceptionalE6
public import Papers.arxiv_2205_03844.ExceptionalE7
public import Papers.arxiv_2205_03844.ExceptionalE8
public import Papers.arxiv_2205_03844.CoxeterSpectral
public import Papers.arxiv_2205_03844.ExceptionalSpectral

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Counterexamples and Adjustments for `arXiv:2205.03844v1`

This module formalizes compiling counterexamples on genuine carriers under all standing
assumptions for the mathematical errata in the compiled body of
`main.tex` (`arXiv:2205.03844v1`, lines 1--1631), paired with the
repaired definitions and theorems in `RealHamiltonianForm.lean`, `CoxeterSpectral.lean`,
`ExceptionalE6.lean`, `ExceptionalE7.lean`, `ExceptionalE8.lean`, and `ExceptionalFG.lean`:

1. **CATFT Hamiltonian density (`\label{eq:H_0}`, L304)**: omits Kac--Moody marks `n_k` and `- 1`,
   leaving `(r + 1 : ℝ) ≠ 0` at the vacuum `(0, 0, 0, 0)`
   (`erratum_complex_toda_hamiltonian_vacuum_nonzero`).
2. **Black reflection on white roots (`\label{eq:alj}`, L328--329)**: prints
   `\mathcal{C}^\# \alpha_j = \alpha_j` for `\alpha_j \in W_g`, whereas `S_b(\alpha_j) = \alpha_j`
   requires `\alpha_j` to be orthogonal to every black root, which fails already for `\alpha_4`
   in `E₆⁽¹⁾` (`erratum_blackReflection_white_root_not_fixed`).
3. **`E₈⁽¹⁾` minimal root (`\label{eq:e8roots}`, L524)**: copy-pastes the `E₆` vector
   `\frac{1}{2}(e_1 + e_2 + e_3 + e_4 + e_5 - e_6 - e_7 + e_8)`, violating
   `-\alpha_0 = \sum_{k=1}^8 n_k \alpha_k` and `\omega_8 = -\alpha_0`
   (`erratum_e8_minimal_root_fails`).
4. **`G₂` fundamental weight `\omega_1` (`\label{ssec:G2-1}`, L677)**: prints
   `\omega_1 = e_1 - e_2 + 2e_3`, which is not orthogonal to `e_1 + e_2 + e_3` and fails coroot
   duality against both `e_1 - e_2` and the corrected `G₂` simple roots
   (`erratum_g2_printed_omega1_fails`).
5. **`G₂⁽¹⁾` printed roots and spectral ray (`\label{eq:g2roots}`, `\label{eq:del0G2}`,
   `\label{eq:laG2}`, L672, L1338, L1348)**: `\alpha_2 = -e_1 + e_2 + e_3` is not orthogonal to
   `e_1 + e_2 + e_3`, `\label{eq:del0G2}` omits the minus sign on `\alpha_0`, and `\label{eq:laG2}`
   prints `l_1 : \arg \lambda = \pi/12` instead of `\pi/6`
   (`erratum_g2_printed_roots_and_ray_fail`).
6. **Sector upper bound (`\label{eq:l-nu}`, L842)**: omits `\pi` in `\nu / h_g`, rendering the
   printed sector `\Omega_\nu` empty for all `0 < h` and `2 ≤ \nu` (`erratum_printed_sector_empty`).
7. **Notation clarification for `C_g` vs. `\tilde{C}_g` (`\label{eq:calL}`)**:
   in `\mathcal{L}`, the reduction automorphism is the Weyl-group realization `\tilde{C}_g`
   (writing `C_g` without a tilde is a minor notation slip), and `Q_x` lies in the
   `1`-eigenspace of `\tilde{C}_g` (not `\omega^{-s}`-weighted, which projects onto the
   `\omega`-eigenspace). If the Cartan-torus element `C_g` satisfying
   `C_g E_{\alpha_j} C_g^{-1} = \omega E_{\alpha_j}` were used literally in an unweighted orbit
   sum, that sum would vanish for `h > 1` (`erratum_coxeter_unweighted_orbit_eq_zero`,
   instantiated on `sl₃` in `erratum_sl3_unweighted_orbit_eq_zero`).
8. **Diagonal minor formula (`\label{eq:dpm}`, L1056)**: prints the off-diagonal pairing
   `\langle \omega_j^- | \hat{S}_\nu^- S_\nu^+(\lambda) | \omega_j^+ \rangle` instead of
   `\langle \omega_j^- | \hat{S}_\nu^- S_\nu^+(\lambda) | \omega_j^- \rangle`, which vanishes on the
   fundamental `SL(2, ℂ)` representation at `S_\nu^+ = S_\nu^- = I_2`
   (`erratum_dpm_off_diag_zero_at_one`).
9. **`E₆⁽¹⁾` minimal root sign (`\label{eq:del0E6}`, L1148)**: `\alpha_0` carries `+` instead of
   `-`, breaking the null-root relation (`erratum_e6_del0_null_relation_fails`).
10. **`E₇` Coxeter matrix and polynomial (`\label{eq:Ce7}`, `\label{eq:Pe7}`, L1214--1223)**:
    printed `C_{E_7}` omits the `e_6` row so rows `0` and `2` are non-orthogonal, and printed
    `P_{E_7}` has degree `8` so it equals no `7 × 7` characteristic polynomial
    (`erratum_e7_printed_matrix_rows_not_orthogonal`, `erratum_e7_printed_charpoly_deg_ne_seven`).
11. **`E₈` Coxeter determinant (`\label{eq:CE8}`, L1258)**: prints `\det C_{E_8} = -1`, whereas
    `\det C_{E_8} = 1` (`erratum_e8_det_ne_neg_one`).
12. **`F₄` Coxeter basis signs (`\label{eq:CF4}`, L1288--1298)**: in the printed unsigned basis
    `(e_1, e_2, e_3, e_4)`, both `S_1 \circ S_2` and `S_2 \circ S_1` give `(0, 1)` entry
    `1/2 ≠ -1/2` (`erratum_f4_unsigned_basis_matrix_entry_ne`).
13. **`E₆⁽¹⁾` RHF `-1`-eigenspace intersection (`\label{eq:M-c}`, `\label{eq:palj}`, L318--350)**:
    combining `q⁻ ∈ V_-` (`S_b q⁻ = -q⁻`) with `(q⁻, α_j) = 0` for white roots `α_j ∈ W_{E₆}`
    forces `q⁻ = 0` (`erratum_e6_rhfMinus_inter_white_perp_eq_zero`).
14. **Spurious `i` in `ω^ℂ` (`\label{eq:ome_0}`, L307)**: `(d p⁰ ∧ i d q⁰) - (d p¹ ∧ d q¹)`
    evaluates to `i` on real rank-1 basis pairs (`erratum_ome0_spurious_imaginary_factor`).
15. **Swapped `B_g / W_g` labels in `\label{eq:laE6}` and `\label{eq:laG2}` (L1163--1164,
    L1347--1348)**: both displays interchange `B_g` and `W_g` relative to Figures 1 and 5,
    Section 3, and the Coxeter-plane rays `l₀, l₁` (`erratum_e6_g2_label_swap`).
-/

public section

namespace Papers.arxiv_2205_03844

open Matrix Polynomial

/-- **Erratum 1 (`\label{eq:H_0}`, L304):** omitting the Kac--Moody marks `n_k` and constant
offset `- 1` in the complexified ATFT Hamiltonian density gives `(r + 1 : ℝ) ≠ 0` at the vacuum
`(0, 0, 0, 0)`, contradicting `\mathcal{H}_{ATFT}^\mathbb{C} = \mathrm{Re}\,\mathcal{H}_{ATFT}`
at the vacuum, while `complexTodaHamiltonianDensity d 0 0 0 0 = 0`. -/
theorem erratum_complex_toda_hamiltonian_vacuum_nonzero {r : ℕ} (d : AdmissibleRootDatum r) :
    let printedH0 (q₀ q₁ p₀ p₁ : EuclideanSpace ℝ (Fin r)) : ℝ :=
      (1 / 2 : ℝ) * inner ℝ p₀ p₀ - (1 / 2 : ℝ) * inner ℝ p₁ p₁ +
        ∑ j : Fin (r + 1),
          Real.exp (-inner ℝ q₀ (d.extRoot j)) * Real.cos (inner ℝ q₁ (d.extRoot j))
    printedH0 0 0 0 0 = (r + 1 : ℝ) ∧ printedH0 0 0 0 0 ≠ 0 ∧
      complexTodaHamiltonianDensity d 0 0 0 0 = 0 := by
  intro printedH0
  have hval : printedH0 0 0 0 0 = (r + 1 : ℝ) := by
    simp [printedH0]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    positivity
  · simp [complexTodaHamiltonianDensity_def]

/-- **Erratum 2 (`\label{eq:alj}`, L328--329):** (a) any root fixed by the black reflection
product `P.blackReflectionOp` must be orthogonal to every black root, and (b) in `E₆⁽¹⁾`, the
white root `α₄ = e6AdmissibleRootDatum.extRoot 4 = e6SimpleRoot6D 3` is not fixed by
`e6BipartitePartition.blackReflectionOp`. -/
theorem erratum_blackReflection_white_root_not_fixed :
    (∀ {r : ℕ} {d : AdmissibleRootDatum r} (P : BipartiteRootPartition d) (j : Fin (r + 1)),
      P.blackReflectionOp (d.extRoot j) = d.extRoot j →
        ∀ k : Fin (r + 1), P.isWhite k = false → inner ℝ (d.extRoot j) (d.extRoot k) = 0) ∧
    (e6BipartitePartition.isWhite 4 = true ∧
      e6AdmissibleRootDatum.extRoot 4 = e6SimpleRoot6D 3 ∧
      e6BipartitePartition.blackReflectionOp (e6SimpleRoot6D 3) ≠ e6SimpleRoot6D 3) := by
  have hgen : ∀ {r : ℕ} {d : AdmissibleRootDatum r} (P : BipartiteRootPartition d)
      (j : Fin (r + 1)), P.blackReflectionOp (d.extRoot j) = d.extRoot j →
      ∀ k : Fin (r + 1), P.isWhite k = false → inner ℝ (d.extRoot j) (d.extRoot k) = 0 := by
    intro r d P j hfix k hk
    have hinner := P.blackReflectionOp_inner (d.extRoot j) (d.extRoot k)
    rw [hfix, P.blackReflectionOp_of_black hk, inner_neg_right] at hinner
    linarith
  refine ⟨fun {r} {d} P j hfix k hk ↦ hgen P j hfix k hk, by simp, ?_, ?_⟩
  · exact e6AdmissibleRootDatum_extRoot_succ 3
  · intro hfix
    rw [← e6AdmissibleRootDatum_extRoot_succ 3] at hfix
    have horth := hgen e6BipartitePartition 4 hfix 3 (by simp)
    rw [show (4 : Fin 7) = (3 : Fin 6).succ from rfl,
      show (3 : Fin 7) = (2 : Fin 6).succ from rfl,
      e6AdmissibleRootDatum_extRoot_succ, e6AdmissibleRootDatum_extRoot_succ] at horth
    rw [e6SimpleRoot6D_def] at horth
    simp [euclidean_inner_eq_sum, Fin.sum_univ_six] at horth

/-- **Erratum 3 (`\label{eq:e8roots}`, L524):** the printed `α₀` for `E₈⁽¹⁾` (copy-pasted from
`E₆⁽¹⁾`) violates both `-α₀ = ∑_{k=1}^8 n_k α_k` and `ω₈ = -α₀`. -/
theorem erratum_e8_minimal_root_fails :
    let printedE8Alpha0 : EuclideanSpace ℝ (Fin 8) :=
      (1 / 2 : ℝ) • (stdBasisVec 8 0 + stdBasisVec 8 1 + stdBasisVec 8 2 + stdBasisVec 8 3 +
        stdBasisVec 8 4 - stdBasisVec 8 5 - stdBasisVec 8 6 + stdBasisVec 8 7)
    printedE8Alpha0 + ∑ k : Fin 8, (e8Marks k : ℝ) • e8SimpleRoot k ≠ 0 ∧
      e8FundWeight 7 ≠ -printedE8Alpha0 := by
  intro printedE8Alpha0
  refine ⟨?_, ?_⟩
  · intro hzero
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v.ofLp 0) hzero
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      Fin.sum_univ_eight, printedE8Alpha0, e8Marks_eq, e8SimpleRoot_ofLp_zero,
      stdBasisVec_ofLp] at hcoord
    norm_num at hcoord
  · intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v.ofLp 7) heq
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e8FundWeight_seven_ofLp_seven,
      printedE8Alpha0] at hcoord
    norm_num at hcoord

/-- **Erratum 4 (`\label{ssec:G2-1}`, L677):** the printed fundamental weight
`ω₁ = e₁ - e₂ + 2e₃` is not orthogonal to `e₁ + e₂ + e₃`, fails coroot duality against
`e₁ - e₂`, and fails coroot duality against both corrected simple roots `g2Root3D 1` and
`g2Root3D 2`. -/
theorem erratum_g2_printed_omega1_fails :
    let printedOmega1 : EuclideanSpace ℝ (Fin 3) :=
      stdBasisVec 3 0 - stdBasisVec 3 1 + (2 : ℝ) • stdBasisVec 3 2
    let normalVec : EuclideanSpace ℝ (Fin 3) :=
      stdBasisVec 3 0 + stdBasisVec 3 1 + stdBasisVec 3 2
    let printedAlpha1 : EuclideanSpace ℝ (Fin 3) := stdBasisVec 3 0 - stdBasisVec 3 1
    inner ℝ printedOmega1 normalVec ≠ 0 ∧
      (2 * inner ℝ printedOmega1 printedAlpha1) / inner ℝ printedAlpha1 printedAlpha1 ≠ 1 ∧
      (2 * inner ℝ printedOmega1 (g2Root3D 1)) / inner ℝ (g2Root3D 1) (g2Root3D 1) ≠ 1 ∧
      (2 * inner ℝ printedOmega1 (g2Root3D 2)) / inner ℝ (g2Root3D 2) (g2Root3D 2) ≠ 0 := by
  intro printedOmega1 normalVec printedAlpha1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [euclidean_inner_eq_sum, Fin.sum_univ_three, printedOmega1, normalVec,
      printedAlpha1, g2Root3D_def] <;>
    norm_num

/-- **Erratum 5 (`\label{eq:g2roots}`, `\label{eq:del0G2}`, `\label{eq:laG2}`):**
(a) the printed root `α₂ = -e₁ + e₂ + e₃` is not orthogonal to `e₁ + e₂ + e₃` (`dot = 1 ≠ 0`),
(b) `\label{eq:del0G2}` prints `+α₀ = 3α₁ + 2α₂` instead of `-α₀`, and
(c) `\label{eq:laG2}` prints `l₁ : arg λ = π / 12` whereas `spectralRayAngle 6 1 = π / 6`. -/
theorem erratum_g2_printed_roots_and_ray_fail :
    let printedAlpha2 : EuclideanSpace ℝ (Fin 3) :=
      -stdBasisVec 3 0 + stdBasisVec 3 1 + stdBasisVec 3 2
    let normalVec : EuclideanSpace ℝ (Fin 3) :=
      stdBasisVec 3 0 + stdBasisVec 3 1 + stdBasisVec 3 2
    inner ℝ printedAlpha2 normalVec ≠ 0 ∧
      g2Root3D 0 ≠ (3 : ℝ) • g2Root3D 1 + (2 : ℝ) • g2Root3D 2 ∧
      spectralRayAngle 6 1 ≠ Real.pi / 12 := by
  intro printedAlpha2 normalVec
  refine ⟨?_, ?_, ?_⟩
  · simp [euclidean_inner_eq_sum, Fin.sum_univ_three, printedAlpha2, normalVec]
  · intro heq
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) heq
    simp [g2Root3D_ofLp_zero] at hcoord
    norm_num at hcoord
  · rw [spectralRayAngle_def]
    intro heq
    have hpi := Real.pi_pos
    linarith

/-- **Erratum 6 (`\label{eq:l-nu}`, L842):** omitting the factor `\pi` in the upper sector
bound `\nu / h_g` makes the printed sector `\Omega_\nu` empty whenever `0 < h` and `2 ≤ ν`. -/
theorem erratum_printed_sector_empty {h ν : ℕ} (hh : 0 < h) (hν : 2 ≤ ν) :
    {z : ℂ | ∃ r θ : ℝ, 0 ≤ r ∧ Real.pi * ((ν - 1 : ℕ) : ℝ) / h ≤ θ ∧
      θ ≤ (ν : ℝ) / h ∧ z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)} = ∅ := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro r θ _ hlo hhi _
  have hhpos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hle : Real.pi * ((ν - 1 : ℕ) : ℝ) / (h : ℝ) ≤ (ν : ℝ) / (h : ℝ) := hlo.trans hhi
  have hmul : Real.pi * ((ν - 1 : ℕ) : ℝ) ≤ (ν : ℝ) :=
    (div_le_div_iff_of_pos_right hhpos).mp hle
  have hsub : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hνr : (2 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [hsub] at hmul
  nlinarith

/-- **Notation clarification (`\label{eq:calL}`):** if `C_g` is the Cartan-torus realization
satisfying `C_g E_{α_j} C_g^{-1} = ω E_{α_j}` with `1 < h`, then the unweighted orbit sum
`∑_{s=0}^{h-1} C_g^s E_{α_j} C_g^{-s}` vanishes identically. (In `\label{eq:calL}`, `\mathcal{L}`
uses the Weyl-group realization `\tilde{C}_g` with a missing tilde, and `Q_x` lies in its
`1`-eigenspace.) -/
theorem erratum_coxeter_unweighted_orbit_eq_zero {r N h : ℕ} (hh : 1 < h)
    {d : AdmissibleRootDatum r} {G : ExtendedChevalleyGenerators d N}
    {Cg : Matrix (Fin N) (Fin N) ℂ} (hCg : IsCoxeterAdjointElement d G h Cg) (j : Fin (r + 1)) :
    (∑ s ∈ Finset.range h, Cg ^ s * G.E j * (Cg⁻¹) ^ s) = 0 := by
  have hstep : ∀ s : ℕ,
      Cg ^ s * G.E j * (Cg⁻¹) ^ s = (coxeterPrimitiveRoot h ^ s) • G.E j := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ' Cg s, pow_succ Cg⁻¹ s]
      calc
        (Cg * Cg ^ s) * G.E j * ((Cg⁻¹) ^ s * Cg⁻¹)
          = Cg * (Cg ^ s * G.E j * (Cg⁻¹) ^ s) * Cg⁻¹ := by simp only [Matrix.mul_assoc]
        _ = Cg * ((coxeterPrimitiveRoot h ^ s) • G.E j) * Cg⁻¹ := by rw [ih]
        _ = (coxeterPrimitiveRoot h ^ s) • (Cg * G.E j * Cg⁻¹) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = (coxeterPrimitiveRoot h ^ s) • (coxeterPrimitiveRoot h • G.E j) := by
            rw [hCg.conj_E j]
        _ = (coxeterPrimitiveRoot h ^ (s + 1)) • G.E j := by
            rw [smul_smul, mul_comm, pow_succ']
  simp_rw [hstep, ← Finset.sum_smul]
  have hsum_zero : (∑ s ∈ Finset.range h, coxeterPrimitiveRoot h ^ s) = 0 := by
    have hgeom : (coxeterPrimitiveRoot h - 1) *
        ∑ s ∈ Finset.range h, coxeterPrimitiveRoot h ^ s =
        coxeterPrimitiveRoot h ^ h - 1 := by
      rw [mul_comm, geom_sum_mul]
    rw [coxeterPrimitiveRoot_pow (Nat.zero_lt_of_lt hh), sub_self] at hgeom
    exact mul_eq_zero.mp hgeom |>.resolve_left (sub_ne_zero.mpr (coxeterPrimitiveRoot_ne_one hh))
  rw [hsum_zero, zero_smul]

/-- Concrete instantiation of `erratum_coxeter_unweighted_orbit_eq_zero` on `A₂⁽¹⁾` (`sl₃(ℂ)`
with `h = 3`), showing `∑_{s=0}^2 C_{sl₃}^s E_j C_{sl₃}^{-s} = 0` for each `j : Fin 3`. -/
theorem erratum_sl3_unweighted_orbit_eq_zero (j : Fin 3) :
    (∑ s ∈ Finset.range 3,
      sl3CoxeterElement ^ s * sl3ChevalleyGenerators.E j * (sl3CoxeterElement⁻¹) ^ s) = 0 :=
  erratum_coxeter_unweighted_orbit_eq_zero (by norm_num : 1 < 3) sl3_isCoxeterAdjointElement j

/-- **Erratum 8 (`\label{eq:dpm}`, L1056):** in the fundamental `2 × 2` representation of `SL(2)`
with highest/lowest weight vectors `ω⁺ = e₁`, `ω⁻ = e₂`, the printed off-diagonal pairing
`⟨ω⁻ | (S⁻)⁻¹ S⁺ | ω⁺⟩` vanishes at `S⁻ = S⁺ = I₂` (so `-ln ⟨ω⁻ | (S⁻)⁻¹ S⁺ | ω⁺⟩` is singular),
whereas the true diagonal pairing `⟨ω⁻ | (S⁻)⁻¹ S⁺ | ω⁻⟩` equals `1`. -/
theorem erratum_dpm_off_diag_zero_at_one :
    let ωPlus : Fin 2 → ℂ := ![1, 0]
    let ωMinus : Fin 2 → ℂ := ![0, 1]
    dotProduct (star ωMinus) ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ωPlus) = 0 ∧
      dotProduct (star ωMinus) ((1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ωMinus) = 1 := by
  simp [dotProduct, Matrix.one_mulVec, Fin.sum_univ_two]

/-- **Erratum 9 (`\label{eq:del0E6}`, L1148):** with the printed positive sign on `α₀` in `𝔼₆`,
the null-root relation `α₀ + ∑_{k=1}^6 n_k α_k = 0` fails (`‖·‖ ≠ 0`). -/
theorem erratum_e6_del0_null_relation_fails :
    let printedAlpha0 : EuclideanSpace ℝ (Fin 6) :=
      (1 / 2 : ℝ) • (stdBasisVec 6 0 + stdBasisVec 6 1 + stdBasisVec 6 2 +
        stdBasisVec 6 3 + stdBasisVec 6 4 + Real.sqrt 3 • stdBasisVec 6 5)
    printedAlpha0 + ∑ k : Fin 6, (e6Marks k : ℝ) • e6SimpleRoot6D k ≠ 0 := by
  intro printedAlpha0 hzero
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 6) ↦ v.ofLp 0) hzero
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    Fin.sum_univ_six, printedAlpha0, e6Marks_eq, e6SimpleRoot6D_ofLp_zero,
    stdBasisVec_ofLp] at hcoord
  norm_num at hcoord

/-- **Erratum 10a (`\label{eq:Ce7}`, L1214--1217):** the printed `6 × 7` array for `C_{E₇}` fails
row orthogonality (dot product of rows `0` and `2` is `-4/16 ≠ 0`). -/
theorem erratum_e7_printed_matrix_rows_not_orthogonal :
    let row0 : EuclideanSpace ℝ (Fin 7) :=
      (1 / 4 : ℝ) • ((-3 : ℝ) • stdBasisVec 7 0 - stdBasisVec 7 1 + stdBasisVec 7 2 +
        stdBasisVec 7 3 + stdBasisVec 7 4 + stdBasisVec 7 5 + Real.sqrt 2 • stdBasisVec 7 6)
    let row2 : EuclideanSpace ℝ (Fin 7) :=
      (1 / 4 : ℝ) • (-stdBasisVec 7 0 - stdBasisVec 7 1 - (3 : ℝ) • stdBasisVec 7 2 -
        stdBasisVec 7 3 - stdBasisVec 7 4 - stdBasisVec 7 5 - Real.sqrt 2 • stdBasisVec 7 6)
    inner ℝ row0 row2 ≠ 0 := by
  intro row0 row2 horth
  simp [euclidean_inner_eq_sum, Fin.sum_univ_seven, row0, row2] at horth
  ring_nf at horth
  simp only [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)] at horth
  norm_num at horth

/-- **Erratum 10b (`\label{eq:Pe7}`, L1223):** the printed polynomial
`z^7 + z^8 - z^4 - z^3 + z + 1` has degree `8 ≠ 7`, so it cannot equal the characteristic
polynomial of any `7 × 7` real matrix. -/
theorem erratum_e7_printed_charpoly_deg_ne_seven :
    ∀ M : Matrix (Fin 7) (Fin 7) ℝ,
      M.charpoly ≠ (X ^ 7 + X ^ 8 - X ^ 4 - X ^ 3 + X + 1 : ℝ[X]) := by
  intro M heq
  have hc : M.charpoly.coeff 8 = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Matrix.charpoly_natDegree_eq_dim]; simp)
  rw [heq] at hc
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one] at hc

/-- **Erratum 11 (`\label{eq:CE8}`, L1258):** the paper states `\det C_{E_8} = -1`, whereas the
actual determinant is `1 ≠ -1`. -/
theorem erratum_e8_det_ne_neg_one : matrixCE8.det ≠ (-1 : ℝ) := by
  rw [matrixCE8_det]
  norm_num

/-- **Erratum 12 (`\label{eq:CF4}`, L1288--1298):** in the printed unsigned orthonormal basis
`stdBasisVec 4` of `ℝ⁴`, both `S₁ ∘ S₂` and `S₂ ∘ S₁` (`S₁ = S_{α₁} ∘ S_{α₃}`,
`S₂ = S_{α₂} ∘ S_{α₄}`) have `(0, 1)` matrix entry `1 / 2`, whereas `matrixCF4 0 1 = -1 / 2`. -/
theorem erratum_f4_unsigned_basis_matrix_entry_ne :
    let S₁ := (Submodule.reflection (ℝ ∙ f4SimpleRoot 0)ᗮ).toLinearMap.comp
      (Submodule.reflection (ℝ ∙ f4SimpleRoot 2)ᗮ).toLinearMap
    let S₂ := (Submodule.reflection (ℝ ∙ f4SimpleRoot 1)ᗮ).toLinearMap.comp
      (Submodule.reflection (ℝ ∙ f4SimpleRoot 3)ᗮ).toLinearMap
    inner ℝ (stdBasisVec 4 0) ((S₁.comp S₂) (stdBasisVec 4 1)) = 1 / 2 ∧
      inner ℝ (stdBasisVec 4 0) ((S₂.comp S₁) (stdBasisVec 4 1)) = 1 / 2 ∧
      matrixCF4 0 1 = -(1 / 2 : ℝ) ∧
      inner ℝ (stdBasisVec 4 0) ((S₁.comp S₂) (stdBasisVec 4 1)) ≠ matrixCF4 0 1 ∧
      inner ℝ (stdBasisVec 4 0) ((S₂.comp S₁) (stdBasisVec 4 1)) ≠ matrixCF4 0 1 := by
  intro S₁ S₂
  have h12 : inner ℝ (stdBasisVec 4 0) ((S₁.comp S₂) (stdBasisVec 4 1)) = 1 / 2 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_four, S₁, S₂,
      reflection_orthogonal_singleton_apply, f4SimpleRoot_def]
    norm_num
  have h21 : inner ℝ (stdBasisVec 4 0) ((S₂.comp S₁) (stdBasisVec 4 1)) = 1 / 2 := by
    simp [euclidean_inner_eq_sum, Fin.sum_univ_four, S₁, S₂,
      reflection_orthogonal_singleton_apply, f4SimpleRoot_def]
    norm_num
  have hm : matrixCF4 0 1 = -(1 / 2 : ℝ) := by
    simp [matrixCF4_def]
  exact ⟨h12, h21, hm, by rw [h12, hm]; norm_num, by rw [h21, hm]; norm_num⟩

/-- **Erratum 13 (`\label{eq:M-c}`, `\label{eq:palj}`, L318--350):** in `E₆⁽¹⁾`, imposing both
the `-1`-eigenspace condition `v ∈ V_-` (`S_b v = -v`) and white-root orthogonality
`(v, α_j) = 0` for all `α_j ∈ W_{E₆}` (`\label{eq:palj}`) forces `v = 0`. -/
theorem erratum_e6_rhfMinus_inter_white_perp_eq_zero (v : EuclideanSpace ℝ (Fin 6))
    (hv_minus : v ∈ e6BipartitePartition.rhfMinusSubspace)
    (hv_white : ∀ j : Fin 7, e6BipartitePartition.isWhite j = true →
      inner ℝ v (e6AdmissibleRootDatum.extRoot j) = 0) : v = 0 := by
  have hplus_orth : ∀ u : EuclideanSpace ℝ (Fin 6),
      (∀ j : Fin 7, e6BipartitePartition.isWhite j = false →
        inner ℝ u (e6AdmissibleRootDatum.extRoot j) = 0) → inner ℝ u v = 0 := by
    intro u hu
    exact e6BipartitePartition.rhfPlusSubspace_orthogonal_rhfMinusSubspace
      ((e6BipartitePartition.mem_rhfPlusSubspace_iff_orthogonal_black u).mpr hu) hv_minus
  have hv5 : v.ofLp 5 = 0 := by
    have h := hplus_orth (stdBasisVec 6 5) fun j hj ↦ by
      cases j using Fin.cases with
      | zero => simp at hj
      | succ k =>
        rw [e6AdmissibleRootDatum_extRoot_succ]
        fin_cases k <;> simp [euclidean_inner_eq_sum, e6SimpleRoot6D_def] at hj ⊢
    simpa [euclidean_inner_eq_sum, Fin.sum_univ_six] using h
  have hv4 : v.ofLp 4 = 0 := by
    have h := hplus_orth (stdBasisVec 6 4) fun j hj ↦ by
      cases j using Fin.cases with
      | zero => simp at hj
      | succ k =>
        rw [e6AdmissibleRootDatum_extRoot_succ]
        fin_cases k <;> simp [euclidean_inner_eq_sum, e6SimpleRoot6D_def] at hj ⊢
    simpa [euclidean_inner_eq_sum, Fin.sum_univ_six] using h
  have hv23 : v.ofLp 2 + v.ofLp 3 = 0 := by
    have h := hplus_orth (stdBasisVec 6 2 + stdBasisVec 6 3) fun j hj ↦ by
      cases j using Fin.cases with
      | zero => simp at hj
      | succ k =>
        rw [e6AdmissibleRootDatum_extRoot_succ]
        fin_cases k <;> simp [euclidean_inner_eq_sum, Fin.sum_univ_six, e6SimpleRoot6D_def] at hj ⊢
    simpa [euclidean_inner_eq_sum, Fin.sum_univ_six] using h
  have hv3 : v.ofLp 3 = 0 := by
    have h := hv_white 6 (by simp)
    rw [show (6 : Fin 7) = (5 : Fin 6).succ from rfl, e6AdmissibleRootDatum_extRoot_succ] at h
    simp [euclidean_inner_eq_sum, Fin.sum_univ_six, e6SimpleRoot6D_def, hv4] at h
    linarith
  have hv2 : v.ofLp 2 = 0 := by linarith
  have hv1 : v.ofLp 1 = 0 := by
    have h := hv_white 4 (by simp)
    rw [show (4 : Fin 7) = (3 : Fin 6).succ from rfl, e6AdmissibleRootDatum_extRoot_succ] at h
    simp [euclidean_inner_eq_sum, Fin.sum_univ_six, e6SimpleRoot6D_def, hv2] at h
    linarith
  have hv0 : v.ofLp 0 = 0 := by
    have h := hv_white 1 (by simp)
    rw [show (1 : Fin 7) = (0 : Fin 6).succ from rfl, e6AdmissibleRootDatum_extRoot_succ] at h
    simp [euclidean_inner_eq_sum, Fin.sum_univ_six, e6SimpleRoot6D_def,
      hv1, hv2, hv3, hv4, hv5] at h
    linarith
  ext i
  fin_cases i <;> simp [hv0, hv1, hv2, hv3, hv4, hv5]

/-- **Erratum 14 (`\label{eq:ome_0}`, L307):** the printed imaginary factor `i` in
`(d p⁰ ∧ i d q⁰) - (d p¹ ∧ d q¹)` makes `ω^ℂ` evaluate to `i` on the real rank-1 basis pair
`((0, e₀), (0, 0))`, `((e₀, 0), (0, 0))`, whereas `complexTodaSymplecticForm 1` evaluates to `1`.
-/
theorem erratum_ome0_spurious_imaginary_factor :
    let printedOme0 (u v : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) : ℂ :=
      Complex.I * ((inner ℝ u.1.2 v.1.1 - inner ℝ v.1.2 u.1.1 : ℝ) : ℂ) -
        ((inner ℝ u.2.2 v.2.1 - inner ℝ v.2.2 u.2.1 : ℝ) : ℂ)
    let u : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      ((0, stdBasisVec 1 0), (0, 0))
    let v : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ×
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      ((stdBasisVec 1 0, 0), (0, 0))
    printedOme0 u v = Complex.I ∧ (printedOme0 u v).im ≠ 0 ∧
      complexTodaSymplecticForm 1 u v = 1 ∧
      printedOme0 u v ≠ ((complexTodaSymplecticForm 1 u v : ℝ) : ℂ) := by
  intro printedOme0 u v
  simp [printedOme0, u, v, Complex.ext_iff]

/-- **Erratum 15 (`\label{eq:laE6}`, `\label{eq:laG2}`, L1163--1164, L1347--1348):**
both displays interchange `B_g` and `W_g` relative to Figures 1 and 5, Section 3
(`e6BipartitePartition`, `g2BipartitePartition`), and the Coxeter-plane rays (`e6_rayReal_iff`,
`g2_rayReal_iff`): in `E₆⁽¹⁾`, `{α₁, α₄, α₆}` are white (`l₁`) and `{α₂, α₃, α₅}` are black
(`l₀`); in `G₂⁽¹⁾`, `α₁` is white (`l₁`) and `α₂` is black (`l₀`). -/
theorem erratum_e6_g2_label_swap :
    ((∀ k ∈ ({0, 3, 5} : Finset (Fin 6)), e6BipartitePartition.isWhite k.succ = true ∧
      ¬isRayRealRoot 12 0 (realPairing e6CoxeterPlaneVector) (e6SimpleRoot6D k) ∧
      isRayRealRoot 12 1 (realPairing e6CoxeterPlaneVector) (e6SimpleRoot6D k)) ∧
     (∀ k ∈ ({1, 2, 4} : Finset (Fin 6)), e6BipartitePartition.isWhite k.succ = false ∧
      ¬isRayRealRoot 12 1 (realPairing e6CoxeterPlaneVector) (-e6SimpleRoot6D k) ∧
      isRayRealRoot 12 0 (realPairing e6CoxeterPlaneVector) (e6SimpleRoot6D k))) ∧
    (g2BipartitePartition.isWhite 1 = true ∧
      ¬isRayRealRoot 6 0 (realPairing g2CoxeterPlaneVector) (g2SimpleRoot2D 0) ∧
      isRayRealRoot 6 1 (realPairing g2CoxeterPlaneVector) (g2SimpleRoot2D 0)) ∧
    (g2BipartitePartition.isWhite 2 = false ∧
      ¬isRayRealRoot 6 1 (realPairing g2CoxeterPlaneVector) (-g2SimpleRoot2D 1) ∧
      isRayRealRoot 6 0 (realPairing g2CoxeterPlaneVector) (g2SimpleRoot2D 1)) := by
  refine ⟨⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, ?_, ?_⟩
  · have hw : e6BipartitePartition.isWhite k.succ = true := by
      fin_cases k <;> simp at hk ⊢
    have hray := e6_rayReal_iff k
    exact ⟨hw, fun h0 ↦ Bool.false_ne_true ((hray.1.mp h0).symm.trans hw), hray.2.1.mpr hw⟩
  · have hb : e6BipartitePartition.isWhite k.succ = false := by
      fin_cases k <;> simp at hk ⊢
    have hray := e6_rayReal_iff k
    exact ⟨hb, fun h1 ↦ Bool.false_ne_true (hb.symm.trans (hray.2.2.mp h1)), hray.1.mpr hb⟩
  · have hray := g2_rayReal_iff 0
    refine ⟨by simp, fun h0 ↦ ?_, hray.2.1.mpr (by simp)⟩
    have hf := hray.1.mp h0
    simp at hf
  · have hray := g2_rayReal_iff 1
    refine ⟨by simp, fun h1 ↦ ?_, hray.1.mpr (by simp)⟩
    have ht := hray.2.2.mp h1
    simp at ht

end Papers.arxiv_2205_03844
