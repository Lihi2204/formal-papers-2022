module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v3),
   https://arxiv.org/abs/2205.03425v3, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.ScarBipartition
public import Papers.arxiv_2205_03425.ManyBodyScars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Entanglement Entropy of Integrable Excited Scar States

Formalization of Section V.B (`\label{sec:entropy}`, lines 492–523) of Zhang and Mussardo
(`arXiv:2205.03425v3`) under standard Lean axioms:

- Exact bipartite Schmidt decomposition `normScarState_schmidt` of normalized scar states
  `normScarState`.
- Exact direct-sum factorization of the half-chain reduced density matrix
  (`bipartiteReducedDensity_normScarState`) into copies of the XXZ reduced density blocks
  `xxzReducedBlock` with sector probabilities `xxzSectorProb`.
- Exact entropy factorization theorem (`vonNeumannEntropy_normScarState_eq`):
  $$S_A = S_A^{\mathrm{XXZ}} + \log(2l - n)! - \sum_{n_A} p_A^{\mathrm{XXZ}}(n_A)
    \bigl(\log(l - n_A)! + \log(l - (n - n_A))!\bigr).$$
- Exact non-asymptotic bounds $S_A^{\mathrm{XXZ}} \le S_A \le S_A^{\mathrm{XXZ}} + (2l - n)\log 2$
  (`vonNeumannEntropy_normScarState_ge`, `vonNeumannEntropy_normScarState_le`), Stirling
  asymptotic error decay (`abs_normScarState_entropy_diff_sub_stirling_le`,
  `tendsto_normScarState_entropy_diff_sub_stirling_div`), and explicit specialization to the
  $\Delta = 0$ Bethe scar eigenstates (`freeBetheState_entanglement_bounds`).

## Main declarations

- **Normalized scar state and XXZ reduced density**: `normScarState`, `normScarState_def`,
  `sum_norm_sq_ne_zero_of_ne_zero`, `norm_normScarState`, `normScarState_schmidt`,
  `xxzReducedBlock`, `xxzReducedBlock_def`, `xxzReducedBlock_of_mem`, `xxzReducedDensity`,
  `xxzReducedDensity_def`, `xxzSectorProb`, `xxzSectorProb_def`, `posSemidef_xxzReducedBlock`,
  `isHermitian_xxzReducedBlock`, `xxzSectorProb_nonneg`, `sum_xxzSectorProb_eq_one`,
  `isDensityMatrix_xxzReducedDensity`.
- **Factorization, bounds, Stirling estimate, and Bethe specialization**:
  `bipartiteReducedDensity_normScarState`, `vonNeumannEntropy_normScarState_eq`,
  `vonNeumannEntropy_normScarState_ge`, `vonNeumannEntropy_normScarState_le`,
  `abs_normScarState_entropy_diff_sub_stirling_le`,
  `tendsto_normScarState_entropy_diff_sub_stirling_div`,
  `freeBetheState_entanglement_bounds`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v3`), Section V.B
  (`\label{sec:entropy}`, lines 492–523).

## Formalization notes

None in this module (see `Papers/arxiv_2205_03425/SlaterEntropy.lean` for Section V.A).
-/

public section

namespace Papers.arxiv_2205_03425

open Filter Topology
open scoped ComplexOrder Matrix
open scoped Papers.arxiv_2205_03425

/-! ### 1. Normalized Scar State, XXZ Reduced Density Blocks, and Sector Probabilities -/

/-- Normalized integrable excited scar state $|v\rangle / \|v\|$ on `2 * l` sites
(`\eqref{eq:eigstate}`). -/
noncomputable def normScarState (l N n : ℕ) (colors : Fin ((2 * l - n) + 1) ↪ Fin N)
    (w : SiteConfig (2 * l) n → ℂ) : SpinChainSpace (2 * l) N :=
  ((((Nat.factorial (2 * l - n) : ℝ) * ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2)⁻¹.sqrt : ℝ) : ℂ) •
    scarState colors w

/-- Defining formula for `normScarState`. -/
theorem normScarState_def (l N n : ℕ) (colors : Fin ((2 * l - n) + 1) ↪ Fin N)
    (w : SiteConfig (2 * l) n → ℂ) :
    normScarState l N n colors w =
      ((((Nat.factorial (2 * l - n) : ℝ) *
          ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2)⁻¹.sqrt : ℝ) : ℂ) •
        scarState colors w := by
  rfl

/-- `∑ I, ‖w I‖ ^ 2 ≠ 0` whenever `w ≠ 0`. -/
theorem sum_norm_sq_ne_zero_of_ne_zero {L n : ℕ} {w : SiteConfig L n → ℂ} (hw : w ≠ 0) :
    ∑ I : SiteConfig L n, ‖w I‖ ^ 2 ≠ 0 := by
  intro h0
  apply hw; ext I
  have hle : ‖w I‖ ^ 2 ≤ ∑ J : SiteConfig L n, ‖w J‖ ^ 2 :=
    Finset.single_le_sum (f := fun J : SiteConfig L n ↦ ‖w J‖ ^ 2)
      (fun J _ ↦ sq_nonneg ‖w J‖) (Finset.mem_univ I)
  have hsq : ‖w I‖ ^ 2 = 0 := le_antisymm (h0 ▸ hle) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- `normScarState` has unit norm whenever `∑ I, ‖w I‖ ^ 2 ≠ 0`. -/
theorem norm_normScarState (l N n : ℕ) (colors : Fin ((2 * l - n) + 1) ↪ Fin N)
    {w : SiteConfig (2 * l) n → ℂ} (hw : ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 ≠ 0) :
    ‖normScarState l N n colors w‖ = 1 := by
  rw [normScarState_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← sq_eq_sq₀ (by positivity) zero_le_one, mul_pow, Real.sq_sqrt (by positivity),
    normSq_scarState, one_pow]
  exact inv_mul_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hw)

/-- Exact bipartite Schmidt expansion of `normScarState` across the middle cut (Section V.B,
lines 496–500). -/
theorem normScarState_schmidt (l N n : ℕ) (colors : Fin ((2 * l - n) + 1) ↪ Fin N)
    (w : SiteConfig (2 * l) n → ℂ) :
    normScarState l N n colors w =
      ∑ nA : validLeftCountSet l n,
        ∑ C : Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n))),
          ∑ IA : SiteConfig l nA.1, ∑ IB : SiteConfig l (n - nA.1),
            (w (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB) *
              ((((∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2)⁻¹.sqrt : ℝ) : ℂ) *
                (-1 : ℂ) ^ ((n - nA.1) * l) *
                ((Equiv.Perm.sign (bgSplitPerm l n nA.1 nA.2 C) : ℤ) : ℂ) *
                (((Nat.choose (2 * l - n) (l - nA.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ))) •
              bipartiteKet l N (leftScarKet l N n colors nA C IA)
                (rightScarKet l N n colors nA C IB) := by
  let normW : ℝ := ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2
  rw [normScarState_def, scarState_def, Finset.smul_sum]
  rw [Fintype.sum_equiv (siteConfigSplitEquiv l n) _
    (fun p ↦ ((((Nat.factorial (2 * l - n) : ℝ) * normW)⁻¹.sqrt : ℝ) : ℂ) •
      (w ((siteConfigSplitEquiv l n).symm p) •
        scarBasisKet colors ((siteConfigSplitEquiv l n).symm p)))
    (fun I ↦ by simp [normW])]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun nA _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp_rw [siteConfigSplitEquiv_symm_apply]
  have hterm : ∀ IA : SiteConfig l nA.1, ∀ IB : SiteConfig l (n - nA.1),
      ((((Nat.factorial (2 * l - n) : ℝ) * normW)⁻¹.sqrt : ℝ) : ℂ) •
        (w (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB) •
          scarBasisKet colors (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB)) =
      ∑ C : Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n))),
        (w (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB) *
          ((((normW)⁻¹.sqrt : ℝ) : ℂ) * (-1 : ℂ) ^ ((n - nA.1) * l) *
            ((Equiv.Perm.sign (bgSplitPerm l n nA.1 nA.2 C) : ℤ) : ℂ) *
            (((Nat.choose (2 * l - n) (l - nA.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ))) •
          bipartiteKet l N (leftScarKet l N n colors nA C IA)
            (rightScarKet l N n colors nA C IB) := by
    intro IA IB
    have hsq : (((Nat.factorial (2 * l - n) : ℝ) * normW)⁻¹.sqrt : ℝ) =
        normW⁻¹.sqrt * (Nat.factorial (2 * l - n) : ℝ)⁻¹.sqrt := by
      rw [mul_inv, mul_comm, Real.sqrt_mul (by positivity)]
    have hsm : ((((Nat.factorial (2 * l - n) : ℝ) * normW)⁻¹.sqrt : ℝ) : ℂ) •
          (w (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB) •
            scarBasisKet colors
              (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB)) =
        (w (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB) *
            ((normW⁻¹.sqrt : ℝ) : ℂ)) •
          ((((Nat.factorial (2 * l - n) : ℝ)⁻¹.sqrt : ℝ) : ℂ) •
            scarBasisKet colors
              (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB)) := by
      rw [hsq, Complex.ofReal_mul, smul_smul, smul_smul]
      congr 1; ring
    rw [hsm, scarBasisKet_joinSiteConfig, Finset.smul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    rw [smul_smul]
    congr 1; ring
  calc ∑ IA : SiteConfig l nA.1, ∑ IB : SiteConfig l (n - nA.1),
        ((((Nat.factorial (2 * l - n) : ℝ) * normW)⁻¹.sqrt : ℝ) : ℂ) •
          (w (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB) •
            scarBasisKet colors
              (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB))
      = ∑ IA : SiteConfig l nA.1, ∑ IB : SiteConfig l (n - nA.1),
          ∑ C : Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n))),
            (w (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB) *
              ((((normW)⁻¹.sqrt : ℝ) : ℂ) * (-1 : ℂ) ^ ((n - nA.1) * l) *
                ((Equiv.Perm.sign (bgSplitPerm l n nA.1 nA.2 C) : ℤ) : ℂ) *
                (((Nat.choose (2 * l - n) (l - nA.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ))) •
              bipartiteKet l N (leftScarKet l N n colors nA C IA)
                (rightScarKet l N n colors nA C IB) :=
        Finset.sum_congr rfl fun IA _ ↦ Finset.sum_congr rfl fun IB _ ↦ hterm IA IB
    _ = ∑ IA, ∑ C, ∑ IB, _ :=
        Finset.sum_congr rfl fun IA _ ↦ Finset.sum_comm
    _ = ∑ C, ∑ IA, ∑ IB, _ := Finset.sum_comm

/-- XXZ half-chain reduced density block $\rho_A^{\mathrm{XXZ}}(n_A)$ with `nA` particles in the
left subsystem (`validLeftCountSet l n`) and `0` outside (`\eqref{eq:eigstate}`, Section V.B). -/
noncomputable def xxzReducedBlock (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) (nA : ℕ) :
    Matrix (SiteConfig l nA) (SiteConfig l nA) ℂ :=
  if hn : nA ∈ validLeftCountSet l n then
    (∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2)⁻¹ •
      Matrix.of fun IA IA' ↦
        ∑ IB : SiteConfig l (n - nA),
          w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA IB) *
            star (w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA' IB))
  else 0

/-- Defining formula for `xxzReducedBlock`. -/
theorem xxzReducedBlock_def (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) (nA : ℕ) :
    xxzReducedBlock l n w nA =
      if hn : nA ∈ validLeftCountSet l n then
        (∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2)⁻¹ •
          Matrix.of fun IA IA' ↦
            ∑ IB : SiteConfig l (n - nA),
              w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA IB) *
                star (w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA' IB))
      else 0 := by
  rfl

/-- Formula for `xxzReducedBlock` on valid sectors `hn : nA ∈ validLeftCountSet l n`. -/
theorem xxzReducedBlock_of_mem (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) {nA : ℕ}
    (hn : nA ∈ validLeftCountSet l n) :
    xxzReducedBlock l n w nA =
      (∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2)⁻¹ •
        Matrix.of fun IA IA' ↦
          ∑ IB : SiteConfig l (n - nA),
            w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA IB) *
              star (w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA' IB)) := by
  simp [xxzReducedBlock_def, hn]

/-- Total block-diagonal XXZ half-chain reduced density matrix $\rho_A^{\mathrm{XXZ}}$ across all
particle-number sectors `nA ∈ validLeftCountSet l n`. -/
noncomputable def xxzReducedDensity (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) :
    Matrix (Σ nA : validLeftCountSet l n, SiteConfig l nA.1)
      (Σ nA : validLeftCountSet l n, SiteConfig l nA.1) ℂ :=
  Matrix.blockDiagonal' fun nA : validLeftCountSet l n ↦ xxzReducedBlock l n w nA.1

/-- Defining block-diagonal formula for `xxzReducedDensity`. -/
theorem xxzReducedDensity_def (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) :
    xxzReducedDensity l n w =
      Matrix.blockDiagonal' fun nA : validLeftCountSet l n ↦ xxzReducedBlock l n w nA.1 := by
  rfl

/-- XXZ sector weight $p_A^{\mathrm{XXZ}}(n_A) = \mathrm{tr}_A \rho_A^{\mathrm{XXZ}}(n_A)$. -/
noncomputable def xxzSectorProb (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) (nA : ℕ) : ℝ :=
  (xxzReducedBlock l n w nA).trace.re

/-- Defining trace formula for `xxzSectorProb`. -/
theorem xxzSectorProb_def (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) (nA : ℕ) :
    xxzSectorProb l n w nA = (xxzReducedBlock l n w nA).trace.re := by
  rfl

/-- Every XXZ reduced density block `xxzReducedBlock l n w nA` is positive semidefinite. -/
theorem posSemidef_xxzReducedBlock (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) (nA : ℕ) :
    (xxzReducedBlock l n w nA).PosSemidef := by
  classical
  rw [xxzReducedBlock_def]
  split_ifs with hn
  · let M : Matrix (SiteConfig l nA) (SiteConfig l (n - nA)) ℂ :=
      Matrix.of fun IA IB ↦ w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA IB)
    have hMM : (Matrix.of fun IA IA' ↦ ∑ IB : SiteConfig l (n - nA),
        w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA IB) *
          star (w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA' IB))) = M * Mᴴ := by
      ext IA IA'
      simp [M, Matrix.mul_apply]
    rw [hMM]
    have hpsd : (M * Mᴴ).PosSemidef := by
      simpa only [Matrix.mul_one] using Matrix.PosSemidef.one.mul_mul_conjTranspose_same M
    exact hpsd.smul (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  · exact Matrix.PosSemidef.zero

/-- Every XXZ reduced density block `xxzReducedBlock l n w nA` is Hermitian. -/
theorem isHermitian_xxzReducedBlock (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) (nA : ℕ) :
    (xxzReducedBlock l n w nA).IsHermitian :=
  (posSemidef_xxzReducedBlock l n w nA).1

private lemma trace_xxzReducedBlock_of_mem {l n : ℕ} (w : SiteConfig (2 * l) n → ℂ)
    {nA : ℕ} (hn : nA ∈ validLeftCountSet l n) :
    (xxzReducedBlock l n w nA).trace =
      ((((∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2)⁻¹ *
        ∑ IA : SiteConfig l nA, ∑ IB : SiteConfig l (n - nA),
          ‖w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA IB)‖ ^ 2 : ℝ) : ℂ)) := by
  rw [xxzReducedBlock_of_mem l n w hn, Matrix.trace]
  change ∑ IA : SiteConfig l nA,
    ((∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2)⁻¹ •
      Matrix.of fun IA₁ IA₂ ↦ ∑ IB : SiteConfig l (n - nA),
        w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA₁ IB) *
          star (w (joinSiteConfig (mem_validLeftCountSet_iff.mp hn).2.1 IA₂ IB))) IA IA = _
  simp only [Matrix.smul_apply, Matrix.of_apply, Complex.real_smul, ← Finset.mul_sum]
  rw [Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum,
    Complex.ofReal_pow]

/-- Sector probabilities $p_A^{\mathrm{XXZ}}(n_A)$ are nonnegative. -/
theorem xxzSectorProb_nonneg (l n : ℕ) (w : SiteConfig (2 * l) n → ℂ) (nA : ℕ) :
    0 ≤ xxzSectorProb l n w nA := by
  rw [xxzSectorProb_def]
  by_cases hn : nA ∈ validLeftCountSet l n
  · rw [trace_xxzReducedBlock_of_mem w hn, Complex.ofReal_re]
    positivity
  · simp [xxzReducedBlock_def, hn]

/-- The XXZ sector probabilities sum to `1` across `validLeftCountSet l n` whenever
`∑ I, ‖w I‖ ^ 2 ≠ 0`. -/
theorem sum_xxzSectorProb_eq_one (l n : ℕ) {w : SiteConfig (2 * l) n → ℂ}
    (hw : ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 ≠ 0) :
    ∑ nA ∈ validLeftCountSet l n, xxzSectorProb l n w nA = 1 := by
  have hterm : ∀ nA : validLeftCountSet l n,
      xxzSectorProb l n w nA.1 =
        (∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2)⁻¹ *
          ∑ IA : SiteConfig l nA.1, ∑ IB : SiteConfig l (n - nA.1),
            ‖w (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB)‖ ^ 2 := by
    intro nA
    rw [xxzSectorProb_def, trace_xxzReducedBlock_of_mem w nA.2, Complex.ofReal_re]
  rw [← Finset.sum_coe_sort (validLeftCountSet l n)]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsplit : (∑ nA : validLeftCountSet l n, ∑ IA : SiteConfig l nA.1,
      ∑ IB : SiteConfig l (n - nA.1),
        ‖w (joinSiteConfig (mem_validLeftCountSet_iff.mp nA.2).2.1 IA IB)‖ ^ 2) =
      ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 := by
    symm
    rw [Fintype.sum_equiv (siteConfigSplitEquiv l n) _
      (fun p ↦ ‖w ((siteConfigSplitEquiv l n).symm p)‖ ^ 2) (fun _ ↦ by simp)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun nA _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp only [siteConfigSplitEquiv_symm_apply]
  rw [hsplit, inv_mul_cancel₀ hw]

/-- Whenever `∑ I, ‖w I‖ ^ 2 ≠ 0`, `xxzReducedDensity l n w` is a density matrix. -/
theorem isDensityMatrix_xxzReducedDensity (l n : ℕ) {w : SiteConfig (2 * l) n → ℂ}
    (hw : ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 ≠ 0) :
    (xxzReducedDensity l n w).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff, xxzReducedDensity_def]
  refine ⟨posSemidef_blockDiagonal' fun nA ↦ posSemidef_xxzReducedBlock l n w nA.1, ?_⟩
  rw [trace_blockDiagonal']
  have htr : ∀ nA : validLeftCountSet l n,
      (xxzReducedBlock l n w nA.1).trace = ((xxzSectorProb l n w nA.1 : ℝ) : ℂ) := fun nA ↦ by
    rw [trace_xxzReducedBlock_of_mem w nA.2, xxzSectorProb_def,
      trace_xxzReducedBlock_of_mem w nA.2, Complex.ofReal_re]
  simp_rw [htr, ← Complex.ofReal_sum, Finset.sum_coe_sort (validLeftCountSet l n),
    sum_xxzSectorProb_eq_one l n hw, Complex.ofReal_one]

/-! ### 2. Direct-Sum Reduced Density Factorization, Entropy Formula, Bounds & Stirling Limit -/

/-- Direct-sum reduced density matrix factorization for the integrable scar state (Section V.B,
line 506): $\rho_A$ is isometrically conjugate to $\bigoplus_{n_A, C}
\frac{(l - n_A)!(l - n + n_A)!}{(2l - n)!}\, \rho_A^{\mathrm{XXZ}}(n_A)$. -/
theorem bipartiteReducedDensity_normScarState (l N n : ℕ)
    (colors : Fin ((2 * l - n) + 1) ↪ Fin N) (w : SiteConfig (2 * l) n → ℂ) :
    let σ := Σ nA : validLeftCountSet l n,
      Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))
    let W : Matrix (Fin l → Fin N) (Σ s : σ, SiteConfig l s.1.1) ℂ :=
      Matrix.of fun cA p ↦ leftScarKet l N n colors p.1.1 p.1.2 p.2 cA
    let B : ∀ s : σ, Matrix (SiteConfig l s.1.1) (SiteConfig l s.1.1) ℂ := fun s ↦
      ((((l - s.1.1).factorial * (l - (n - s.1.1)).factorial : ℕ) : ℝ) /
        ((2 * l - n).factorial : ℝ)) • xxzReducedBlock l n w s.1.1
    Wᴴ * W = 1 ∧
      bipartiteReducedDensity l N (normScarState l N n colors w) =
        W * Matrix.blockDiagonal' B * Wᴴ := by
  intro σ W B
  let normW : ℝ := ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2
  let α : σ → Type := fun s ↦ SiteConfig l s.1.1
  let β : σ → Type := fun s ↦ SiteConfig l (n - s.1.1)
  let u : ∀ s : σ, α s → SpinChainSpace l N := fun s IA ↦ leftScarKet l N n colors s.1 s.2 IA
  let v : ∀ s : σ, β s → SpinChainSpace l N := fun s IB ↦ rightScarKet l N n colors s.1 s.2 IB
  let A : ∀ s : σ, α s → β s → ℂ := fun s IA IB ↦
    w (joinSiteConfig (mem_validLeftCountSet_iff.mp s.1.2).2.1 IA IB) *
      ((((normW)⁻¹.sqrt : ℝ) : ℂ) * (-1 : ℂ) ^ ((n - s.1.1) * l) *
        ((Equiv.Perm.sign (bgSplitPerm l n s.1.1 s.1.2 s.2) : ℤ) : ℂ) *
        (((Nat.choose (2 * l - n) (l - s.1.1) : ℝ)⁻¹.sqrt : ℝ) : ℂ))
  have hψ : normScarState l N n colors w =
      ∑ s : σ, ∑ IA : α s, ∑ IB : β s, A s IA IB • bipartiteKet l N (u s IA) (v s IB) := by
    rw [normScarState_schmidt, Fintype.sum_sigma]
  obtain ⟨hW, hred⟩ := bipartiteReducedDensity_eq_conj_blockDiagonal' u v
    (orthonormal_leftScarKet l N n colors) (orthonormal_rightScarKet l N n colors) A hψ
  have hblk : (fun s : σ ↦ Matrix.of fun i i' ↦ ∑ j, A s i j * star (A s i' j)) = B := by
    funext s
    rcases s with ⟨⟨nA, hnA⟩, C⟩
    have hchoose_inv : ((Nat.choose (2 * l - n) (l - nA) : ℝ)⁻¹ : ℝ) =
        (((l - nA).factorial * (l - (n - nA)).factorial : ℕ) : ℝ) /
          ((2 * l - n).factorial : ℝ) := by
      have hle : l - nA ≤ 2 * l - n := by have := mem_validLeftCountSet_iff.mp hnA; omega
      have hfac := Nat.choose_mul_factorial_mul_factorial hle
      rw [show (2 * l - n) - (l - nA) = l - (n - nA) by
        have := mem_validLeftCountSet_iff.mp hnA; omega] at hfac
      have hfacR : ((Nat.choose (2 * l - n) (l - nA) : ℝ) *
          (((l - nA).factorial * (l - (n - nA)).factorial : ℕ) : ℝ)) =
          ((2 * l - n).factorial : ℝ) := by
        have hnat : (2 * l - n).choose (l - nA) *
            ((l - nA).factorial * (l - (n - nA)).factorial) = (2 * l - n).factorial := by
          linarith [hfac]
        exact_mod_cast hnat
      have hch_ne : (Nat.choose (2 * l - n) (l - nA) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
      have hden_ne : ((2 * l - n).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hch_ne, hden_ne]
      exact hfacR.symm
    ext IA IA'
    simp only [B, Matrix.of_apply, Matrix.smul_apply, xxzReducedBlock_of_mem l n w hnA,
      Complex.real_smul]
    rw [← hchoose_inv]
    have hterm : ∀ IB : β ⟨⟨nA, hnA⟩, C⟩,
        A ⟨⟨nA, hnA⟩, C⟩ IA IB * star (A ⟨⟨nA, hnA⟩, C⟩ IA' IB) =
          (((Nat.choose (2 * l - n) (l - nA) : ℝ)⁻¹ * normW⁻¹ : ℝ) : ℂ) *
            (w (joinSiteConfig (mem_validLeftCountSet_iff.mp hnA).2.1 IA IB) *
              star (w (joinSiteConfig (mem_validLeftCountSet_iff.mp hnA).2.1 IA' IB))) := by
      intro IB
      dsimp only [A]
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, map_intCast, map_pow, map_neg,
        map_one]
      have hneg : (-1 : ℂ) ^ ((n - nA) * l) * (-1 : ℂ) ^ ((n - nA) * l) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hsgn : ((Equiv.Perm.sign (bgSplitPerm l n nA hnA C) : ℤ) : ℂ) *
          ((Equiv.Perm.sign (bgSplitPerm l n nA hnA C) : ℤ) : ℂ) = 1 :=
        cast_sign_mul_self _
      have hsq1 : (((normW⁻¹.sqrt : ℝ) : ℂ) * ((normW⁻¹.sqrt : ℝ) : ℂ)) =
          ((normW⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      have hsq2 : ((((Nat.choose (2 * l - n) (l - nA) : ℝ)⁻¹.sqrt : ℝ) : ℂ) *
          (((Nat.choose (2 * l - n) (l - nA) : ℝ)⁻¹.sqrt : ℝ) : ℂ)) =
          (((Nat.choose (2 * l - n) (l - nA) : ℝ)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      trans (((((Nat.choose (2 * l - n) (l - nA) : ℝ)⁻¹.sqrt : ℝ) : ℂ) *
              (((Nat.choose (2 * l - n) (l - nA) : ℝ)⁻¹.sqrt : ℝ) : ℂ)) *
            (((normW⁻¹.sqrt : ℝ) : ℂ) * ((normW⁻¹.sqrt : ℝ) : ℂ)) *
            ((-1 : ℂ) ^ ((n - nA) * l) * (-1 : ℂ) ^ ((n - nA) * l)) *
            (((Equiv.Perm.sign (bgSplitPerm l n nA hnA C) : ℤ) : ℂ) *
              ((Equiv.Perm.sign (bgSplitPerm l n nA hnA C) : ℤ) : ℂ))) *
          (w (joinSiteConfig (mem_validLeftCountSet_iff.mp hnA).2.1 IA IB) *
            starRingEnd ℂ
              (w (joinSiteConfig (mem_validLeftCountSet_iff.mp hnA).2.1 IA' IB)))
      · ring
      · rw [hsq2, hsq1, hneg, hsgn, mul_one, mul_one, Complex.ofReal_mul]
    simp_rw [hterm, ← Finset.mul_sum, Complex.ofReal_mul, mul_assoc]
    rfl
  exact ⟨hW, hred.trans (by rw [hblk])⟩

/-- Exact entanglement entropy factorization theorem for integrable scar states (Section V.B,
line 516): $S_A = S_A^{\mathrm{XXZ}} + \log(2l - n)! - \sum_{n_A} p_A^{\mathrm{XXZ}}(n_A)
(\log(l - n_A)! + \log(l - (n - n_A))!)$. -/
theorem vonNeumannEntropy_normScarState_eq (l N n : ℕ)
    (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {w : SiteConfig (2 * l) n → ℂ}
    (hw : ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 ≠ 0) :
    (bipartiteReducedDensity l N (normScarState l N n colors w)).vonNeumannEntropy =
      (xxzReducedDensity l n w).vonNeumannEntropy +
        Real.log ((2 * l - n).factorial : ℝ) -
        ∑ nA ∈ validLeftCountSet l n,
          xxzSectorProb l n w nA *
            (Real.log ((l - nA).factorial : ℝ) + Real.log ((l - (n - nA)).factorial : ℝ)) := by
  obtain ⟨hW, hred⟩ := bipartiteReducedDensity_normScarState l N n colors w
  let cBlock : ℕ → ℝ := fun nA ↦
    (((l - nA).factorial * (l - (n - nA)).factorial : ℕ) : ℝ) / ((2 * l - n).factorial : ℝ)
  have hB_herm : ∀ s : (Σ nA : validLeftCountSet l n,
      Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))),
      (cBlock s.1.1 • xxzReducedBlock l n w s.1.1).IsHermitian := fun s ↦
    ((posSemidef_xxzReducedBlock l n w s.1.1).smul (by positivity)).1
  rw [hred, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
    vonNeumannEntropy_blockDiagonal' _ hB_herm, Fintype.sum_sigma]
  have hsector : ∀ nA : validLeftCountSet l n,
      (∑ _C : Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n))),
        (cBlock nA.1 • xxzReducedBlock l n w nA.1).vonNeumannEntropy) =
      (xxzReducedBlock l n w nA.1).vonNeumannEntropy +
        xxzSectorProb l n w nA.1 *
          (Real.log ((2 * l - n).factorial : ℝ) -
            (Real.log ((l - nA.1).factorial : ℝ) +
              Real.log ((l - (n - nA.1)).factorial : ℝ))) := by
    intro nA
    have hle : l - nA.1 ≤ 2 * l - n := by have := mem_validLeftCountSet_iff.mp nA.2; omega
    have hcard : Fintype.card
        (Finset.powersetCard (l - nA.1) (Finset.univ : Finset (Fin (2 * l - n)))) =
        (2 * l - n).choose (l - nA.1) := by
      rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hfac := Nat.choose_mul_factorial_mul_factorial hle
    rw [show (2 * l - n) - (l - nA.1) = l - (n - nA.1) by
      have := mem_validLeftCountSet_iff.mp nA.2; omega] at hfac
    have hprod_one : ((2 * l - n).choose (l - nA.1) : ℝ) * cBlock nA.1 = 1 := by
      have hfacR : ((2 * l - n).choose (l - nA.1) : ℝ) *
          (((l - nA.1).factorial * (l - (n - nA.1)).factorial : ℕ) : ℝ) =
          ((2 * l - n).factorial : ℝ) := by
        have hnat : (2 * l - n).choose (l - nA.1) *
            ((l - nA.1).factorial * (l - (n - nA.1)).factorial) = (2 * l - n).factorial := by
          linarith [hfac]
        exact_mod_cast hnat
      have hden : ((2 * l - n).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp only [cBlock]
      field_simp [hden]
      exact hfacR
    have hlog_c : -Real.log (cBlock nA.1) =
        Real.log ((2 * l - n).factorial : ℝ) -
          (Real.log ((l - nA.1).factorial : ℝ) +
            Real.log ((l - (n - nA.1)).factorial : ℝ)) := by
      have hnum : (((l - nA.1).factorial * (l - (n - nA.1)).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      have hden : ((2 * l - n).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      dsimp only [cBlock]
      rw [Real.log_div hnum hden, Nat.cast_mul, Real.log_mul
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
      ring
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      (isHermitian_xxzReducedBlock l n w nA.1).vonNeumannEntropy_smul (cBlock nA.1),
      RCLike.re_to_complex]
    change _ * (cBlock nA.1 * (xxzReducedBlock l n w nA.1).vonNeumannEntropy +
      Real.negMulLog (cBlock nA.1) * xxzSectorProb l n w nA.1) = _
    rw [Real.negMulLog_def]
    calc ((2 * l - n).choose (l - nA.1) : ℝ) *
          (cBlock nA.1 * (xxzReducedBlock l n w nA.1).vonNeumannEntropy +
            -(cBlock nA.1) * Real.log (cBlock nA.1) * xxzSectorProb l n w nA.1)
        = (((2 * l - n).choose (l - nA.1) : ℝ) * cBlock nA.1) *
            (xxzReducedBlock l n w nA.1).vonNeumannEntropy +
          (((2 * l - n).choose (l - nA.1) : ℝ) * cBlock nA.1) *
            (xxzSectorProb l n w nA.1 * -Real.log (cBlock nA.1)) := by ring
      _ = _ := by rw [hprod_one, one_mul, one_mul, hlog_c]
  simp_rw [hsector, Finset.sum_add_distrib,
    Finset.sum_coe_sort (validLeftCountSet l n)
      (fun x ↦ (xxzReducedBlock l n w x).vonNeumannEntropy),
    Finset.sum_coe_sort (validLeftCountSet l n) (fun x ↦ xxzSectorProb l n w x *
      (Real.log ((2 * l - n).factorial : ℝ) -
        (Real.log ((l - x).factorial : ℝ) + Real.log ((l - (n - x)).factorial : ℝ))))]
  rw [xxzReducedDensity_def, vonNeumannEntropy_blockDiagonal' _
    (fun nA ↦ isHermitian_xxzReducedBlock l n w nA.1)]
  simp_rw [Finset.sum_coe_sort (validLeftCountSet l n)
    (fun x ↦ (xxzReducedBlock l n w x).vonNeumannEntropy),
    mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_xxzSectorProb_eq_one l n hw, one_mul]
  ring

private lemma choose_factorial_log_eq {l n nA : ℕ} (hn : nA ∈ validLeftCountSet l n) :
    Real.log ((2 * l - n).factorial : ℝ) -
        (Real.log ((l - nA).factorial : ℝ) + Real.log ((l - (n - nA)).factorial : ℝ)) =
      Real.log ((2 * l - n).choose (l - nA) : ℝ) := by
  have hle : l - nA ≤ 2 * l - n := by have := mem_validLeftCountSet_iff.mp hn; omega
  have hfac := Nat.choose_mul_factorial_mul_factorial hle
  rw [show (2 * l - n) - (l - nA) = l - (n - nA) by
    have := mem_validLeftCountSet_iff.mp hn; omega] at hfac
  have hfacR : ((2 * l - n).choose (l - nA) : ℝ) *
      ((l - nA).factorial : ℝ) * ((l - (n - nA)).factorial : ℝ) =
      ((2 * l - n).factorial : ℝ) := by
    have hnat : (2 * l - n).choose (l - nA) *
        (l - nA).factorial * (l - (n - nA)).factorial = (2 * l - n).factorial := by
      linarith [hfac]
    exact_mod_cast hnat
  have hch_ne : ((2 * l - n).choose (l - nA) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  have h1_ne : ((l - nA).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2_ne : ((l - (n - nA)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← hfacR, Real.log_mul (mul_ne_zero hch_ne h1_ne) h2_ne, Real.log_mul hch_ne h1_ne]
  ring

/-- Lower bound (Section V.B, line 522): $S_A^{\mathrm{XXZ}} \le S_A$. -/
theorem vonNeumannEntropy_normScarState_ge (l N n : ℕ)
    (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {w : SiteConfig (2 * l) n → ℂ}
    (hw : ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 ≠ 0) :
    (xxzReducedDensity l n w).vonNeumannEntropy ≤
      (bipartiteReducedDensity l N (normScarState l N n colors w)).vonNeumannEntropy := by
  rw [vonNeumannEntropy_normScarState_eq l N n colors hw]
  have hlog_eq : Real.log ((2 * l - n).factorial : ℝ) -
      ∑ nA ∈ validLeftCountSet l n,
        xxzSectorProb l n w nA *
          (Real.log ((l - nA).factorial : ℝ) + Real.log ((l - (n - nA)).factorial : ℝ)) =
      ∑ nA ∈ validLeftCountSet l n,
        xxzSectorProb l n w nA * Real.log ((2 * l - n).choose (l - nA) : ℝ) := by
    conv_lhs =>
      rw [← one_mul (Real.log ((2 * l - n).factorial : ℝ)),
        ← sum_xxzSectorProb_eq_one l n hw, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun nA hnA ↦ ?_
    rw [← mul_sub, choose_factorial_log_eq hnA]
  have hnonneg : 0 ≤ ∑ nA ∈ validLeftCountSet l n,
      xxzSectorProb l n w nA * Real.log ((2 * l - n).choose (l - nA) : ℝ) := by
    refine Finset.sum_nonneg fun nA hnA ↦ ?_
    have hle : l - nA ≤ 2 * l - n := by have := mem_validLeftCountSet_iff.mp hnA; omega
    have hch : (1 : ℝ) ≤ ((2 * l - n).choose (l - nA) : ℝ) := by
      exact_mod_cast Nat.choose_pos hle
    exact mul_nonneg (xxzSectorProb_nonneg l n w nA) (Real.log_nonneg hch)
  linarith

/-- Volume-law upper bound (Section V.B, line 522):
$S_A \le S_A^{\mathrm{XXZ}} + (2l - n)\log 2$. -/
theorem vonNeumannEntropy_normScarState_le (l N n : ℕ)
    (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {w : SiteConfig (2 * l) n → ℂ}
    (hw : ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 ≠ 0) :
    (bipartiteReducedDensity l N (normScarState l N n colors w)).vonNeumannEntropy ≤
      (xxzReducedDensity l n w).vonNeumannEntropy + ((2 * l - n : ℕ) : ℝ) * Real.log 2 := by
  rw [vonNeumannEntropy_normScarState_eq l N n colors hw]
  have hlog_eq : Real.log ((2 * l - n).factorial : ℝ) -
      ∑ nA ∈ validLeftCountSet l n,
        xxzSectorProb l n w nA *
          (Real.log ((l - nA).factorial : ℝ) + Real.log ((l - (n - nA)).factorial : ℝ)) =
      ∑ nA ∈ validLeftCountSet l n,
        xxzSectorProb l n w nA * Real.log ((2 * l - n).choose (l - nA) : ℝ) := by
    conv_lhs =>
      rw [← one_mul (Real.log ((2 * l - n).factorial : ℝ)),
        ← sum_xxzSectorProb_eq_one l n hw, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun nA hnA ↦ ?_
    rw [← mul_sub, choose_factorial_log_eq hnA]
  have hle_sum : (∑ nA ∈ validLeftCountSet l n,
        xxzSectorProb l n w nA * Real.log ((2 * l - n).choose (l - nA) : ℝ)) ≤
      ((2 * l - n : ℕ) : ℝ) * Real.log 2 := by
    calc (∑ nA ∈ validLeftCountSet l n,
          xxzSectorProb l n w nA * Real.log ((2 * l - n).choose (l - nA) : ℝ))
        ≤ ∑ nA ∈ validLeftCountSet l n,
            xxzSectorProb l n w nA * (((2 * l - n : ℕ) : ℝ) * Real.log 2) := by
          refine Finset.sum_le_sum fun nA hnA ↦ ?_
          have hle : l - nA ≤ 2 * l - n := by have := mem_validLeftCountSet_iff.mp hnA; omega
          have hch_le : ((2 * l - n).choose (l - nA) : ℝ) ≤ (2 : ℝ) ^ (2 * l - n) := by
            have hsum : (2 * l - n).choose (l - nA) ≤
                ∑ k ∈ Finset.range (2 * l - n + 1), (2 * l - n).choose k :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
            rw [Nat.sum_range_choose] at hsum
            exact_mod_cast hsum
          have hlog_le : Real.log ((2 * l - n).choose (l - nA) : ℝ) ≤
              ((2 * l - n : ℕ) : ℝ) * Real.log 2 :=
            (Real.log_le_log (Nat.cast_pos.mpr (Nat.choose_pos hle)) hch_le).trans_eq
              (by rw [Real.log_pow])
          exact mul_le_mul_of_nonneg_left hlog_le (xxzSectorProb_nonneg l n w nA)
      _ = ((2 * l - n : ℕ) : ℝ) * Real.log 2 := by
          rw [← Finset.sum_mul, sum_xxzSectorProb_eq_one l n hw, one_mul]
  linarith

/-- Non-asymptotic Stirling approximation error bound for $S_A - S_A^{\mathrm{XXZ}}$
(Section V.B, line 520): the absolute difference between $S_A - S_A^{\mathrm{XXZ}}$ and
$(2l-n)\log(2l-n) - \sum_{n_A} p_A^{\mathrm{XXZ}}(n_A) ((l-n_A)\log(l-n_A) +
(l-n+n_A)\log(l-n+n_A))$ is bounded by $\log(2(2l+1)) + 2$. -/
theorem abs_normScarState_entropy_diff_sub_stirling_le (l N n : ℕ)
    (colors : Fin ((2 * l - n) + 1) ↪ Fin N) {w : SiteConfig (2 * l) n → ℂ}
    (hw : ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 ≠ 0) :
    |((bipartiteReducedDensity l N (normScarState l N n colors w)).vonNeumannEntropy -
        (xxzReducedDensity l n w).vonNeumannEntropy) -
      (((2 * l - n : ℕ) : ℝ) * Real.log ((2 * l - n : ℕ) : ℝ) -
        ∑ nA ∈ validLeftCountSet l n,
          xxzSectorProb l n w nA *
            (((l - nA : ℕ) : ℝ) * Real.log ((l - nA : ℕ) : ℝ) +
              ((l - (n - nA) : ℕ) : ℝ) * Real.log ((l - (n - nA) : ℕ) : ℝ)))| ≤
      Real.log (2 * (2 * (l : ℝ) + 1)) + 2 := by
  let st : ℕ → ℝ := fun m ↦ (m : ℝ) * Real.log (m : ℝ) - (m : ℝ)
  let err : ℕ → ℝ := fun m ↦ Real.log (Nat.factorial m : ℝ) - st m
  have hexact := vonNeumannEntropy_normScarState_eq l N n colors hw
  have hsum1 := sum_xxzSectorProb_eq_one l n hw
  have hrew : ((bipartiteReducedDensity l N (normScarState l N n colors w)).vonNeumannEntropy -
        (xxzReducedDensity l n w).vonNeumannEntropy) -
      (((2 * l - n : ℕ) : ℝ) * Real.log ((2 * l - n : ℕ) : ℝ) -
        ∑ nA ∈ validLeftCountSet l n,
          xxzSectorProb l n w nA *
            (((l - nA : ℕ) : ℝ) * Real.log ((l - nA : ℕ) : ℝ) +
              ((l - (n - nA) : ℕ) : ℝ) * Real.log ((l - (n - nA) : ℕ) : ℝ))) =
      ∑ nA ∈ validLeftCountSet l n,
        xxzSectorProb l n w nA * (err (2 * l - n) - (err (l - nA) + err (l - (n - nA)))) := by
    have hsplit_lhs :
        ((bipartiteReducedDensity l N (normScarState l N n colors w)).vonNeumannEntropy -
          (xxzReducedDensity l n w).vonNeumannEntropy) =
        ∑ nA ∈ validLeftCountSet l n,
          xxzSectorProb l n w nA *
            (Real.log ((2 * l - n).factorial : ℝ) -
              (Real.log ((l - nA).factorial : ℝ) + Real.log ((l - (n - nA)).factorial : ℝ))) := by
      have h1 : Real.log ((2 * l - n).factorial : ℝ) =
          (∑ nA ∈ validLeftCountSet l n, xxzSectorProb l n w nA) *
            Real.log ((2 * l - n).factorial : ℝ) := by rw [hsum1, one_mul]
      conv_lhs =>
        rw [hexact, add_sub_assoc, add_sub_cancel_left, h1, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun nA _ ↦ by ring
    have hsplit_st : (((2 * l - n : ℕ) : ℝ) * Real.log ((2 * l - n : ℕ) : ℝ) -
          ∑ nA ∈ validLeftCountSet l n,
            xxzSectorProb l n w nA *
              (((l - nA : ℕ) : ℝ) * Real.log ((l - nA : ℕ) : ℝ) +
                ((l - (n - nA) : ℕ) : ℝ) * Real.log ((l - (n - nA) : ℕ) : ℝ))) =
        ∑ nA ∈ validLeftCountSet l n,
          xxzSectorProb l n w nA * (st (2 * l - n) - (st (l - nA) + st (l - (n - nA)))) := by
      have h1 : ((2 * l - n : ℕ) : ℝ) * Real.log ((2 * l - n : ℕ) : ℝ) =
          (∑ nA ∈ validLeftCountSet l n, xxzSectorProb l n w nA) *
            (((2 * l - n : ℕ) : ℝ) * Real.log ((2 * l - n : ℕ) : ℝ)) := by rw [hsum1, one_mul]
      conv_lhs => rw [h1, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun nA hnA ↦ ?_
      have hlin : ((2 * l - n : ℕ) : ℝ) = ((l - nA : ℕ) : ℝ) + ((l - (n - nA) : ℕ) : ℝ) := by
        have hnat : 2 * l - n = (l - nA) + (l - (n - nA)) := by
          have := mem_validLeftCountSet_iff.mp hnA; omega
        exact_mod_cast hnat
      dsimp only [st]
      rw [← mul_sub]
      congr 1
      linarith
    rw [hsplit_lhs, hsplit_st, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun nA _ ↦ ?_
    dsimp only [err]
    ring
  rw [hrew]
  have hterm_abs : ∀ nA ∈ validLeftCountSet l n,
      |xxzSectorProb l n w nA * (err (2 * l - n) - (err (l - nA) + err (l - (n - nA))))| ≤
        xxzSectorProb l n w nA * (Real.log (2 * (2 * (l : ℝ) + 1)) + 2) := by
    intro nA hnA
    rw [abs_mul, abs_of_nonneg (xxzSectorProb_nonneg l n w nA)]
    refine mul_le_mul_of_nonneg_left ?_ (xxzSectorProb_nonneg l n w nA)
    have b0 := log_factorial_sub_stirling_bounds (2 * l - n)
    have b1 := log_factorial_sub_stirling_bounds (l - nA)
    have b2 := log_factorial_sub_stirling_bounds (l - (n - nA))
    have hlog0 : Real.log (2 * (((2 * l - n : ℕ) : ℝ) + 1)) ≤
        Real.log (2 * (2 * (l : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by
        have : ((2 * l - n : ℕ) : ℝ) ≤ (2 * l : ℝ) := by exact_mod_cast Nat.sub_le (2 * l) n
        linarith)
    have hlog1 : Real.log (2 * (((l - nA : ℕ) : ℝ) + 1)) ≤
        Real.log (2 * (2 * (l : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by
        have : ((l - nA : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l nA
        linarith)
    have hlog2 : Real.log (2 * (((l - (n - nA) : ℕ) : ℝ) + 1)) ≤
        Real.log (2 * (2 * (l : ℝ) + 1)) :=
      Real.log_le_log (by positivity) (by
        have : ((l - (n - nA) : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l (n - nA)
        linarith)
    have hlog_nn : 0 ≤ Real.log (2 * (2 * (l : ℝ) + 1)) := Real.log_nonneg (by linarith)
    exact abs_le.mpr ⟨by linarith [b0.1, b1.2, b2.2], by linarith [b0.2, b1.1, b2.1]⟩
  calc |∑ nA ∈ validLeftCountSet l n,
        xxzSectorProb l n w nA * (err (2 * l - n) - (err (l - nA) + err (l - (n - nA))))|
      ≤ ∑ nA ∈ validLeftCountSet l n,
          |xxzSectorProb l n w nA * (err (2 * l - n) - (err (l - nA) + err (l - (n - nA))))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ nA ∈ validLeftCountSet l n,
          xxzSectorProb l n w nA * (Real.log (2 * (2 * (l : ℝ) + 1)) + 2) :=
        Finset.sum_le_sum hterm_abs
    _ = Real.log (2 * (2 * (l : ℝ) + 1)) + 2 := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- Thermodynamic vanishing of the per-site Stirling approximation error for
$S_A - S_A^{\mathrm{XXZ}}$ (Section V.B, line 520). -/
theorem tendsto_normScarState_entropy_diff_sub_stirling_div
    (N n : ℕ → ℕ)
    (colors : ∀ l, Fin ((2 * l - n l) + 1) ↪ Fin (N l))
    (w : ∀ l, SiteConfig (2 * l) (n l) → ℂ)
    (hw : ∀ l, ∑ I : SiteConfig (2 * l) (n l), ‖w l I‖ ^ 2 ≠ 0) :
    Tendsto (fun l : ℕ ↦
      (((bipartiteReducedDensity l (N l)
            (normScarState l (N l) (n l) (colors l) (w l))).vonNeumannEntropy -
          (xxzReducedDensity l (n l) (w l)).vonNeumannEntropy) -
        (((2 * l - n l : ℕ) : ℝ) * Real.log ((2 * l - n l : ℕ) : ℝ) -
          ∑ nA ∈ validLeftCountSet l (n l),
            xxzSectorProb l (n l) (w l) nA *
              (((l - nA : ℕ) : ℝ) * Real.log ((l - nA : ℕ) : ℝ) +
                ((l - (n l - nA) : ℕ) : ℝ) * Real.log ((l - (n l - nA) : ℕ) : ℝ)))) /
        (2 * (l : ℝ)))
      atTop (nhds 0) := by
  have hlog_div : Tendsto (fun l : ℕ ↦ Real.log (2 * (2 * (l : ℝ) + 1)) / (2 * (l : ℝ)))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (nhds 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hline : Tendsto (fun l : ℕ ↦ (l : ℝ) * 4 + 2) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 4)).atTop_add
        tendsto_const_nhds
    have h2 : Tendsto (fun l : ℕ ↦ ((l : ℝ) * 4 + 2) / (2 * (l : ℝ))) atTop (nhds 2) := by
      have hsub : Tendsto (fun l : ℕ ↦ (2 : ℝ) + (1 : ℝ) / (l : ℝ)) atTop (nhds (2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 1)
      rw [add_zero] at hsub
      refine hsub.congr' (eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
      have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hl0]; ring
    have hprod := (h0.comp hline).mul h2
    rw [zero_mul] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩)
    have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpos : (l : ℝ) * 4 + 2 ≠ 0 := by positivity
    dsimp only [Function.comp_apply]
    rw [show 2 * (2 * (l : ℝ) + 1) = (l : ℝ) * 4 + 2 by ring]
    field_simp [hl0, hpos]
  have h2_div : Tendsto (fun l : ℕ ↦ (2 : ℝ) / (2 * (l : ℝ))) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 1).congr'
      (eventually_atTop.mpr ⟨1, fun l hl ↦ by
        have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hl0]⟩)
  have hbound : Tendsto (fun l : ℕ ↦
      (Real.log (2 * (2 * (l : ℝ) + 1)) + 2) / (2 * (l : ℝ))) atTop (nhds 0) := by
    simpa [add_div] using hlog_div.add h2_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbound.neg) hbound ?_ ?_
  · refine eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩
    have hlpos : (0 : ℝ) < 2 * (l : ℝ) := by positivity
    have hbd := (abs_le.mp (abs_normScarState_entropy_diff_sub_stirling_le l (N l) (n l)
      (colors l) (hw l))).1
    have hdiv := div_le_div_of_nonneg_right hbd hlpos.le
    simpa only [neg_div] using hdiv
  · refine eventually_atTop.mpr ⟨1, fun l hl ↦ ?_⟩
    have hlpos : (0 : ℝ) < 2 * (l : ℝ) := by positivity
    have hbd := (abs_le.mp (abs_normScarState_entropy_diff_sub_stirling_le l (N l) (n l)
      (colors l) (hw l))).2
    exact div_le_div_of_nonneg_right hbd hlpos.le

/-- Exact normalization and bipartite entanglement entropy sandwich for the $\Delta = 0$ Bethe
eigenstates `freeBetheState colors K` on chains of even length `L = 2 * l` (`1 ≤ l`). -/
theorem freeBetheState_entanglement_bounds (l N n : ℕ) [NeZero l]
    (colors : Fin ((2 * l - n) + 1) ↪ Fin N) (K : SiteConfig (2 * l) n) :
    let w : SiteConfig (2 * l) n → ℂ := betheScarWeight (freeRoot (2 * l) K) (slaterBetheA n)
    normScarState l N n colors w =
        (((Real.sqrt (((2 * l - n).factorial : ℝ) * (2 * (l : ℝ)) ^ n))⁻¹ : ℝ) : ℂ) •
          freeBetheState colors K ∧
      (bipartiteReducedDensity l N (normScarState l N n colors w)).IsDensityMatrix ∧
      (xxzReducedDensity l n w).IsDensityMatrix ∧
      (xxzReducedDensity l n w).vonNeumannEntropy ≤
        (bipartiteReducedDensity l N (normScarState l N n colors w)).vonNeumannEntropy ∧
      (bipartiteReducedDensity l N (normScarState l N n colors w)).vonNeumannEntropy ≤
        (xxzReducedDensity l n w).vonNeumannEntropy + ((2 * l - n : ℕ) : ℝ) * Real.log 2 := by
  have : NeZero (2 * l) := ⟨mul_ne_zero two_ne_zero (NeZero.ne l)⟩
  let w : SiteConfig (2 * l) n → ℂ := betheScarWeight (freeRoot (2 * l) K) (slaterBetheA n)
  have hinner := inner_freeBetheState colors K K
  rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hinner
  have hnormSq : ‖freeBetheState colors K‖ ^ 2 =
      ((2 * l - n).factorial : ℝ) * (2 * (l : ℝ)) ^ n := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
    have hnat : ((2 * l - n).factorial : ℂ) * ((2 * l : ℕ) : ℂ) ^ n =
        ((((2 * l - n).factorial : ℝ) * (2 * (l : ℝ)) ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hnat, RCLike.re_to_complex, Complex.ofReal_re]
  have hsum : ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 = (2 * (l : ℝ)) ^ n := by
    have hnsq := normSq_scarState colors w
    rw [← freeBetheState_def, hnormSq] at hnsq
    have hfac : ((2 * l - n).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact mul_left_cancel₀ hfac hnsq.symm
  have hw : ∑ I : SiteConfig (2 * l) n, ‖w I‖ ^ 2 ≠ 0 := by
    rw [hsum]
    have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
    positivity
  refine ⟨?_, isDensityMatrix_bipartiteReducedDensity l N (norm_normScarState l N n colors hw),
    isDensityMatrix_xxzReducedDensity l n hw,
    vonNeumannEntropy_normScarState_ge l N n colors hw,
    vonNeumannEntropy_normScarState_le l N n colors hw⟩
  rw [normScarState_def, freeBetheState_def, hsum]
  congr 2
  exact Real.sqrt_inv _

end Papers.arxiv_2205_03425

end
