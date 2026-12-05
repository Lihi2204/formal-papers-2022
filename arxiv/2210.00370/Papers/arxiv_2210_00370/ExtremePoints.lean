module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pádraig Daly, "Axiomatic Approach to
   Quantum Superchannels", arXiv:2210.00370 (v1), https://arxiv.org/abs/2210.00370. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2210_00370.KrausMinimal

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Extreme-Point Characterization for Constrained Completely Positive Maps

Formalization of Section 4's extreme-point results in Pádraig C. Daly, *Axiomatic Approach to
Quantum Superchannels* (`arXiv:2210.00370v1`, lines 388–438), verified under standard Lean axioms.

## Main declarations

- `mem_extremePoints_cpConstrainedSet_iff_subspace`, `mem_extremePoints_cpConstrainedSet_iff`:
  characterization of extreme points of $CP[M_n, M_m; \mathcal{S}, \mathcal{T}, \Phi]$ for
  `star`-closed subspaces $\mathcal{S} \subseteq M_n$ and $\mathcal{T} \subseteq M_m$.
- `exists_not_extreme_vacuous_of_not_star_closed`: concrete counterexample on $M_2(\mathbb{C})$
  showing that when $\mathcal{S}$ is not `star`-closed, no self-adjoint spanning set exists and the
  unguarded spanning-set condition holds vacuously for a non-extreme CP map.
- `mem_extremePoints_cpFixedOneSet_iff`, `mem_extremePoints_unitalCPTPSet_iff`,
  `mem_extremePoints_unitalCPTPSet_iff'`: Choi's extreme-point theorem for $CP[M_n, M_m; K]$ and
  the Landau–Streater extreme-point characterization for unital CPTP maps.
- `flatChannelChoiSystem`, `mem_flatChannelChoiSystem_iff`, `flatChannelChoiSystem_star_closed`,
  `flatChannelChoiSystem_eq_span_choi_isCPTP`: the flattened channel Choi operator subsystem
  $S(d, r) \subseteq M_{d \times r}(\mathbb{C})$ and its spanning by flattened Choi matrices of
  CPTP channels.
- `superchannelChoiExtensions`, `tpSuperchannelChoiExtensions`,
  `mem_extremePoints_superchannelChoiExtensions_iff`,
  `mem_extremePoints_tpSuperchannelChoiExtensions_iff`: specialization to CP and CPTP superchannel
  extensions agreeing on $S(d_1, r_1)$.

## Source correspondence

Formalizes lines 388–438 of `main.tex` (`arXiv:2210.00370v1`):
- Choi extreme-point characterization (`\label{choi}`, lines 391–395):
  `mem_extremePoints_cpFixedOneSet_iff`.
- Landau–Streater unital CPTP remark (line 397): `mem_extremePoints_unitalCPTPSet_iff`,
  `mem_extremePoints_unitalCPTPSet_iff'`.
- Constrained CP extreme-point theorem (`\label{extreme}`, lines 409–433):
  `mem_extremePoints_cpConstrainedSet_iff_subspace`, `mem_extremePoints_cpConstrainedSet_iff`,
  `exists_not_extreme_vacuous_of_not_star_closed`.
- Superchannel extension specialization (lines 435–437):
  `flatChannelChoiSystem_eq_span_choi_isCPTP`, `superchannelChoiExtensions`,
  `mem_extremePoints_superchannelChoiExtensions_iff`, `tpSuperchannelChoiExtensions`,
  `mem_extremePoints_tpSuperchannelChoiExtensions_iff`.

## Formalization notes

In the constrained extreme-point theorem (Theorem 4.4, lines 409–411), the statement
quantifies over self-adjoint spanning sets of arbitrary subspaces $\mathcal{S} \subseteq M_n$ and
$\mathcal{T} \subseteq M_m$ without stating $\mathcal{S} = \mathcal{S}^*$ and
$\mathcal{T} = \mathcal{T}^*$; if $\mathcal{S}$ is not `star`-closed (e.g.
$\mathcal{S} = \mathbb{C} E_{01} \subseteq M_2$), no self-adjoint spanning set exists and the
universal quantifier holds vacuously for non-extreme CP maps
(`exists_not_extreme_vacuous_of_not_star_closed`). Adding `star`-closure of $\mathcal{S}$ and
$\mathcal{T}$ matches the adjoint step in line 416 of the proof and all operator-system
applications in the paper; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Matrix MatrixOrder

namespace Papers.arxiv_2210_00370

/-! ### Extreme-Point Characterization for Constrained CP Sets -/

section ExtremeConstrained

private lemma sum_smul_prod_fst {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [Module ℂ α] [Module ℂ β] (s : Finset ι) (c : ι → ℂ) (f : ι → α) (g : ι → β) :
    (∑ q ∈ s, c q • (f q, g q)).1 = ∑ q ∈ s, c q • f q := by
  simp [Prod.fst_sum]

private lemma sum_smul_prod_snd {ι α β : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [Module ℂ α] [Module ℂ β] (s : Finset ι) (c : ι → ℂ) (f : ι → α) (g : ι → β) :
    (∑ q ∈ s, c q • (f q, g q)).2 = ∑ q ∈ s, c q • g q := by
  simp [Prod.snd_sum]

private lemma kraus_perturbation_formulas {s r n m : Type*} [Fintype s] [Fintype r] [DecidableEq r]
    [Fintype n] [DecidableEq n] [Fintype m]
    (V : r → CStarMatrix n m ℂ) (α : Matrix s r ℂ) (H : Matrix r r ℂ)
    (hα : αᴴ * α = 1 + H) :
    let W : s → CStarMatrix n m ℂ := fun p ↦ ∑ i : r, α p i • V i
    (∀ X : CStarMatrix n n ℂ,
      CStarMatrix.krausLinearMap W X =
        CStarMatrix.krausLinearMap V X +
          ∑ i : r, ∑ j : r, H i j • ((V i).conjTranspose * X * V j)) ∧
    (∀ Y : CStarMatrix m m ℂ,
      hsAdjoint (CStarMatrix.krausLinearMap W) Y =
        hsAdjoint (CStarMatrix.krausLinearMap V) Y +
          ∑ i : r, ∑ j : r, H i j • (V j * Y * (V i).conjTranspose)) := by
  intro W
  have hentry (i j : r) :
      ∑ p : s, star (α p i) * α p j = (if i = j then 1 else 0) + H i j := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix r r ℂ ↦ M i j) hα
  refine ⟨fun X ↦ ?_, fun Y ↦ ?_⟩
  · have hexp (p : s) :
        (W p).conjTranspose * X * W p =
          ∑ i : r, ∑ j : r, (star (α p i) * α p j) • ((V i).conjTranspose * X * V j) := by
      dsimp only [W]
      rw [cstar_conjTranspose_sum, cstar_sum_mul, cstar_sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cstar_mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cstar_conjTranspose_smul, CStarMatrix.smul_mul, CStarMatrix.smul_mul,
        CStarMatrix.mul_smul, smul_smul]
    rw [CStarMatrix.krausLinearMap_apply, CStarMatrix.krausLinearMap_apply]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hrearr : ∑ i : r, ∑ p : s, ∑ j : r,
        (star (α p i) * α p j) • ((V i).conjTranspose * X * V j) =
        ∑ i : r, ∑ j : r,
          ((if i = j then (1 : ℂ) else 0) + H i j) • ((V i).conjTranspose * X * V j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, hentry i j]
    rw [hrearr]
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  · have hexp (p : s) :
        W p * Y * (W p).conjTranspose =
          ∑ j : r, ∑ i : r, (star (α p i) * α p j) • (V j * Y * (V i).conjTranspose) := by
      dsimp only [W]
      rw [cstar_conjTranspose_sum, cstar_sum_mul, cstar_sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [cstar_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [cstar_conjTranspose_smul, CStarMatrix.smul_mul, CStarMatrix.smul_mul,
        CStarMatrix.mul_smul, smul_smul, mul_comm (α p j)]
    rw [hsAdjoint_krausLinearMap, hsAdjoint_krausLinearMap]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hrearr : ∑ j : r, ∑ p : s, ∑ i : r,
        (star (α p i) * α p j) • (V j * Y * (V i).conjTranspose) =
        ∑ j : r, ∑ i : r,
          ((if i = j then (1 : ℂ) else 0) + H i j) • (V j * Y * (V i).conjTranspose) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_smul, hentry i j]
    rw [hrearr, Finset.sum_comm]
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]

private lemma hermitian_factorization {r : ℕ} {H : Matrix (Fin r) (Fin r) ℂ}
    (hH : H.IsHermitian) :
    ∃ (c : ℝ) (α β : Matrix (Fin r) (Fin r) ℂ),
      0 < c ∧ αᴴ * α = 1 + (c : ℂ) • H ∧ βᴴ * β = 1 - (c : ℂ) • H := by
  let R : ℝ := 1 + ∑ i : Fin r, |hH.eigenvalues i|
  have hR_pos : 0 < R := by
    have : 0 ≤ ∑ i : Fin r, |hH.eigenvalues i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith
  let c : ℝ := R⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hR_pos
  have heig_le (i : Fin r) : |hH.eigenvalues i| ≤ R := by
    have hle : |hH.eigenvalues i| ≤ ∑ j : Fin r, |hH.eigenvalues j| :=
      Finset.single_le_sum (f := fun j : Fin r ↦ |hH.eigenvalues j|)
        (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hnonneg_plus (i : Fin r) : 0 ≤ 1 + c * hH.eigenvalues i := by
    have h1 : -R ≤ hH.eigenvalues i := (abs_le.mp (heig_le i)).1
    have h2 : -(c * R) ≤ c * hH.eigenvalues i := by
      have := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)
      linarith
    have hcR : c * R = 1 := inv_mul_cancel₀ (ne_of_gt hR_pos)
    linarith
  have hnonneg_minus (i : Fin r) : 0 ≤ 1 - c * hH.eigenvalues i := by
    have h1 : hH.eigenvalues i ≤ R := (abs_le.mp (heig_le i)).2
    have h2 : c * hH.eigenvalues i ≤ c * R := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_pos)
    have hcR : c * R = 1 := inv_mul_cancel₀ (ne_of_gt hR_pos)
    linarith
  let U : Matrix (Fin r) (Fin r) ℂ := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℂ)
  have hU_mul_star : U * Uᴴ = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  let D_plus : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.diagonal fun i ↦ (Real.sqrt (1 + c * hH.eigenvalues i) : ℂ)
  let D_minus : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.diagonal fun i ↦ (Real.sqrt (1 - c * hH.eigenvalues i) : ℂ)
  refine ⟨c, D_plus * Uᴴ, D_minus * Uᴴ, hc_pos, ?_, ?_⟩
  · have hD_star : D_plusᴴ = D_plus := by
      ext i j
      simp only [D_plus, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Complex.star_def]
      split_ifs with h1 h2 <;> simp_all
    have hD_sq : D_plus * D_plus =
        Matrix.diagonal fun i ↦ ((1 + c * hH.eigenvalues i : ℝ) : ℂ) := by
      ext i j
      simp only [D_plus, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hnonneg_plus i)]
    calc (D_plus * Uᴴ)ᴴ * (D_plus * Uᴴ)
        = U * (D_plusᴴ * D_plus) * Uᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = U * (Matrix.diagonal fun i ↦ ((1 + c * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            rw [hD_star, hD_sq]
      _ = U * (1 + (c : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
            congr 2
            ext i j
            simp only [Matrix.diagonal_apply, Matrix.add_apply, Matrix.one_apply,
              Matrix.smul_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul,
              Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul]
            split_ifs <;> simp
      _ = U * Uᴴ + (c : ℂ) • (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) := by
            simp [Matrix.mul_add, Matrix.add_mul]
      _ = 1 + (c : ℂ) • H := by
            rw [hU_mul_star]
            congr 2
            exact hH.spectral_theorem.symm
  · have hD_star : D_minusᴴ = D_minus := by
      ext i j
      simp only [D_minus, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Complex.star_def]
      split_ifs with h1 h2 <;> simp_all
    have hD_sq : D_minus * D_minus =
        Matrix.diagonal fun i ↦ ((1 - c * hH.eigenvalues i : ℝ) : ℂ) := by
      ext i j
      simp only [D_minus, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hnonneg_minus i)]
    calc (D_minus * Uᴴ)ᴴ * (D_minus * Uᴴ)
        = U * (D_minusᴴ * D_minus) * Uᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc]
      _ = U * (Matrix.diagonal fun i ↦ ((1 - c * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
            rw [hD_star, hD_sq]
      _ = U * (1 - (c : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)) * Uᴴ := by
            congr 2
            ext i j
            simp only [Matrix.diagonal_apply, Matrix.sub_apply, Matrix.one_apply,
              Matrix.smul_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, smul_eq_mul,
              Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul]
            split_ifs <;> simp
      _ = U * Uᴴ - (c : ℂ) • (U * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ) := by
            simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = 1 - (c : ℂ) • H := by
            rw [hU_mul_star]
            congr 2
            exact hH.spectral_theorem.symm

/-- Subspace-level extreme-point characterization for constrained completely positive maps: for
`star`-closed subspaces $\mathcal{S} \subseteq M_n$ and $\mathcal{T} \subseteq M_m$, a map
$\phi \in CP[M_n, M_m; \mathcal{S}, \mathcal{T}, \Phi]$ is extreme if and only if it admits a Kraus
representation $\phi(X) = \sum_{i=1}^r V_i^* X V_i$ such that the bilinear forms
$X \mapsto \sum_{i,j} \Lambda_{ij} V_i^* X V_j$ on $\mathcal{S}$ and
$Y \mapsto \sum_{i,j} \Lambda_{ij} V_j Y V_i^*$ on $\mathcal{T}$ jointly vanish only for
$\Lambda = 0$. -/
theorem mem_extremePoints_cpConstrainedSet_iff_subspace
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {S : Submodule ℂ (CStarMatrix n n ℂ)} {T : Submodule ℂ (CStarMatrix m m ℂ)}
    (hS : ∀ A ∈ S, star A ∈ S) (hT : ∀ B ∈ T, star B ∈ T)
    {Φ φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (hφ : φ ∈ cpConstrainedSet S T Φ) :
    φ ∈ (cpConstrainedSet S T Φ).extremePoints ℝ ↔
      ∃ (r : ℕ) (V : Fin r → CStarMatrix n m ℂ),
        (∀ X : CStarMatrix n n ℂ, φ X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        ∀ Λ : Matrix (Fin r) (Fin r) ℂ,
          (∀ X ∈ S, ∑ i : Fin r, ∑ j : Fin r, Λ i j • ((V i).conjTranspose * X * V j) = 0) →
          (∀ Y ∈ T, ∑ i : Fin r, ∑ j : Fin r, Λ i j • (V j * Y * (V i).conjTranspose) = 0) →
          Λ = 0 := by
  classical
  obtain ⟨hφ_cp, hφ_S, hφ_T⟩ := mem_cpConstrainedSet_iff.mp hφ
  constructor
  · intro hext
    obtain ⟨r, V, _, hφ_kraus, hV_indep⟩ := exists_minimal_kraus_of_isLinearMapCP hφ_cp
    have hφ_eq_kraus : φ = CStarMatrix.krausLinearMap V := LinearMap.ext hφ_kraus
    refine ⟨r, V, hφ_kraus, fun Λ hΛ_S hΛ_T ↦ ?_⟩
    have hherm_case : ∀ H : Matrix (Fin r) (Fin r) ℂ, H.IsHermitian →
        (∀ X ∈ S, ∑ i : Fin r, ∑ j : Fin r, H i j • ((V i).conjTranspose * X * V j) = 0) →
        (∀ Y ∈ T, ∑ i : Fin r, ∑ j : Fin r, H i j • (V j * Y * (V i).conjTranspose) = 0) →
        H = 0 := by
      intro H hH hH_S hH_T
      obtain ⟨c, α, β, hc_pos, hα, hβ⟩ := hermitian_factorization hH
      let W : Fin r → CStarMatrix n m ℂ := fun p ↦ ∑ i : Fin r, α p i • V i
      let Z : Fin r → CStarMatrix n m ℂ := fun p ↦ ∑ i : Fin r, β p i • V i
      let Ψ₁ := CStarMatrix.krausLinearMap W
      let Ψ₂ := CStarMatrix.krausLinearMap Z
      have hW_form := kraus_perturbation_formulas V α ((c : ℂ) • H) hα
      have hZ_form := kraus_perturbation_formulas V β (-((c : ℂ) • H))
        (by simpa [sub_eq_add_neg] using hβ)
      have hΨ₁_mem : Ψ₁ ∈ cpConstrainedSet S T Φ := by
        refine mem_cpConstrainedSet_iff.mpr
          ⟨(isLinearMapCP_iff_choiMatrix_nonneg Ψ₁).mpr
            (CStarMatrix.krausMap W).choiMatrix_nonneg, fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
        · have h1 := hW_form.1 X
          simp only [Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
            hH_S X hX, smul_zero, add_zero, ← hφ_eq_kraus] at h1
          exact h1.trans (hφ_S X hX)
        · have h2 := hW_form.2 Y
          simp only [Matrix.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum,
            hH_T Y hY, smul_zero, add_zero, ← hφ_eq_kraus] at h2
          exact h2.trans (hφ_T Y hY)
      have hΨ₂_mem : Ψ₂ ∈ cpConstrainedSet S T Φ := by
        refine mem_cpConstrainedSet_iff.mpr
          ⟨(isLinearMapCP_iff_choiMatrix_nonneg Ψ₂).mpr
            (CStarMatrix.krausMap Z).choiMatrix_nonneg, fun X hX ↦ ?_, fun Y hY ↦ ?_⟩
        · have h1 := hZ_form.1 X
          simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_smul, ← smul_smul,
            Finset.sum_neg_distrib, ← Finset.smul_sum, hH_S X hX, smul_zero, neg_zero, add_zero,
            ← hφ_eq_kraus] at h1
          exact h1.trans (hφ_S X hX)
        · have h2 := hZ_form.2 Y
          simp only [Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, neg_smul, ← smul_smul,
            Finset.sum_neg_distrib, ← Finset.smul_sum, hH_T Y hY, smul_zero, neg_zero, add_zero,
            ← hφ_eq_kraus] at h2
          exact h2.trans (hφ_T Y hY)
      have hseg : φ ∈ openSegment ℝ Ψ₁ Ψ₂ := by
        rw [mem_openSegment_iff_div]
        refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
        apply LinearMap.ext
        intro X
        rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
        have hW_X : Ψ₁ X = φ X +
            ∑ i : Fin r, ∑ j : Fin r, ((c : ℂ) • H) i j • ((V i).conjTranspose * X * V j) := by
          rw [hφ_eq_kraus]
          exact hW_form.1 X
        have hZ_X : Ψ₂ X = φ X -
            ∑ i : Fin r, ∑ j : Fin r, ((c : ℂ) • H) i j • ((V i).conjTranspose * X * V j) := by
          have hz := hZ_form.1 X
          rw [← hφ_eq_kraus] at hz
          simpa only [Matrix.neg_apply, neg_smul, Finset.sum_neg_distrib, ← sub_eq_add_neg] using hz
        rw [hW_X, hZ_X]
        norm_num
        module
      have hΨ₁_eq : Ψ₁ = φ := ((mem_extremePoints.mp hext).2 Ψ₁ hΨ₁_mem Ψ₂ hΨ₂_mem hseg).1
      have hα_iso : αᴴ * α = 1 := by
        obtain ⟨α', hα'_iso, hW'⟩ :=
          exists_isometry_of_kraus_eq hV_indep W (hΨ₁_eq.trans hφ_eq_kraus)
        have hα_eq : α = α' := by
          ext p i
          have hWp : ∑ j : Fin r, α p j • V j = ∑ j : Fin r, α' p j • V j := hW' p
          have hp : ∑ j : Fin r, (α p j - α' p j) • V j = 0 := by
            simp only [sub_smul, Finset.sum_sub_distrib, hWp, sub_self]
          rw [Fintype.linearIndependent_iff] at hV_indep
          exact sub_eq_zero.mp (hV_indep (fun j ↦ α p j - α' p j) hp i)
        rwa [hα_eq]
      have hcH : (c : ℂ) • H = 0 := by
        have h1 : (1 : Matrix (Fin r) (Fin r) ℂ) + (c : ℂ) • H = 1 := hα.symm.trans hα_iso
        calc (c : ℂ) • H = (1 + (c : ℂ) • H) - 1 := by abel
          _ = 1 - 1 := by rw [h1]
          _ = 0 := sub_self 1
      exact (smul_eq_zero.mp hcH).resolve_left (Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos))
    have hΛstar_S (X : CStarMatrix n n ℂ) (hX : X ∈ S) :
        ∑ i : Fin r, ∑ j : Fin r, Λᴴ i j • ((V i).conjTranspose * X * V j) = 0 := by
      have hterm (i j : Fin r) :
          star ((V i).conjTranspose * star X * V j) = (V j).conjTranspose * X * V i := by
        rw [CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_mul,
          CStarMatrix.conjTranspose_mul, CStarMatrix.conjTranspose_conjTranspose,
          ← CStarMatrix.star_eq_conjTranspose, star_star, ← cstar_mul_assoc]
      have h0 := congrArg star (hΛ_S (star X) (hS X hX))
      simp only [star_sum, star_smul, hterm, star_zero] at h0
      rw [Finset.sum_comm] at h0
      simpa only [Matrix.conjTranspose_apply] using h0
    have hΛstar_T (Y : CStarMatrix m m ℂ) (hY : Y ∈ T) :
        ∑ i : Fin r, ∑ j : Fin r, Λᴴ i j • (V j * Y * (V i).conjTranspose) = 0 := by
      have hterm (i j : Fin r) :
          star (V j * star Y * (V i).conjTranspose) = V i * Y * (V j).conjTranspose := by
        rw [CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_mul,
          CStarMatrix.conjTranspose_mul, CStarMatrix.conjTranspose_conjTranspose,
          ← CStarMatrix.star_eq_conjTranspose, star_star, ← cstar_mul_assoc]
      have h0 := congrArg star (hΛ_T (star Y) (hT Y hY))
      simp only [star_sum, star_smul, hterm, star_zero] at h0
      rw [Finset.sum_comm] at h0
      simpa only [Matrix.conjTranspose_apply] using h0
    have h1 : Λ + Λᴴ = 0 := by
      refine hherm_case (Λ + Λᴴ) ?_ (fun X hX ↦ ?_) (fun Y hY ↦ ?_)
      · ext i j; simp [Matrix.conjTranspose_apply, add_comm]
      · simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, hΛ_S X hX, hΛstar_S X hX,
          add_zero]
      · simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib, hΛ_T Y hY, hΛstar_T Y hY,
          add_zero]
    have h2 : Complex.I • (Λ - Λᴴ) = 0 := by
      refine hherm_case (Complex.I • (Λ - Λᴴ)) ?_ (fun X hX ↦ ?_) (fun Y hY ↦ ?_)
      · ext i j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply,
          Complex.star_def, smul_eq_mul, map_mul, Complex.conj_I, map_sub, Complex.conj_conj]
        ring
      · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← smul_smul,
          ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, hΛ_S X hX, hΛstar_S X hX,
          sub_zero, smul_zero]
      · simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← smul_smul,
          ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib, hΛ_T Y hY, hΛstar_T Y hY,
          sub_zero, smul_zero]
    have h2' : Λ - Λᴴ = 0 := (smul_eq_zero.mp h2).resolve_left Complex.I_ne_zero
    ext i j
    have hij1 : Λ i j + Λᴴ i j = 0 := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j) h1
    have hij2 : Λ i j - Λᴴ i j = 0 := congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i j) h2'
    change Λ i j = 0
    linear_combination (1 / 2 : ℂ) * hij1 + (1 / 2 : ℂ) * hij2
  · rintro ⟨r, V, hφ_kraus, hIndep⟩
    have hφ_eq_kraus : φ = CStarMatrix.krausLinearMap V := LinearMap.ext hφ_kraus
    rw [mem_extremePoints]
    refine ⟨hφ, fun Ψ₁ hΨ₁ Ψ₂ hΨ₂ hseg ↦ ?_⟩
    obtain ⟨hΨ₁_cp, hΨ₁_S, hΨ₁_T⟩ := mem_cpConstrainedSet_iff.mp hΨ₁
    obtain ⟨hΨ₂_cp, _, _⟩ := mem_cpConstrainedSet_iff.mp hΨ₂
    rw [mem_openSegment_iff_div] at hseg
    obtain ⟨a, b, ha_pos, hb_pos, hcomb⟩ := hseg
    let p₁ : ℝ := a / (a + b)
    let p₂ : ℝ := b / (a + b)
    have hp₁_pos : 0 < p₁ := div_pos ha_pos (add_pos ha_pos hb_pos)
    have hp₂_pos : 0 < p₂ := div_pos hb_pos (add_pos ha_pos hb_pos)
    have hp_sum : p₁ + p₂ = 1 := by
      dsimp [p₁, p₂]
      rw [← add_div, div_self (ne_of_gt (add_pos ha_pos hb_pos))]
    obtain ⟨s₁, W, _, hΨ₁_kraus, _⟩ := exists_minimal_kraus_of_isLinearMapCP hΨ₁_cp
    let W' : Fin s₁ → CStarMatrix n m ℂ := fun p ↦ (Real.sqrt p₁ : ℂ) • W p
    have hΨ₁_scaled : p₁ • Ψ₁ = CStarMatrix.krausLinearMap W' := by
      apply LinearMap.ext
      intro X
      rw [LinearMap.smul_apply, hΨ₁_kraus X, CStarMatrix.krausLinearMap_apply]
      have hrhs : ∑ p : Fin s₁, (W' p).conjTranspose * X * W' p =
          (p₁ : ℂ) • ∑ p : Fin s₁, (W p).conjTranspose * X * W p := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [W']
        rw [cstar_conjTranspose_smul, CStarMatrix.smul_mul, CStarMatrix.smul_mul,
          CStarMatrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt hp₁_pos)]
      rw [hrhs]
      exact (Complex.coe_smul p₁ _).symm
    have hdiff_cp :
        IsLinearMapCP (CStarMatrix.krausLinearMap V - CStarMatrix.krausLinearMap W') := by
      have hdiff : CStarMatrix.krausLinearMap V - CStarMatrix.krausLinearMap W' = p₂ • Ψ₂ := by
        rw [← hφ_eq_kraus, ← hΨ₁_scaled]
        dsimp only [p₁, p₂]
        rw [← hcomb]
        abel
      rw [hdiff]
      exact hΨ₂_cp.smul (le_of_lt hp₂_pos)
    obtain ⟨γ, hW'⟩ := exists_linear_comb_of_kraus_le V W' hdiff_cp
    have hsqrt_ne : (Real.sqrt p₁ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hp₁_pos))
    let α : Matrix (Fin s₁) (Fin r) ℂ := Matrix.of fun p i ↦ (Real.sqrt p₁ : ℂ)⁻¹ * γ p i
    have hW_lin (p : Fin s₁) : W p = ∑ i : Fin r, α p i • V i := by
      have h1 := congrArg (fun M : CStarMatrix n m ℂ ↦ (Real.sqrt p₁ : ℂ)⁻¹ • M) (hW' p)
      dsimp only [W'] at h1
      rw [smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul, Finset.smul_sum] at h1
      simpa only [α, Matrix.of_apply, smul_smul] using h1
    let Λ : Matrix (Fin r) (Fin r) ℂ :=
      fun i j ↦ (∑ p : Fin s₁, star (α p i) * α p j) - if i = j then 1 else 0
    have hα_Λ : αᴴ * α = 1 + Λ := by
      ext i j
      rw [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply]
      dsimp only [Λ, Matrix.conjTranspose_apply]
      abel
    have hΨ₁_expand (X : CStarMatrix n n ℂ) :
        Ψ₁ X = φ X + ∑ i : Fin r, ∑ j : Fin r, Λ i j • ((V i).conjTranspose * X * V j) := by
      have hΨ₁_eq : Ψ₁ = CStarMatrix.krausLinearMap W := LinearMap.ext hΨ₁_kraus
      rw [hΨ₁_eq, hφ_eq_kraus]
      have h := (kraus_perturbation_formulas V α Λ hα_Λ).1 X
      simpa [← hW_lin] using h
    have hΨ₁_dual_expand (Y : CStarMatrix m m ℂ) :
        hsAdjoint Ψ₁ Y =
          hsAdjoint φ Y + ∑ i : Fin r, ∑ j : Fin r, Λ i j • (V j * Y * (V i).conjTranspose) := by
      have hΨ₁_eq : Ψ₁ = CStarMatrix.krausLinearMap W := LinearMap.ext hΨ₁_kraus
      rw [hΨ₁_eq, hφ_eq_kraus]
      have h := (kraus_perturbation_formulas V α Λ hα_Λ).2 Y
      simpa [← hW_lin] using h
    have hΛ_zero : Λ = 0 := by
      refine hIndep Λ (fun X hX ↦ ?_) (fun Y hY ↦ ?_)
      · have h1 := hΨ₁_expand X
        rw [hΨ₁_S X hX, hφ_S X hX] at h1
        calc ∑ i : Fin r, ∑ j : Fin r, Λ i j • ((V i).conjTranspose * X * V j)
            = (Φ X + ∑ i : Fin r, ∑ j : Fin r, Λ i j • ((V i).conjTranspose * X * V j)) - Φ X := by
                abel
          _ = Φ X - Φ X := by rw [← h1]
          _ = 0 := sub_self _
      · have h2 := hΨ₁_dual_expand Y
        rw [hΨ₁_T Y hY, hφ_T Y hY] at h2
        calc ∑ i : Fin r, ∑ j : Fin r, Λ i j • (V j * Y * (V i).conjTranspose)
            = (hsAdjoint Φ Y +
                ∑ i : Fin r, ∑ j : Fin r, Λ i j • (V j * Y * (V i).conjTranspose)) -
                hsAdjoint Φ Y := by abel
          _ = hsAdjoint Φ Y - hsAdjoint Φ Y := by rw [← h2]
          _ = 0 := sub_self _
    have hα_iso : αᴴ * α = 1 := by
      rw [hα_Λ, hΛ_zero, add_zero]
    have hΨ₁_eq_φ : Ψ₁ = φ := by
      have hΨ₁_eq : Ψ₁ = CStarMatrix.krausLinearMap W := LinearMap.ext hΨ₁_kraus
      rw [hΨ₁_eq, hφ_eq_kraus]
      exact krausLinearMap_sum_of_isometry V W α hα_iso hW_lin
    have hΨ₂_eq_φ : Ψ₂ = φ := by
      have hp₂_ne : p₂ ≠ 0 := ne_of_gt hp₂_pos
      have hscaled : p₂ • Ψ₂ = p₂ • φ := by
        have h1 : p₁ • φ + p₂ • Ψ₂ = (p₁ + p₂) • φ :=
          calc p₁ • φ + p₂ • Ψ₂ = p₁ • Ψ₁ + p₂ • Ψ₂ := by rw [hΨ₁_eq_φ]
            _ = φ := hcomb
            _ = (p₁ + p₂) • φ := by rw [hp_sum, one_smul]
        rw [add_smul] at h1
        exact add_left_cancel h1
      exact smul_right_injective _ hp₂_ne hscaled
    exact ⟨hΨ₁_eq_φ, hΨ₂_eq_φ⟩

private lemma exists_selfAdjoint_span.{u, v} {n : Type v} [Finite n]
    (S : Submodule ℂ (CStarMatrix n n ℂ)) (hS : ∀ A ∈ S, star A ∈ S) :
    ∃ (ι : Type u) (A : ι → CStarMatrix n n ℂ),
      (∀ i : ι, IsSelfAdjoint (A i)) ∧ Submodule.span ℂ (Set.range A) = S := by
  have : FiniteDimensional ℂ (CStarMatrix n n ℂ) :=
    Module.Finite.equiv (CStarMatrix.ofMatrixₗ (m := n) (n := n) (R := ℂ) (A := ℂ))
  let d : ℕ := Module.finrank ℂ S
  let b : Module.Basis (Fin d) ℂ S := Module.finBasis ℂ S
  let half : ℂ := (2 : ℂ)⁻¹
  let halfI : ℂ := (-Complex.I) * (2 : ℂ)⁻¹
  let A : Fin d ⊕ Fin d → CStarMatrix n n ℂ := Sum.elim
    (fun i ↦ half • ((b i).1 + star (b i).1))
    (fun i ↦ halfI • ((b i).1 - star (b i).1))
  let e : ULift.{u} (Fin (d + d)) ≃ Fin d ⊕ Fin d := Equiv.ulift.trans finSumFinEquiv.symm
  refine ⟨ULift.{u} (Fin (d + d)), A ∘ e, fun idx ↦ ?_, ?_⟩
  · cases hidx : e idx with
    | inl i =>
      simp only [Function.comp_apply, hidx, A, Sum.elim_inl, IsSelfAdjoint, star_smul, star_add,
        star_star, Complex.star_def, half]
      have hhalf : (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
      rw [hhalf, add_comm]
    | inr i =>
      simp only [Function.comp_apply, hidx, A, Sum.elim_inr, IsSelfAdjoint, star_smul, star_sub,
        star_star, Complex.star_def, halfI]
      have hhalfI : (starRingEnd ℂ) (-Complex.I * (2 : ℂ)⁻¹) = -((-Complex.I) * (2 : ℂ)⁻¹) := by
        rw [map_mul, map_neg, Complex.conj_I, map_inv₀, map_ofNat]
        ring
      rw [hhalfI, neg_smul, ← smul_neg, neg_sub]
  · rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      cases u with
      | inl i => exact S.smul_mem _ (S.add_mem (b i).2 (hS _ (b i).2))
      | inr i => exact S.smul_mem _ (S.sub_mem (b i).2 (hS _ (b i).2))
    · intro x hx
      have hx_span : (⟨x, hx⟩ : S) ∈ Submodule.span ℂ (Set.range b) := by
        rw [b.span_eq]; exact Submodule.mem_top
      have hmap := Submodule.mem_map_of_mem (f := S.subtype) hx_span
      rw [Submodule.map_span, ← Set.range_comp] at hmap
      refine Submodule.span_le.mpr ?_ hmap
      rintro _ ⟨i, rfl⟩
      have hrecon : (b i).1 = A (Sum.inl i) + Complex.I • A (Sum.inr i) := by
        simp only [A, Sum.elim_inl, Sum.elim_inr, half, halfI]
        ext p q
        simp only [CStarMatrix.add_apply, CStarMatrix.smul_apply, CStarMatrix.sub_apply,
          smul_eq_mul]
        have hI2 : Complex.I * (-Complex.I) = 1 := by simp
        symm
        calc (2 : ℂ)⁻¹ * ((b i).1 p q + star (b i).1 p q) +
              Complex.I * ((-Complex.I * (2 : ℂ)⁻¹) * ((b i).1 p q - star (b i).1 p q))
            = (2 : ℂ)⁻¹ * ((b i).1 p q + star (b i).1 p q) +
                (Complex.I * (-Complex.I)) * (2 : ℂ)⁻¹ * ((b i).1 p q - star (b i).1 p q) := by
                ring
          _ = (2 : ℂ)⁻¹ * ((b i).1 p q + star (b i).1 p q) +
                1 * (2 : ℂ)⁻¹ * ((b i).1 p q - star (b i).1 p q) := by rw [hI2]
          _ = (b i).1 p q := by ring
      change (b i).1 ∈ Submodule.span ℂ (Set.range A)
      rw [hrecon]
      exact Submodule.add_mem _
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr i, rfl⟩))

/-- Spanning-set extreme-point characterization for constrained completely positive maps: for
`star`-closed subspaces $\mathcal{S} \subseteq M_n$ and $\mathcal{T} \subseteq M_m$, a map
$\phi \in CP[M_n, M_m; \mathcal{S}, \mathcal{T}, \Phi]$ is extreme if and only if it admits a Kraus
representation $\phi(X) = \sum_{i=1}^r V_i^* X V_i$ such that for every choice of self-adjoint
spanning sets $\{A_k\}_k$ of $\mathcal{S}$ and $\{B_l\}_l$ of $\mathcal{T}$, the direct-sum family
$\{\bigoplus_k V_i^* A_k V_j \oplus \bigoplus_l V_j B_l V_i^*\}_{i,j}$ is `ℂ`-linearly
independent. -/
theorem mem_extremePoints_cpConstrainedSet_iff
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    {S : Submodule ℂ (CStarMatrix n n ℂ)} {T : Submodule ℂ (CStarMatrix m m ℂ)}
    (hS : ∀ A ∈ S, star A ∈ S) (hT : ∀ B ∈ T, star B ∈ T)
    {Φ φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ}
    (hφ : φ ∈ cpConstrainedSet S T Φ) :
    φ ∈ (cpConstrainedSet S T Φ).extremePoints ℝ ↔
      ∃ (r : ℕ) (V : Fin r → CStarMatrix n m ℂ),
        (∀ X : CStarMatrix n n ℂ, φ X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        ∀ {ι₁ ι₂ : Type*} (A : ι₁ → CStarMatrix n n ℂ) (B : ι₂ → CStarMatrix m m ℂ),
          (∀ k : ι₁, IsSelfAdjoint (A k)) → Submodule.span ℂ (Set.range A) = S →
          (∀ l : ι₂, IsSelfAdjoint (B l)) → Submodule.span ℂ (Set.range B) = T →
          LinearIndependent ℂ (fun p : Fin r × Fin r ↦
            (fun k : ι₁ ↦ (V p.1).conjTranspose * A k * V p.2,
             fun l : ι₂ ↦ V p.2 * B l * (V p.1).conjTranspose)) := by
  classical
  rw [mem_extremePoints_cpConstrainedSet_iff_subspace hS hT hφ]
  refine exists_congr fun r ↦ exists_congr fun V ↦
    and_congr Iff.rfl ⟨fun hsub ↦ ?_, fun hspan ↦ ?_⟩
  · intro ι₁ ι₂ A B _ hA_span _ hB_span
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨i₀, j₀⟩
    let Λ : Matrix (Fin r) (Fin r) ℂ := fun i j ↦ c (i, j)
    have hΛ_S :
        ∀ X ∈ S, ∑ i : Fin r, ∑ j : Fin r, Λ i j • ((V i).conjTranspose * X * V j) = 0 := by
      let L : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ :=
        { toFun := fun X ↦ ∑ i : Fin r, ∑ j : Fin r, Λ i j • ((V i).conjTranspose * X * V j)
          map_add' := fun X Y ↦ by
            simp only [CStarMatrix.mul_add, CStarMatrix.add_mul, smul_add, Finset.sum_add_distrib]
          map_smul' := fun a X ↦ by
            simp only [CStarMatrix.mul_smul, CStarMatrix.smul_mul, RingHom.id_apply, smul_comm _ a,
              Finset.smul_sum] }
      have hle : S ≤ LinearMap.ker L := by
        rw [← hA_span, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        change L (A k) = 0
        have hk := congrFun (congrArg Prod.fst hc) k
        rw [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply] at hk
        simpa only [L, Λ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
          Fintype.sum_prod_type] using hk
      exact fun X hX ↦ hle hX
    have hΛ_T :
        ∀ Y ∈ T, ∑ i : Fin r, ∑ j : Fin r, Λ i j • (V j * Y * (V i).conjTranspose) = 0 := by
      let L : CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ :=
        { toFun := fun Y ↦ ∑ i : Fin r, ∑ j : Fin r, Λ i j • (V j * Y * (V i).conjTranspose)
          map_add' := fun Y Z ↦ by
            simp only [CStarMatrix.mul_add, CStarMatrix.add_mul, smul_add, Finset.sum_add_distrib]
          map_smul' := fun a Y ↦ by
            simp only [CStarMatrix.mul_smul, CStarMatrix.smul_mul, RingHom.id_apply, smul_comm _ a,
              Finset.smul_sum] }
      have hle : T ≤ LinearMap.ker L := by
        rw [← hB_span, Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        change L (B l) = 0
        have hl := congrFun (congrArg Prod.snd hc) l
        rw [sum_smul_prod_snd, Prod.snd_zero, Finset.sum_apply, Pi.zero_apply] at hl
        simpa only [L, Λ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply,
          Fintype.sum_prod_type] using hl
      exact fun Y hY ↦ hle hY
    exact congrArg (fun M : Matrix (Fin r) (Fin r) ℂ ↦ M i₀ j₀) (hsub Λ hΛ_S hΛ_T)
  · obtain ⟨ι₁, A, hA_sa, hA_span⟩ := exists_selfAdjoint_span S hS
    obtain ⟨ι₂, B, hB_sa, hB_span⟩ := exists_selfAdjoint_span T hT
    have hindep := hspan A B hA_sa hA_span hB_sa hB_span
    rw [Fintype.linearIndependent_iff] at hindep
    intro Λ hΛ_S hΛ_T
    ext i₀ j₀
    refine hindep (fun p : Fin r × Fin r ↦ Λ p.1 p.2) ?_ (i₀, j₀)
    refine Prod.ext (funext fun k ↦ ?_) (funext fun l ↦ ?_)
    · rw [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply]
      have hAk : A k ∈ S := hA_span ▸ Submodule.subset_span ⟨k, rfl⟩
      simpa only [Pi.smul_apply, Fintype.sum_prod_type] using hΛ_S (A k) hAk
    · rw [sum_smul_prod_snd, Prod.snd_zero, Finset.sum_apply, Pi.zero_apply]
      have hBl : B l ∈ T := hB_span ▸ Submodule.subset_span ⟨l, rfl⟩
      simpa only [Pi.smul_apply, Fintype.sum_prod_type] using hΛ_T (B l) hBl

/-- Without assuming $\mathcal{S} = \mathcal{S}^*$, a subspace $\mathcal{S} \subseteq M_2$ such as
$\mathcal{S} = \mathbb{C} \cdot E_{01}$ admits no self-adjoint spanning set at all, so the
universal quantifier over self-adjoint spanning sets holds vacuously for a non-extreme completely
positive map $\phi \in CP[M_2, M_2; \mathcal{S}, \bot, \phi]$. -/
theorem exists_not_extreme_vacuous_of_not_star_closed :
    ∃ (S : Submodule ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ))
      (φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ),
      φ ∈ cpConstrainedSet S ⊥ φ ∧
      φ ∉ (cpConstrainedSet S ⊥ φ).extremePoints ℝ ∧
      ∃ (r : ℕ) (V : Fin r → CStarMatrix (Fin 2) (Fin 2) ℂ),
        (∀ X : CStarMatrix (Fin 2) (Fin 2) ℂ,
          φ X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        ∀ {ι₁ ι₂ : Type*} (A : ι₁ → CStarMatrix (Fin 2) (Fin 2) ℂ)
          (B : ι₂ → CStarMatrix (Fin 2) (Fin 2) ℂ),
          (∀ k : ι₁, IsSelfAdjoint (A k)) → Submodule.span ℂ (Set.range A) = S →
          (∀ l : ι₂, IsSelfAdjoint (B l)) →
          Submodule.span ℂ (Set.range B) = (⊥ : Submodule ℂ _) →
          LinearIndependent ℂ (fun p : Fin r × Fin r ↦
            (fun k : ι₁ ↦ (V p.1).conjTranspose * A k * V p.2,
             fun l : ι₂ ↦ V p.2 * B l * (V p.1).conjTranspose)) := by
  let E01 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 0 1
  let E00 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 0 0
  let E11 : CStarMatrix (Fin 2) (Fin 2) ℂ := CStarMatrix.stdBasis 1 1
  let S : Submodule ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ) := Submodule.span ℂ {E01}
  let V : Fin 2 → CStarMatrix (Fin 2) (Fin 2) ℂ := ![E00, E11]
  let φ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    CStarMatrix.krausLinearMap V
  have hφ_cp : IsLinearMapCP φ :=
    (isLinearMapCP_iff_choiMatrix_nonneg φ).mpr (CStarMatrix.krausMap V).choiMatrix_nonneg
  have hφ_mem : φ ∈ cpConstrainedSet S ⊥ φ :=
    mem_cpConstrainedSet_iff.mpr ⟨hφ_cp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hφ_E01 : φ E01 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [φ, V, E01, E00, E11, CStarMatrix.krausLinearMap_apply, Fin.sum_univ_two,
        CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.stdBasis_apply]
  let Ψ₁ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (2 : ℝ) • CStarMatrix.krausLinearMap (fun _ : Fin 1 ↦ E00)
  let Ψ₂ : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    (2 : ℝ) • CStarMatrix.krausLinearMap (fun _ : Fin 1 ↦ E11)
  have hΨ₁_E01 : Ψ₁ E01 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Ψ₁, E01, E00, CStarMatrix.krausLinearMap_apply,
        CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.stdBasis_apply]
  have hΨ₂_E01 : Ψ₂ E01 = 0 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Ψ₂, E01, E11, CStarMatrix.krausLinearMap_apply,
        CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.stdBasis_apply]
  have hΨ₁_mem : Ψ₁ ∈ cpConstrainedSet S ⊥ φ := by
    refine mem_cpConstrainedSet_iff.mpr
      ⟨((isLinearMapCP_iff_choiMatrix_nonneg _).mpr
        (CStarMatrix.krausMap (fun _ : Fin 1 ↦ E00)).choiMatrix_nonneg).smul (by norm_num),
        fun A hA ↦ ?_, fun B hB ↦ by rw [Submodule.mem_bot] at hB; subst hB; simp⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
    simp [hΨ₁_E01, hφ_E01]
  have hΨ₂_mem : Ψ₂ ∈ cpConstrainedSet S ⊥ φ := by
    refine mem_cpConstrainedSet_iff.mpr
      ⟨((isLinearMapCP_iff_choiMatrix_nonneg _).mpr
        (CStarMatrix.krausMap (fun _ : Fin 1 ↦ E11)).choiMatrix_nonneg).smul (by norm_num),
        fun A hA ↦ ?_, fun B hB ↦ by rw [Submodule.mem_bot] at hB; subst hB; simp⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
    simp [hΨ₂_E01, hφ_E01]
  have hseg : φ ∈ openSegment ℝ Ψ₁ Ψ₂ := by
    rw [mem_openSegment_iff_div]
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    ext X a b
    fin_cases a <;> fin_cases b <;>
      simp [φ, Ψ₁, Ψ₂, V, E00, E11, CStarMatrix.krausLinearMap_apply, Fin.sum_univ_two,
        CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.stdBasis_apply,
        Complex.real_smul] <;> ring
  have hΨ₁_ne : Ψ₁ ≠ φ := by
    intro heq
    have h11 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 1 1)
      (congrArg (fun F ↦ F E11) heq)
    simp [Ψ₁, φ, V, E00, E11, CStarMatrix.krausLinearMap_apply, Fin.sum_univ_two,
      CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.stdBasis_apply] at h11
  have hnot_ext : φ ∉ (cpConstrainedSet S ⊥ φ).extremePoints ℝ := by
    intro hext
    exact hΨ₁_ne ((mem_extremePoints.mp hext).2 Ψ₁ hΨ₁_mem Ψ₂ hΨ₂_mem hseg).1
  refine ⟨S, φ, hφ_mem, hnot_ext, 2, V, fun _ ↦ rfl, fun {ι₁ ι₂} A _ hA_sa hA_span _ _ ↦ ?_⟩
  exfalso
  have hA_zero : ∀ k : ι₁, A k = 0 := by
    intro k
    have hk_mem : A k ∈ S := hA_span ▸ Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hk_mem
    have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (hA_sa k)
    rw [← hc] at h01
    simp only [CStarMatrix.star_apply, CStarMatrix.smul_apply, E01,
      CStarMatrix.stdBasis_apply, smul_eq_mul] at h01
    norm_num at h01
    rw [← hc, ← h01, zero_smul]
  have hspan_bot : Submodule.span ℂ (Set.range A) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    obtain ⟨f, rfl⟩ := hx
    simp [hA_zero]
  have hE01_mem : E01 ∈ (⊥ : Submodule ℂ (CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
    rw [← hspan_bot, hA_span]
    exact Submodule.mem_span_singleton_self E01
  have h01 := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M 0 1)
    ((Submodule.mem_bot (R := ℂ)).mp hE01_mem)
  simp [E01, CStarMatrix.stdBasis_apply] at h01

end ExtremeConstrained

/-! ### Choi's Extreme-Point Theorem and Landau–Streater Characterization -/

section ChoiAndLandauStreater

/-- **Choi's Extreme-Point Theorem**: A map $\phi \in CP[M_n, M_m; K]$ is an extreme point if and
only if it admits a Kraus representation $\phi(X) = \sum_{i=1}^r V_i^* X V_i$ with
$\sum_{i=1}^r V_i^* V_i = K$ such that $\{V_i^* V_j\}_{i,j}$ is `ℂ`-linearly independent. -/
theorem mem_extremePoints_cpFixedOneSet_iff
    {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (K : CStarMatrix m m ℂ) (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ) :
    φ ∈ (cpFixedOneSet n m K).extremePoints ℝ ↔
      ∃ (r : ℕ) (V : Fin r → CStarMatrix n m ℂ),
        (∀ X : CStarMatrix n n ℂ, φ X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        (∑ i : Fin r, (V i).conjTranspose * V i = K) ∧
        LinearIndependent ℂ (fun p : Fin r × Fin r ↦ (V p.1).conjTranspose * V p.2) := by
  classical
  have hS : ∀ A ∈ Submodule.span ℂ {(1 : CStarMatrix n n ℂ)}, star A ∈
      Submodule.span ℂ {(1 : CStarMatrix n n ℂ)} := by
    intro A hA
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
    exact Submodule.mem_span_singleton.mpr ⟨star c, by simp⟩
  have hT : ∀ B ∈ (⊥ : Submodule ℂ (CStarMatrix m m ℂ)), star B ∈ (⊥ : Submodule ℂ _) := by
    intro B hB
    rw [Submodule.mem_bot] at hB
    subst hB
    simp
  constructor
  · intro hext
    have hφ : φ ∈ cpFixedOneSet n m K := extremePoints_subset hext
    obtain ⟨hφ_cp, hφ_one⟩ := mem_cpFixedOneSet_iff.mp hφ
    rw [cpFixedOneSet_eq_cpConstrainedSet hφ] at hext
    have hφ' : φ ∈ cpConstrainedSet (Submodule.span ℂ {(1 : CStarMatrix n n ℂ)}) ⊥ φ :=
      mem_cpConstrainedSet_iff.mpr ⟨hφ_cp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    obtain ⟨r, V, hV_kraus, hspan⟩ :=
      (mem_extremePoints_cpConstrainedSet_iff hS hT hφ').mp hext
    have hindep := hspan (fun _ : Unit ↦ (1 : CStarMatrix n n ℂ))
      (Empty.elim : Empty → CStarMatrix m m ℂ)
      (fun _ ↦ by simp [IsSelfAdjoint])
      (by simp)
      (fun l ↦ Empty.elim l)
      (by simp)
    have hindep' : LinearIndependent ℂ (fun p : Fin r × Fin r ↦ (V p.1).conjTranspose * V p.2) := by
      rw [Fintype.linearIndependent_iff] at hindep ⊢
      intro c hc p
      refine hindep c ?_ p
      refine Prod.ext (funext fun _ ↦ ?_) (funext fun l ↦ Empty.elim l)
      rw [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply]
      simpa only [Pi.smul_apply, cstar_mul_one] using hc
    have hK : ∑ i : Fin r, (V i).conjTranspose * V i = K := by
      simpa [hV_kraus 1, cstar_mul_one] using hφ_one
    exact ⟨r, V, hV_kraus, hK, hindep'⟩
  · rintro ⟨r, V, hV_kraus, hK, hindep⟩
    have hφ_eq : φ = CStarMatrix.krausLinearMap V := LinearMap.ext hV_kraus
    have hφ : φ ∈ cpFixedOneSet n m K := by
      refine mem_cpFixedOneSet_iff.mpr ⟨(isLinearMapCP_iff_choiMatrix_nonneg φ).mpr ?_, ?_⟩
      · rw [hφ_eq]; exact (CStarMatrix.krausMap V).choiMatrix_nonneg
      · simpa [hV_kraus 1, cstar_mul_one] using hK
    obtain ⟨hφ_cp, _⟩ := mem_cpFixedOneSet_iff.mp hφ
    rw [cpFixedOneSet_eq_cpConstrainedSet hφ]
    have hφ' : φ ∈ cpConstrainedSet (Submodule.span ℂ {(1 : CStarMatrix n n ℂ)}) ⊥ φ :=
      mem_cpConstrainedSet_iff.mpr ⟨hφ_cp, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
    refine (mem_extremePoints_cpConstrainedSet_iff.{_, _, 0, 0} hS hT hφ').mpr
      ⟨r, V, hV_kraus, ?_⟩
    intro ι₁ ι₂ A B _ hA_span _ _
    rw [Fintype.linearIndependent_iff] at hindep ⊢
    intro c hc p
    refine hindep c ?_ p
    have h1 : (1 : CStarMatrix n n ℂ) ∈ Submodule.span ℂ (Set.range A) := by
      rw [hA_span]
      exact Submodule.mem_span_singleton_self 1
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1
    obtain ⟨f, hf⟩ := h1
    have hsum :
        ∑ q : Fin r × Fin r, c q • ((V q.1).conjTranspose * (1 : CStarMatrix n n ℂ) * V q.2) =
          ∑ k ∈ f.support, f k • ∑ q : Fin r × Fin r,
            c q • ((V q.1).conjTranspose * A k * V q.2) := by
      rw [← hf, Finsupp.sum]
      simp_rw [cstar_mul_sum, cstar_sum_mul, CStarMatrix.mul_smul, CStarMatrix.smul_mul,
        Finset.smul_sum, smul_comm _ (f _)]
      rw [Finset.sum_comm]
    have hzero_k (k : ι₁) :
        ∑ q : Fin r × Fin r, c q • ((V q.1).conjTranspose * A k * V q.2) = 0 := by
      have hk := congrFun (congrArg Prod.fst hc) k
      rwa [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply] at hk
    simp only [hzero_k, smul_zero, Finset.sum_const_zero, cstar_mul_one] at hsum
    exact hsum

/-- **Landau–Streater Extreme-Point Theorem**: A unital, trace-preserving completely positive map
$\phi : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ is an extreme point of the set of unital CPTP maps
if and only if it admits a Kraus representation $\phi(X) = \sum_{i=1}^r V_i^* X V_i$ such that
$\{V_i^* V_j \oplus V_j V_i^*\}_{i,j}$ is `ℂ`-linearly independent. -/
theorem mem_extremePoints_unitalCPTPSet_iff
    {n : Type*} [Fintype n] [DecidableEq n]
    {φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ} (hφ : φ ∈ unitalCPTPSet n) :
    φ ∈ (unitalCPTPSet n).extremePoints ℝ ↔
      ∃ (r : ℕ) (V : Fin r → CStarMatrix n n ℂ),
        (∀ X : CStarMatrix n n ℂ, φ X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        LinearIndependent ℂ (fun p : Fin r × Fin r ↦
          ((V p.1).conjTranspose * V p.2, V p.2 * (V p.1).conjTranspose)) := by
  classical
  rw [unitalCPTPSet_eq_cpConstrainedSet n] at hφ ⊢
  have hS : ∀ A ∈ Submodule.span ℂ {(1 : CStarMatrix n n ℂ)}, star A ∈
      Submodule.span ℂ {(1 : CStarMatrix n n ℂ)} := by
    intro A hA
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hA
    exact Submodule.mem_span_singleton.mpr ⟨star c, by simp⟩
  constructor
  · intro hext
    obtain ⟨r, V, hV_kraus, hspan⟩ :=
      (mem_extremePoints_cpConstrainedSet_iff hS hS hφ).mp hext
    refine ⟨r, V, hV_kraus, ?_⟩
    have h1 := hspan (fun _ : Unit ↦ (1 : CStarMatrix n n ℂ))
      (fun _ : Unit ↦ (1 : CStarMatrix n n ℂ))
      (fun _ ↦ by simp [IsSelfAdjoint]) (by simp)
      (fun _ ↦ by simp [IsSelfAdjoint]) (by simp)
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro c hc p
    refine h1 c ?_ p
    refine Prod.ext (funext fun _ ↦ ?_) (funext fun _ ↦ ?_)
    · rw [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply]
      have hk := congrArg Prod.fst hc
      rw [sum_smul_prod_fst, Prod.fst_zero] at hk
      simpa only [Pi.smul_apply, mul_one] using hk
    · rw [sum_smul_prod_snd, Prod.snd_zero, Finset.sum_apply, Pi.zero_apply]
      have hl := congrArg Prod.snd hc
      rw [sum_smul_prod_snd, Prod.snd_zero] at hl
      simpa only [Pi.smul_apply, mul_one] using hl
  · rintro ⟨r, V, hV_kraus, hindep⟩
    refine (mem_extremePoints_cpConstrainedSet_iff.{_, _, 0, 0} hS hS hφ).mpr
      ⟨r, V, hV_kraus, ?_⟩
    intro ι₁ ι₂ A B _ hA_span _ hB_span
    rw [Fintype.linearIndependent_iff] at hindep ⊢
    intro c hc p
    have h1A : (1 : CStarMatrix n n ℂ) ∈ Submodule.span ℂ (Set.range A) := by
      rw [hA_span]; exact Submodule.mem_span_singleton_self 1
    have h1B : (1 : CStarMatrix n n ℂ) ∈ Submodule.span ℂ (Set.range B) := by
      rw [hB_span]; exact Submodule.mem_span_singleton_self 1
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1A h1B
    obtain ⟨fA, hfA⟩ := h1A
    obtain ⟨fB, hfB⟩ := h1B
    refine hindep c ?_ p
    refine Prod.ext ?_ ?_
    · rw [sum_smul_prod_fst, Prod.fst_zero]
      have hzero_k (k : ι₁) :
          ∑ q : Fin r × Fin r, c q • ((V q.1).conjTranspose * A k * V q.2) = 0 := by
        have hk := congrFun (congrArg Prod.fst hc) k
        rwa [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply] at hk
      have hsumA : ∑ q : Fin r × Fin r,
          c q • ((V q.1).conjTranspose * (1 : CStarMatrix n n ℂ) * V q.2) =
          ∑ k ∈ fA.support, fA k • ∑ q : Fin r × Fin r,
            c q • ((V q.1).conjTranspose * A k * V q.2) := by
        rw [← hfA, Finsupp.sum]
        simp_rw [cstar_mul_sum, cstar_sum_mul, CStarMatrix.mul_smul, CStarMatrix.smul_mul,
          Finset.smul_sum, smul_comm _ (fA _)]
        rw [Finset.sum_comm]
      simp only [hzero_k, smul_zero, Finset.sum_const_zero, mul_one] at hsumA
      exact hsumA
    · rw [sum_smul_prod_snd, Prod.snd_zero]
      have hzero_l (l : ι₂) :
          ∑ q : Fin r × Fin r, c q • (V q.2 * B l * (V q.1).conjTranspose) = 0 := by
        have hl := congrFun (congrArg Prod.snd hc) l
        rwa [sum_smul_prod_snd, Prod.snd_zero, Finset.sum_apply, Pi.zero_apply] at hl
      have hsumB : ∑ q : Fin r × Fin r,
          c q • (V q.2 * (1 : CStarMatrix n n ℂ) * (V q.1).conjTranspose) =
          ∑ l ∈ fB.support, fB l • ∑ q : Fin r × Fin r,
            c q • (V q.2 * B l * (V q.1).conjTranspose) := by
        rw [← hfB, Finsupp.sum]
        simp_rw [cstar_mul_sum, cstar_sum_mul, CStarMatrix.mul_smul, CStarMatrix.smul_mul,
          Finset.smul_sum, smul_comm _ (fB _)]
        rw [Finset.sum_comm]
      simp only [hzero_l, smul_zero, Finset.sum_const_zero, mul_one] at hsumB
      exact hsumB

/-- Unconditional form of the Landau–Streater extreme-point characterization including the unital
and trace-preserving Kraus normalizations $\sum_i V_i^* V_i = 1$ and $\sum_i V_i V_i^* = 1$. -/
theorem mem_extremePoints_unitalCPTPSet_iff'
    {n : Type*} [Fintype n] [DecidableEq n]
    (φ : CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix n n ℂ) :
    φ ∈ (unitalCPTPSet n).extremePoints ℝ ↔
      ∃ (r : ℕ) (V : Fin r → CStarMatrix n n ℂ),
        (∀ X : CStarMatrix n n ℂ, φ X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        (∑ i : Fin r, (V i).conjTranspose * V i = 1) ∧
        (∑ i : Fin r, V i * (V i).conjTranspose = 1) ∧
        LinearIndependent ℂ (fun p : Fin r × Fin r ↦
          ((V p.1).conjTranspose * V p.2, V p.2 * (V p.1).conjTranspose)) := by
  constructor
  · intro hext
    have hφ : φ ∈ unitalCPTPSet n := extremePoints_subset hext
    obtain ⟨hφ_cptp, hφ_one⟩ := mem_unitalCPTPSet_iff.mp hφ
    obtain ⟨_, hφ_tp⟩ := (isCPTP_iff _).mp hφ_cptp
    obtain ⟨r, V, hV_kraus, hindep⟩ := (mem_extremePoints_unitalCPTPSet_iff hφ).mp hext
    have hφ_eq : φ = CStarMatrix.krausLinearMap V := LinearMap.ext hV_kraus
    have h1 : ∑ i : Fin r, (V i).conjTranspose * V i = 1 := by
      simpa [hV_kraus 1] using hφ_one
    have h2 : ∑ i : Fin r, V i * (V i).conjTranspose = 1 := by
      have htp := (isTracePreserving_iff_hsAdjoint_one φ).mp hφ_tp
      rw [hφ_eq, hsAdjoint_krausLinearMap] at htp
      simpa using htp
    exact ⟨r, V, hV_kraus, h1, h2, hindep⟩
  · rintro ⟨r, V, hV_kraus, h1, h2, hindep⟩
    have hφ_eq : φ = CStarMatrix.krausLinearMap V := LinearMap.ext hV_kraus
    have hφ : φ ∈ unitalCPTPSet n := by
      rw [mem_unitalCPTPSet_iff, isCPTP_iff]
      refine ⟨⟨(isLinearMapCP_iff_choiMatrix_nonneg φ).mpr ?_, ?_⟩, ?_⟩
      · rw [hφ_eq]; exact (CStarMatrix.krausMap V).choiMatrix_nonneg
      · rw [isTracePreserving_iff_hsAdjoint_one, hφ_eq, hsAdjoint_krausLinearMap]
        simpa using h2
      · simpa [hV_kraus 1] using h1
    exact (mem_extremePoints_unitalCPTPSet_iff hφ).mpr ⟨r, V, hV_kraus, hindep⟩

end ChoiAndLandauStreater

/-! ### Extreme Points of Superchannel Extensions -/

section SuperchannelExtensions

/-- The flattened channel Choi operator subsystem $S(d, r)$ embedded into
$M_{d \times r}(\mathbb{C})$ via `CStarMatrix.blockNonUnitalStarAlgEquiv`. -/
def flatChannelChoiSystem (d r : Type*) [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r] :
    Submodule ℂ (CStarMatrix (d × r) (d × r) ℂ) :=
  (channelChoiSystem d r).carrier.comap
    ({ toFun := CStarMatrix.blockNonUnitalStarAlgEquiv.symm
       map_add' := fun A B ↦ map_add CStarMatrix.blockNonUnitalStarAlgEquiv.symm A B
       map_smul' := fun c A ↦ by
         simp only [RingHom.id_apply]
         exact map_smul CStarMatrix.blockNonUnitalStarAlgEquiv.symm c A } :
      CStarMatrix (d × r) (d × r) ℂ →ₗ[ℂ] CStarMatrix d d (CStarMatrix r r ℂ))

@[simp, grind =]
theorem mem_flatChannelChoiSystem_iff {d r : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] {A : CStarMatrix (d × r) (d × r) ℂ} :
    A ∈ flatChannelChoiSystem d r ↔
      CStarMatrix.blockNonUnitalStarAlgEquiv.symm A ∈ channelChoiSystem d r := by rfl

/-- The flattened channel Choi operator subsystem $S(d, r)$ is closed under `star`. -/
theorem flatChannelChoiSystem_star_closed {d r : Type*} [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] {A : CStarMatrix (d × r) (d × r) ℂ}
    (hA : A ∈ flatChannelChoiSystem d r) :
    star A ∈ flatChannelChoiSystem d r := by
  rw [mem_flatChannelChoiSystem_iff] at hA ⊢
  rw [map_star]
  exact (channelChoiSystem d r).star_mem' hA

/-- $S(d, r)$ is spanned over $\mathbb{C}$ by the flattened Choi matrices of quantum channels
(CPTP maps) $\phi : M_d(\mathbb{C}) \to M_r(\mathbb{C})$. -/
theorem flatChannelChoiSystem_eq_span_choi_isCPTP (d r : Type*) [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] :
    flatChannelChoiSystem d r =
      Submodule.span ℂ { A : CStarMatrix (d × r) (d × r) ℂ |
        ∃ φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ, IsCPTP φ ∧
          CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ) = A } := by
  apply le_antisymm
  · intro A hA
    rw [mem_flatChannelChoiSystem_iff] at hA
    obtain ⟨P₁, P₂, P₃, P₄, h1, h2, h3, h4, hp1, hp2, hp3, hp4, hdecomp⟩ :=
      exists_four_pos_decomp_of_isOperatorSystem (channelChoiSystem d r) hA
    have hpos_span : ∀ P : CStarMatrix d d (CStarMatrix r r ℂ),
        P ∈ channelChoiSystem d r → 0 ≤ P →
        CStarMatrix.blockNonUnitalStarAlgEquiv P ∈
          Submodule.span ℂ { B : CStarMatrix (d × r) (d × r) ℂ |
            ∃ φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ, IsCPTP φ ∧
              CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ) = B } := by
      intro P hP hP_nonneg
      by_cases hd : Nonempty d
      · obtain ⟨i₀⟩ := hd
        let c : ℂ := CStarMatrix.trace (P i₀ i₀)
        have hP_diag (k : d) : 0 ≤ P k k := by
          have hq := (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hP_nonneg) (Pi.single k 1)
          rw [Finset.sum_eq_single k] at hq
          · rw [Finset.sum_eq_single k] at hq
            · simpa using hq
            · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
            · intro hk; exact False.elim (hk (Finset.mem_univ k))
          · intro i _ hik
            rw [Finset.sum_eq_zero fun j _ ↦ by simp [Pi.single_eq_of_ne hik]]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        have hc_nonneg : 0 ≤ c := cstarTrace_nonneg_of_nonneg (hP_diag i₀)
        by_cases hc_zero : c = 0
        · have hP_zero : P = 0 := by
            have hdiag (k : d) : P k k = 0 := by
              rw [← cstarTrace_eq_zero_iff_of_nonneg (hP_diag k)]
              exact ((mem_channelChoiSystem_iff d r).mp hP).1 k i₀ |>.trans hc_zero
            have hflat_psd :
                (CStarMatrix.ofMatrix.symm
                  (CStarMatrix.blockNonUnitalStarAlgEquiv P)).PosSemidef :=
              CStarMatrix.nonneg_iff_posSemidef.mp
                ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff P).mpr hP_nonneg)
            ext i j α β
            let e_jβ : d × r → ℂ := Pi.single (j, β) 1
            have hdot0 : star e_jβ ⬝ᵥ
                (CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv P) *ᵥ e_jβ) =
                0 := by
              simp [e_jβ, dotProduct, Matrix.mulVec_single, Pi.single_apply, hdiag]
            have hquad := hflat_psd.dotProduct_mulVec_zero_iff.mp hdot0
            have hrow := congrFun hquad (i, α)
            simpa [e_jβ, Matrix.mulVec_single, Pi.single_apply] using hrow
          subst hP_zero
          simp
        · let Q : CStarMatrix d d (CStarMatrix r r ℂ) := c⁻¹ • P
          let φ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ := CStarMatrix.choiEquiv.symm Q
          have hchoi : CStarMatrix.choiMatrix φ = Q := CStarMatrix.choiEquiv.apply_symm_apply Q
          have hQ_nonneg : 0 ≤ Q := by
            have hc_re : 0 < c.re := lt_of_le_of_ne (Complex.nonneg_iff.mp hc_nonneg).1
              (fun h ↦ hc_zero (Complex.ext h.symm (Complex.nonneg_iff.mp hc_nonneg).2.symm))
            have hinv : 0 ≤ (c.re)⁻¹ := inv_nonneg.mpr (le_of_lt hc_re)
            have hc_eq : c = (c.re : ℂ) :=
              Complex.ext rfl ((Complex.nonneg_iff.mp hc_nonneg).2.symm.trans (by simp))
            have hsmul : Q = (c.re)⁻¹ • P :=
              calc Q = c⁻¹ • P := rfl
                _ = ((c.re : ℂ))⁻¹ • P := congrArg (fun z : ℂ ↦ z⁻¹ • P) hc_eq
                _ = (((c.re)⁻¹ : ℝ) : ℂ) • P :=
                  congrArg (fun z : ℂ ↦ z • P) (Complex.ofReal_inv c.re).symm
                _ = (c.re)⁻¹ • P := Complex.coe_smul (c.re)⁻¹ P
            rw [hsmul]
            exact smul_nonneg hinv hP_nonneg
          have hφ_cptp : IsCPTP φ := by
            rw [isCPTP_iff]
            refine ⟨(isLinearMapCP_iff_choiMatrix_nonneg φ).mpr (hchoi ▸ hQ_nonneg), ?_⟩
            rw [isTracePreserving_iff_choiMatrix, hchoi]
            ext i j
            rw [cstarBlockPartialTraceRight_apply, CStarMatrix.one_apply]
            by_cases hij : i = j
            · subst hij
              simp only [Q, CStarMatrix.smul_apply, CStarMatrix.trace_smul,
                ((mem_channelChoiSystem_iff d r).mp hP).1 i i₀, ite_true]
              exact inv_mul_cancel₀ hc_zero
            · simp only [Q, CStarMatrix.smul_apply, CStarMatrix.trace_smul,
                ((mem_channelChoiSystem_iff d r).mp hP).2 i j hij, smul_zero, hij, ite_false]
          have hQ_mem : CStarMatrix.blockNonUnitalStarAlgEquiv Q ∈
              Submodule.span ℂ { B : CStarMatrix (d × r) (d × r) ℂ |
                ∃ ψ : CStarMatrix d d ℂ →ₗ[ℂ] CStarMatrix r r ℂ, IsCPTP ψ ∧
                  CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix ψ) = B } :=
            Submodule.subset_span ⟨φ, hφ_cptp, by rw [hchoi]⟩
          have hP_eq : CStarMatrix.blockNonUnitalStarAlgEquiv P =
              c • CStarMatrix.blockNonUnitalStarAlgEquiv Q := by
            rw [← map_smul]; dsimp [Q]; rw [smul_smul, mul_inv_cancel₀ hc_zero, one_smul]
          rw [hP_eq]
          exact Submodule.smul_mem _ c hQ_mem
      · have hP_zero : P = 0 := by ext i; exact False.elim (hd ⟨i⟩)
        subst hP_zero; simp
    have hA_eq : A = CStarMatrix.blockNonUnitalStarAlgEquiv
        ((P₁ - P₂) + Complex.I • (P₃ - P₄)) := by
      rw [← hdecomp, CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply]
    rw [hA_eq, map_add, map_sub, map_smul, map_sub]
    exact Submodule.add_mem _
      (Submodule.sub_mem _ (hpos_span P₁ h1 hp1) (hpos_span P₂ h2 hp2))
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hpos_span P₃ h3 hp3) (hpos_span P₄ h4 hp4)))
  · rw [Submodule.span_le]
    rintro A ⟨φ, hφ, rfl⟩
    simp only [SetLike.mem_coe, mem_flatChannelChoiSystem_iff,
      CStarMatrix.blockNonUnitalStarAlgEquiv.symm_apply_apply]
    exact choiMatrix_mem_channelChoiSystem_of_isTracePreserving d r ((isCPTP_iff _).mp hφ).2

/-- The convex set of completely positive superchannel extensions
$\widetilde{S} : M_{d_1 \times r_1} \to M_{d_2 \times r_2}$ agreeing with a given linear map
$\widetilde{\Phi}$ on the flattened channel Choi operator system $S(d_1, r_1)$. -/
def superchannelChoiExtensions {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    (Φtilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    Set (CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :=
  { Stilde | IsLinearMapCP Stilde ∧
    ∀ A ∈ flatChannelChoiSystem d₁ r₁, Stilde A = Φtilde A }

@[simp, grind =]
theorem mem_superchannelChoiExtensions_iff {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    {Φtilde Stilde :
      CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ} :
    Stilde ∈ superchannelChoiExtensions Φtilde ↔
      IsLinearMapCP Stilde ∧ ∀ A ∈ flatChannelChoiSystem d₁ r₁, Stilde A = Φtilde A := by rfl

/-- The set of completely positive superchannel extensions of $\widetilde{\Phi}$ coincides with
$CP[M_{d_1 \times r_1}, M_{d_2 \times r_2}; S(d_1, r_1), \{0\}, \widetilde{\Phi}]$. -/
theorem superchannelChoiExtensions_eq_cpConstrainedSet {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    (Φtilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    superchannelChoiExtensions Φtilde =
      cpConstrainedSet (flatChannelChoiSystem d₁ r₁) ⊥ Φtilde := by
  ext Stilde
  simp [mem_superchannelChoiExtensions_iff, mem_cpConstrainedSet_iff]

/-- The set of completely positive superchannel extensions of $\widetilde{\Phi}$ is convex over
$\mathbb{R}$. -/
theorem convex_superchannelChoiExtensions {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    (Φtilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    Convex ℝ (superchannelChoiExtensions Φtilde) := by
  rw [superchannelChoiExtensions_eq_cpConstrainedSet]
  exact convex_cpConstrainedSet _ _ _

/-- Extreme-point characterization for completely positive superchannel extensions: a CP extension
$\widetilde{S}$ of $\widetilde{\Phi}|_{S(d_1, r_1)}$ is extreme if and only if it admits Kraus
operators $\{V_i\}$ such that for every self-adjoint spanning set $\{A_k\}_k$ of $S(d_1, r_1)$
(such as a spanning set of flattened Choi matrices of CPTP channels),
$\{\bigoplus_k V_i^* A_k V_j\}_{i,j}$ is `ℂ`-linearly independent. -/
theorem mem_extremePoints_superchannelChoiExtensions_iff {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    {Φtilde Stilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ}
    (hStilde : Stilde ∈ superchannelChoiExtensions Φtilde) :
    Stilde ∈ (superchannelChoiExtensions Φtilde).extremePoints ℝ ↔
      ∃ (r : ℕ) (V : Fin r → CStarMatrix (d₁ × r₁) (d₂ × r₂) ℂ),
        (∀ X : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
          Stilde X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        ∀ {ι₁ : Type*} (A : ι₁ → CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ),
          (∀ k : ι₁, IsSelfAdjoint (A k)) →
          Submodule.span ℂ (Set.range A) = flatChannelChoiSystem d₁ r₁ →
          LinearIndependent ℂ (fun p : Fin r × Fin r ↦
            fun k : ι₁ ↦ (V p.1).conjTranspose * A k * V p.2) := by
  rw [superchannelChoiExtensions_eq_cpConstrainedSet] at hStilde ⊢
  have hS : ∀ A ∈ flatChannelChoiSystem d₁ r₁, star A ∈ flatChannelChoiSystem d₁ r₁ :=
    fun _ hA ↦ flatChannelChoiSystem_star_closed hA
  have hT : ∀ B ∈ (⊥ : Submodule ℂ (CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)),
      star B ∈ (⊥ : Submodule ℂ _) := by
    intro B hB
    rw [Submodule.mem_bot] at hB
    subst hB
    simp
  constructor
  · intro hext
    obtain ⟨r, V, hV_kraus, hspan⟩ :=
      (mem_extremePoints_cpConstrainedSet_iff hS hT hStilde).mp hext
    refine ⟨r, V, hV_kraus, fun {ι₁} A hA_sa hA_span ↦ ?_⟩
    have hindep := hspan A (Empty.elim : Empty → CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
      hA_sa hA_span (fun l ↦ Empty.elim l) (by simp)
    rw [Fintype.linearIndependent_iff] at hindep ⊢
    intro c hc p
    refine hindep c ?_ p
    refine Prod.ext (funext fun k ↦ ?_) (funext fun l ↦ Empty.elim l)
    rw [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply]
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hc k
  · rintro ⟨r, V, hV_kraus, hA⟩
    refine (mem_extremePoints_cpConstrainedSet_iff.{_, _, _, 0} hS hT hStilde).mpr
      ⟨r, V, hV_kraus, ?_⟩
    intro ι₁ ι₂ A B hA_sa hA_span _ _
    have hindep := hA A hA_sa hA_span
    rw [Fintype.linearIndependent_iff] at hindep ⊢
    intro c hc p
    refine hindep c ?_ p
    have hk := congrArg Prod.fst hc
    rwa [sum_smul_prod_fst, Prod.fst_zero] at hk

/-- The convex set of trace-preserving completely positive superchannel extensions
$\widetilde{S} : M_{d_1 \times r_1} \to M_{d_2 \times r_2}$ agreeing with a given map
$\widetilde{\Phi}$ on the flattened channel Choi operator system $S(d_1, r_1)$ (which may be
empty in general). -/
def tpSuperchannelChoiExtensions {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    (Φtilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    Set (CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :=
  { Stilde | IsCPTP Stilde ∧
    ∀ A ∈ flatChannelChoiSystem d₁ r₁, Stilde A = Φtilde A }

@[simp, grind =]
theorem mem_tpSuperchannelChoiExtensions_iff {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    {Φtilde Stilde :
      CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ} :
    Stilde ∈ tpSuperchannelChoiExtensions Φtilde ↔
      IsCPTP Stilde ∧ ∀ A ∈ flatChannelChoiSystem d₁ r₁, Stilde A = Φtilde A := by rfl

/-- Given any reference extension
$\widetilde{S}_0 \in \mathrm{tpSuperchannelChoiExtensions}(\widetilde{\Phi})$, the set of
trace-preserving CP superchannel extensions coincides with
$CP[M_{d_1 \times r_1}, M_{d_2 \times r_2}; S(d_1, r_1), \mathrm{span}\{1\}, \widetilde{S}_0]$. -/
theorem tpSuperchannelChoiExtensions_eq_cpConstrainedSet {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [DecidableEq r₂]
    {Φtilde Stilde₀ :
      CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ}
    (hStilde₀ : Stilde₀ ∈ tpSuperchannelChoiExtensions Φtilde) :
    tpSuperchannelChoiExtensions Φtilde =
      cpConstrainedSet (flatChannelChoiSystem d₁ r₁)
        (Submodule.span ℂ {(1 : CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)}) Stilde₀ := by
  obtain ⟨h0_cptp, h0_S⟩ := mem_tpSuperchannelChoiExtensions_iff.mp hStilde₀
  obtain ⟨_, h0_tp⟩ := (isCPTP_iff _).mp h0_cptp
  ext Stilde
  simp only [mem_tpSuperchannelChoiExtensions_iff, isCPTP_iff, isTracePreserving_iff_hsAdjoint_one,
    mem_cpConstrainedSet_iff, Submodule.mem_span_singleton]
  have h0_one : hsAdjoint Stilde₀ 1 = 1 := (isTracePreserving_iff_hsAdjoint_one _).mp h0_tp
  refine ⟨fun ⟨⟨hcp, htp⟩, hS⟩ ↦ ⟨hcp, fun A hA ↦ (hS A hA).trans (h0_S A hA).symm,
      fun _ ⟨c, hc⟩ ↦ ?_⟩,
    fun ⟨hcp, hS, hT⟩ ↦ ⟨⟨hcp, ?_⟩, fun A hA ↦ (hS A hA).trans (h0_S A hA)⟩⟩
  · subst hc; simp [htp, h0_one]
  · simpa [h0_one] using hT 1 ⟨1, one_smul ℂ 1⟩

/-- The set of trace-preserving CP superchannel extensions of $\widetilde{\Phi}$ is convex over
$\mathbb{R}$. -/
theorem convex_tpSuperchannelChoiExtensions {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    (Φtilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    Convex ℝ (tpSuperchannelChoiExtensions Φtilde) := by
  intro Stilde₁ h₁ Stilde₂ h₂ a b ha hb hab
  obtain ⟨h₁_cptp, h₁_S⟩ := mem_tpSuperchannelChoiExtensions_iff.mp h₁
  obtain ⟨h₂_cptp, h₂_S⟩ := mem_tpSuperchannelChoiExtensions_iff.mp h₂
  refine mem_tpSuperchannelChoiExtensions_iff.mpr
    ⟨isCPTP_convex h₁_cptp h₂_cptp ha hb hab, fun A hA ↦ ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, h₁_S A hA, h₂_S A hA, ← add_smul,
    hab, one_smul]

/-- Extreme-point characterization for trace-preserving CP superchannel extensions: a
trace-preserving CP extension $\widetilde{S}$ of $\widetilde{\Phi}|_{S(d_1, r_1)}$ is extreme if
and only if it admits Kraus operators $\{V_i\}$ such that for every self-adjoint spanning set
$\{A_k\}_k$ of $S(d_1, r_1)$, $\{\bigoplus_k V_i^* A_k V_j \oplus V_j V_i^*\}_{i,j}$ is
`ℂ`-linearly independent. -/
theorem mem_extremePoints_tpSuperchannelChoiExtensions_iff {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    {Φtilde Stilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ}
    (hStilde : Stilde ∈ tpSuperchannelChoiExtensions Φtilde) :
    Stilde ∈ (tpSuperchannelChoiExtensions Φtilde).extremePoints ℝ ↔
      ∃ (r : ℕ) (V : Fin r → CStarMatrix (d₁ × r₁) (d₂ × r₂) ℂ),
        (∀ X : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
          Stilde X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        ∀ {ι₁ : Type*} (A : ι₁ → CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ),
          (∀ k : ι₁, IsSelfAdjoint (A k)) →
          Submodule.span ℂ (Set.range A) = flatChannelChoiSystem d₁ r₁ →
          LinearIndependent ℂ (fun p : Fin r × Fin r ↦
            (fun k : ι₁ ↦ (V p.1).conjTranspose * A k * V p.2,
             V p.2 * (V p.1).conjTranspose)) := by
  classical
  have heq := tpSuperchannelChoiExtensions_eq_cpConstrainedSet hStilde
  rw [heq] at hStilde ⊢
  have hS : ∀ A ∈ flatChannelChoiSystem d₁ r₁, star A ∈ flatChannelChoiSystem d₁ r₁ :=
    fun _ hA ↦ flatChannelChoiSystem_star_closed hA
  have hT : ∀ B ∈ Submodule.span ℂ {(1 : CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)},
      star B ∈ Submodule.span ℂ {(1 : CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)} := by
    intro B hB
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hB
    exact Submodule.mem_span_singleton.mpr ⟨star c, by simp⟩
  constructor
  · intro hext
    obtain ⟨r, V, hV_kraus, hspan⟩ :=
      (mem_extremePoints_cpConstrainedSet_iff hS hT hStilde).mp hext
    refine ⟨r, V, hV_kraus, fun {ι₁} A hA_sa hA_span ↦ ?_⟩
    have hindep := hspan A (fun _ : Unit ↦ (1 : CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ))
      hA_sa hA_span (fun _ ↦ by simp [IsSelfAdjoint]) (by simp)
    rw [Fintype.linearIndependent_iff] at hindep ⊢
    intro c hc p
    refine hindep c ?_ p
    refine Prod.ext (funext fun k ↦ ?_) (funext fun _ ↦ ?_)
    · rw [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply]
      have hk := congrFun (congrArg Prod.fst hc) k
      rw [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply] at hk
      exact hk
    · rw [sum_smul_prod_snd, Prod.snd_zero, Finset.sum_apply, Pi.zero_apply]
      have hl := congrArg Prod.snd hc
      rw [sum_smul_prod_snd, Prod.snd_zero] at hl
      simpa only [Pi.smul_apply, cstar_mul_one] using hl
  · rintro ⟨r, V, hV_kraus, hA⟩
    refine (mem_extremePoints_cpConstrainedSet_iff.{_, _, _, 0} hS hT hStilde).mpr
      ⟨r, V, hV_kraus, ?_⟩
    intro ι₁ ι₂ A B hA_sa hA_span _ hB_span
    have hindep := hA A hA_sa hA_span
    rw [Fintype.linearIndependent_iff] at hindep ⊢
    intro c hc p
    have h1B : (1 : CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) ∈ Submodule.span ℂ (Set.range B) := by
      rw [hB_span]; exact Submodule.mem_span_singleton_self 1
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1B
    obtain ⟨fB, hfB⟩ := h1B
    refine hindep c ?_ p
    refine Prod.ext (funext fun k ↦ ?_) ?_
    · rw [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply]
      have hk := congrFun (congrArg Prod.fst hc) k
      rw [sum_smul_prod_fst, Prod.fst_zero, Finset.sum_apply, Pi.zero_apply] at hk
      exact hk
    · rw [sum_smul_prod_snd, Prod.snd_zero]
      have hzero_l (l : ι₂) :
          ∑ q : Fin r × Fin r, c q • (V q.2 * B l * (V q.1).conjTranspose) = 0 := by
        have hl := congrFun (congrArg Prod.snd hc) l
        rwa [sum_smul_prod_snd, Prod.snd_zero, Finset.sum_apply, Pi.zero_apply] at hl
      have hsumB : ∑ q : Fin r × Fin r,
          c q • (V q.2 * (1 : CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) * (V q.1).conjTranspose) =
          ∑ l ∈ fB.support, fB l • ∑ q : Fin r × Fin r,
            c q • (V q.2 * B l * (V q.1).conjTranspose) := by
        rw [← hfB, Finsupp.sum]
        simp_rw [cstar_mul_sum, cstar_sum_mul, CStarMatrix.mul_smul, CStarMatrix.smul_mul,
          Finset.smul_sum, smul_comm _ (fB _)]
        rw [Finset.sum_comm]
      simp only [hzero_l, smul_zero, Finset.sum_const_zero, cstar_mul_one] at hsumB
      exact hsumB

end SuperchannelExtensions

end Papers.arxiv_2210_00370
