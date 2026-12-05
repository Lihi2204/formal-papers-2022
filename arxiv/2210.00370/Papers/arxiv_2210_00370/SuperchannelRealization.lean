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

public import Papers.arxiv_2210_00370.ExtremePoints
public import Papers.arxiv_2210_00370.SuperchannelExtension
public import Papers.arxiv_2210_00370.UnitarySuperchannels

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Pre/Post-Processing Realization, Auxiliary Dimension, and Extremal Extensions

Formalization of the pre/post-processing realization theorem for quantum superchannels and QSCs,
auxiliary dimension dependence and convexity/extremality on the `2lads` non-unique extensions, and
extremality of unitary superchannels from Section 4 of Pádraig C. Daly, *Axiomatic Approach to
Quantum Superchannels* (`arXiv:2210.00370v1`), verified under standard Lean axioms.

## Main declarations

- `superchannelPreChoi_eq_card_smul_choiFlat`, `rank_superchannelPreChoi_eq_rank_choiFlat`,
  `one_le_rank_superchannelPreChoi`: exact identity
  $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}} =
  |r_1| \cdot \mathrm{choiFlat}(\mathcal{N})$,
  equality of ranks $e = \mathrm{rank}(\mathrm{choiFlat}(\mathcal{N}))$, and dimension bounds
  $1 \le e \le |d_1| |d_2|$.
- `exists_pre_post_channels_of_isQuantumSuperchannel`, `exists_pre_post_channels_of_isQSC`:
  pre/post-processing realization
  $S(\phi) = \psi_{\mathrm{post}} \circ (\phi \otimes \mathrm{id}_e) \circ \psi_{\mathrm{pre}}$
  with isometric CPTP channel $\psi_{\mathrm{pre}}$ and CPTP channel $\psi_{\mathrm{post}}$ on
  ancilla dimension $e = \mathrm{rank}(\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}})$.
- `convex_isQuantumSuperchannel`, `qscSuperchannelExtensions`, `convex_qscSuperchannelExtensions`,
  `mem_extremePoints_qscSuperchannelExtensions_of_flatChoiLift`,
  `mem_extremePoints_qscSuperchannelExtensions_iff`,
  `mem_extremePoints_qscSuperchannelExtensions_iff_kraus`: convexity of quantum superchannels and
  QSC extensions, and bidirectional extreme-point equivalence and Kraus characterization on
  `qscSuperchannelExtensions`.
- `choiFlat_flatChoiLift_nonUniqueExt1`, `choiFlat_flatChoiLift_nonUniqueExt2`,
  `superchannelPreChoi_flatChoiLift_nonUniqueExt1`,
  `superchannelPreChoi_flatChoiLift_nonUniqueExt2`,
  `rank_superchannelPreChoi_flatChoiLift_nonUniqueExt1`,
  `rank_superchannelPreChoi_flatChoiLift_nonUniqueExt2`,
  `choiFlat_convex_comb_nonUniqueExt`, `superchannelPreChoi_convex_comb_nonUniqueExt`,
  `rank_superchannelPreChoi_convex_comb_nonUniqueExt`: explicit Choi matrices and auxiliary-rank
  jump from $1$ to $2$ on convex combinations of the `2lads` extensions.
- `flatChoiLift_nonUniqueExt1_mem_extremePoints`,
  `flatChoiLift_nonUniqueExt2_mem_extremePoints`,
  `nonUniqueExt1_mem_extremePoints_qscSuperchannelExtensions`,
  `nonUniqueExt2_mem_extremePoints_qscSuperchannelExtensions`: extremality of the minimal-rank
  `2lads` extensions in `superchannelChoiExtensions` and `qscSuperchannelExtensions`.
- `unitaryConj_mem_extremePoints_superchannelChoiExtensions`,
  `unitaryConj_kronecker_mem_extremePoints_qscSuperchannelExtensions`,
  `exists_pre_post_channels_fin_two`, `exists_extreme_qscSuperchannelExtension_fin_two`,
  `exists_unitaryConj_mem_extremePoints_fin_two`: extremality of unitary superchannels and concrete
  `Fin 2` non-vacuity witnesses.

## Source correspondence

Formalizes `main.tex` (`arXiv:2210.00370v1`), Section 4:
- Lines 331–343: pre/post-processing realization theorem for quantum superchannels and QSCs via
  Eq. `(1)` (`\label{1}`) and Theorem `\label{2.7}`.
- Lines 345–385: explicit Choi matrices and $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2}$ rank computations
  ($1$ vs $2$) on the extensions from `\label{2lads}`, convexity, and extremality of the
  minimal-dimension extensions.
- Line 465: extremality of unitary superchannels via Theorem `\label{extreme}`.

-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Kronecker Matrix MatrixOrder TensorProduct

namespace Papers.arxiv_2210_00370

/-! ### Pre/Post-Processing Realization of Quantum Superchannels and QSCs -/

section PrePostRealization

/-- The double partial trace $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}}$ equals
$|r_1|$ times the flattened Choi matrix of the partial-trace intertwiner $\mathcal{N}$. -/
theorem superchannelPreChoi_eq_card_smul_choiFlat
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    (S_tilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    (N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ)
    (hN : ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
      cstarPartialTraceRight (S_tilde C) = N (cstarPartialTraceRight C)) :
    superchannelPreChoi S_tilde = (Fintype.card r₁ : ℂ) • choiFlat d₁ d₂ N := by
  ext p q
  rw [superchannelPreChoi_eq_of_partialTraceRight_eq S_tilde N hN p q, Matrix.smul_apply,
    smul_eq_mul, choiFlat_apply]

/-- For a quantum superchannel $S$ and its partial-trace intertwiner $\mathcal{N}$,
$\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}} = |r_1| \cdot \mathrm{choiFlat}(\mathcal{N})$
and hence their matrix ranks coincide whenever $r_1$ is nonempty. -/
theorem rank_superchannelPreChoi_eq_rank_choiFlat
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂] [Nonempty r₁]
    (S_tilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    (N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ)
    (hN : ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
      cstarPartialTraceRight (S_tilde C) = N (cstarPartialTraceRight C)) :
    (superchannelPreChoi S_tilde).rank = (choiFlat d₁ d₂ N).rank := by
  rw [superchannelPreChoi_eq_card_smul_choiFlat S_tilde N hN]
  have hr₁ : (Fintype.card r₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hr₁)

/-- For any quantum superchannel on nonempty finite systems, the canonical auxiliary dimension
$e = \mathrm{rank}(\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}})$ satisfies
$1 \le e \le |d_1| \cdot |d_2|$. -/
theorem one_le_rank_superchannelPreChoi
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [Nonempty r₁] [Nonempty d₂]
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : IsQuantumSuperchannel S) :
    1 ≤ (superchannelPreChoi (flatChoiLift d₁ r₁ d₂ r₂ S)).rank ∧
      (superchannelPreChoi (flatChoiLift d₁ r₁ d₂ r₂ S)).rank ≤
        Fintype.card d₁ * Fintype.card d₂ := by
  refine ⟨?_, rank_superchannelPreChoi_le_card_mul (flatChoiLift d₁ r₁ d₂ r₂ S)⟩
  obtain ⟨N, hN_cp, hN_one, hN_pt⟩ :=
    exists_unital_cp_partialTrace_eq_of_isQuantumSuperchannel hS
  rw [rank_superchannelPreChoi_eq_rank_choiFlat (flatChoiLift d₁ r₁ d₂ r₂ S) N hN_pt]
  obtain ⟨A, _, hN_kraus⟩ := exists_minimal_kraus_rank_choiFlat hN_cp
  refine Nat.pos_of_ne_zero fun hrank ↦ ?_
  have hN_zero : N 1 = 0 := by
    rw [hN_kraus, CStarMatrix.krausLinearMap_apply]
    exact Finset.sum_eq_zero fun s _ ↦ Fin.elim0 (hrank ▸ s)
  rw [hN_one] at hN_zero
  obtain ⟨i₀⟩ := ‹Nonempty d₂›
  have h10 := congrArg (fun M : CStarMatrix d₂ d₂ ℂ ↦ M i₀ i₀) hN_zero
  simp at h10

private lemma linearIndependent_blockDiagKraus
    {ι d₁ r₁ d₂ : Type*} [Finite ι] [Finite r₁] [DecidableEq r₁]
    (A : ι → CStarMatrix d₁ d₂ ℂ) (hA : LinearIndependent ℂ A) :
    LinearIndependent ℂ
      (fun q : ι × r₁ ↦ (CStarMatrix.ofMatrix fun (p : d₁ × r₁) (i₂ : d₂) ↦
        if q.2 = p.2 then A q.1 p.1 i₂ else 0 : CStarMatrix (d₁ × r₁) d₂ ℂ)) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype r₁
  let M : ι × r₁ → CStarMatrix (d₁ × r₁) d₂ ℂ := fun q ↦
    CStarMatrix.ofMatrix fun p i₂ ↦ if q.2 = p.2 then A q.1 p.1 i₂ else 0
  have hM_ev (α : ι) (γ γ' : r₁) (i₁ : d₁) (i₂ : d₂) :
      M (α, γ) (i₁, γ') i₂ = if γ = γ' then A α i₁ i₂ else 0 := rfl
  change LinearIndependent ℂ M
  rw [Fintype.linearIndependent_iff] at hA ⊢
  intro g hg ⟨α₀, γ₀⟩
  have hslice : ∑ α : ι, g (α, γ₀) • A α = 0 := by
    ext i₁ i₂
    have h0 := congrArg (fun Z : CStarMatrix (d₁ × r₁) d₂ ℂ ↦ Z (i₁, γ₀) i₂) hg
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
      CStarMatrix.zero_apply, Fintype.sum_prod_type] at h0 ⊢
    rw [← h0, Finset.sum_comm, Finset.sum_eq_single γ₀]
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hM_ev, ite_eq_left rfl]
    · intro γ _ hγ
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      change g (α, γ) * M (α, γ) (i₁, γ₀) i₂ = 0
      rw [hM_ev, ite_eq_right hγ, mul_zero]
    · intro hγ₀; exact False.elim (hγ₀ (Finset.mem_univ γ₀))
  exact hA (fun α ↦ g (α, γ₀)) hslice α₀

private lemma isTracePreserving_of_kraus_sum_mul_conjTranspose_eq_one
    {κ m n : Type*} [Fintype κ] [Fintype m] [DecidableEq m] [Fintype n]
    (D : κ → CStarMatrix m n ℂ)
    (hD : ∑ p : κ, D p * (D p).conjTranspose = 1) :
    QuantumInformation.IsTracePreserving (CStarMatrix.krausLinearMap D) := by
  classical
  rw [isTracePreserving_iff_hsAdjoint_one, hsAdjoint_krausLinearMap]
  simp_rw [cstar_mul_one]
  exact hD

private lemma kraus_partialTraceRight_eq
    {d₁ r₁ d₂ r₂ κ : Type*} [Fintype d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype r₂] [Fintype κ]
    (S_tilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    (N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ)
    (hN_pt : ∀ C, cstarPartialTraceRight (S_tilde C) = N (cstarPartialTraceRight C))
    {e : ℕ} (A : Fin e → CStarMatrix d₁ d₂ ℂ)
    (hN_kraus : N = CStarMatrix.krausLinearMap A)
    (W : κ → CStarMatrix (d₁ × r₁) (d₂ × r₂) ℂ)
    (hW_eq : ∀ X, S_tilde X = ∑ p : κ, (W p).conjTranspose * X * W p) :
    CStarMatrix.krausLinearMap
        (fun q : κ × r₂ ↦ CStarMatrix.ofMatrix fun a i₂ ↦ W q.1 a (i₂, q.2)) =
      CStarMatrix.krausLinearMap
        (fun q : Fin e × r₁ ↦
          CStarMatrix.ofMatrix fun p i₂ ↦ if q.2 = p.2 then A q.1 p.1 i₂ else 0) := by
  classical
  let L : κ × r₂ → CStarMatrix (d₁ × r₁) d₂ ℂ := fun q ↦
    CStarMatrix.ofMatrix fun a i₂ ↦ W q.1 a (i₂, q.2)
  let M : Fin e × r₁ → CStarMatrix (d₁ × r₁) d₂ ℂ := fun q ↦
    CStarMatrix.ofMatrix fun p i₂ ↦ if q.2 = p.2 then A q.1 p.1 i₂ else 0
  have hM_ev (α : Fin e) (γ γ' : r₁) (i₁ : d₁) (x₂ : d₂) :
      M (α, γ) (i₁, γ') x₂ = if γ = γ' then A α i₁ x₂ else 0 := rfl
  change CStarMatrix.krausLinearMap L = CStarMatrix.krausLinearMap M
  ext C i₂ j₂
  have hpt : cstarPartialTraceRight (S_tilde C) i₂ j₂ = N (cstarPartialTraceRight C) i₂ j₂ :=
    congrArg (fun Z : CStarMatrix d₂ d₂ ℂ ↦ Z i₂ j₂) (hN_pt C)
  have hLHS : cstarPartialTraceRight (S_tilde C) i₂ j₂ = CStarMatrix.krausLinearMap L C i₂ j₂ := by
    rw [cstarPartialTraceRight_apply, hW_eq C, CStarMatrix.krausLinearMap_apply]
    simp only [CStarMatrix.sum_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
    rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
  have hRHS : N (cstarPartialTraceRight C) i₂ j₂ = CStarMatrix.krausLinearMap M C i₂ j₂ := by
    rw [hN_kraus, CStarMatrix.krausLinearMap_apply, CStarMatrix.krausLinearMap_apply]
    simp only [CStarMatrix.sum_apply, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      cstarPartialTraceRight_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hL1 :
        ∑ j₁ : d₁, (∑ i₁ : d₁, star (A α i₁ i₂) * ∑ γ : r₁, C (i₁, γ) (j₁, γ)) * A α j₁ j₂ =
        ∑ γ : r₁, ∑ j₁ : d₁,
          (∑ i₁ : d₁, star (A α i₁ i₂) * C (i₁, γ) (j₁, γ)) * A α j₁ j₂ := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      trans ∑ j₁ : d₁, ∑ γ : r₁, ∑ i₁ : d₁,
          star (A α i₁ i₂) * C (i₁, γ) (j₁, γ) * A α j₁ j₂
      · refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_comm
      · rw [Finset.sum_comm]
    rw [hL1]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single γ]
    · refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [hM_ev, ite_eq_left rfl]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single γ]
      · refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        rw [hM_ev, ite_eq_left rfl]
      · intro γ₁ _ hγ₁
        exact Finset.sum_eq_zero fun i₁ _ ↦ by
          rw [hM_ev, ite_eq_right hγ₁.symm, star_zero, zero_mul]
      · intro hγ; exact False.elim (hγ (Finset.mem_univ γ))
    · intro γ₂ _ hγ₂
      exact Finset.sum_eq_zero fun j₁ _ ↦ by rw [hM_ev, ite_eq_right hγ₂.symm, mul_zero]
    · intro hγ; exact False.elim (hγ (Finset.mem_univ γ))
  exact hLHS.symm.trans (hpt.trans hRHS)

private lemma pre_post_realization_eq
    {d₁ r₁ d₂ r₂ κ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [Fintype κ]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ))
    {e : ℕ} (A : Fin e → CStarMatrix d₁ d₂ ℂ)
    (W : κ → CStarMatrix (d₁ × r₁) (d₂ × r₂) ℂ) (U : Matrix (κ × r₂) (Fin e × r₁) ℂ)
    (hW_eq : ∀ X, flatChoiLift d₁ r₁ d₂ r₂ S X = ∑ p : κ, (W p).conjTranspose * X * W p)
    (hW_factor : ∀ p i₁ γ i₂ β, W p (i₁, γ) (i₂, β) = ∑ α : Fin e, U (p, β) (α, γ) * A α i₁ i₂)
    (V : CStarMatrix (d₁ × Fin e) d₂ ℂ) (hV : ∀ i₁ α i₂, V (i₁, α) i₂ = star (A α i₁ i₂))
    (ψ_pre : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix (d₁ × Fin e) (d₁ × Fin e) ℂ)
    (hψ_pre : ∀ ρ, ψ_pre ρ = V * ρ * V.conjTranspose)
    (D : κ → CStarMatrix (r₁ × Fin e) r₂ ℂ) (hD : ∀ p γ α β, D p (γ, α) β = U (p, β) (α, γ))
    (ψ_post : CStarMatrix (r₁ × Fin e) (r₁ × Fin e) ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)
    (hψ_post : ψ_post = CStarMatrix.krausLinearMap D)
    (φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) :
    S φ = ψ_post.comp ((linearMapTensor φ
      (LinearMap.id : Module.End ℂ (CStarMatrix (Fin e) (Fin e) ℂ))).comp ψ_pre) := by
  classical
  apply (CStarMatrix.choiEquiv (n := d₂) (A := CStarMatrix r₂ r₂ ℂ)).injective
  ext i₂ j₂ β₁ β₂
  let C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ :=
    CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ)
  have hC_ev (i₁ j₁ : d₁) (γ₁ γ₂ : r₁) :
      C (i₁, γ₁) (j₁, γ₂) = φ (CStarMatrix.stdBasis i₁ j₁) γ₁ γ₂ := rfl
  have hLHS : CStarMatrix.choiEquiv (S φ) i₂ j₂ β₁ β₂ =
      flatChoiLift d₁ r₁ d₂ r₂ S C (i₂, β₁) (j₂, β₂) := by
    have hf := flatChoiLift_choiMatrix S φ
    change CStarMatrix.choiMatrix (S φ) i₂ j₂ β₁ β₂ = _
    rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_apply (CStarMatrix.choiMatrix (S φ))
      (i₂, β₁) (j₂, β₂), ← hf]
  let term (p : κ) (x : ((d₁ × r₁) × (d₁ × r₁)) × (Fin e × Fin e)) : ℂ :=
    star (U (p, β₁) (x.2.1, x.1.1.2)) *
      (star (A x.2.1 x.1.1.1 i₂) * A x.2.2 x.1.2.1 j₂ *
        φ (CStarMatrix.stdBasis x.1.1.1 x.1.2.1) x.1.1.2 x.1.2.2) *
      U (p, β₂) (x.2.2, x.1.2.2)
  let e₆ : ((d₁ × r₁) × (d₁ × r₁)) × (Fin e × Fin e) ≃
      ((r₁ × Fin e) × (r₁ × Fin e)) × (d₁ × d₁) :=
    { toFun := fun ⟨⟨⟨i₁, γ₁⟩, ⟨j₁, γ₂⟩⟩, ⟨α, α'⟩⟩ ↦ ⟨⟨⟨γ₂, α'⟩, ⟨γ₁, α⟩⟩, ⟨i₁, j₁⟩⟩
      invFun := fun ⟨⟨⟨γ₂, α'⟩, ⟨γ₁, α⟩⟩, ⟨i₁, j₁⟩⟩ ↦ ⟨⟨⟨i₁, γ₁⟩, ⟨j₁, γ₂⟩⟩, ⟨α, α'⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, _⟩⟩ ↦ rfl }
  have hLHS_exp : flatChoiLift d₁ r₁ d₂ r₂ S C (i₂, β₁) (j₂, β₂) =
      ∑ p : κ, ∑ x : ((d₁ × r₁) × (d₁ × r₁)) × (Fin e × Fin e), term p x := by
    rw [hW_eq C, CStarMatrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [CStarMatrix.mul_apply]
    simp_rw [CStarMatrix.mul_apply, Finset.sum_mul, CStarMatrix.conjTranspose_apply, hW_factor,
      star_sum, star_mul, hC_ev]
    calc ∑ p₂ : d₁ × r₁, ∑ p₁ : d₁ × r₁,
          (∑ α : Fin e, star (A α p₁.1 i₂) * star (U (p, β₁) (α, p₁.2))) *
            φ (CStarMatrix.stdBasis p₁.1 p₂.1) p₁.2 p₂.2 *
            ∑ α' : Fin e, U (p, β₂) (α', p₂.2) * A α' p₂.1 j₂
        = ∑ p₂ : d₁ × r₁, ∑ p₁ : d₁ × r₁, ∑ α : Fin e, ∑ α' : Fin e,
            term p ((p₁, p₂), (α, α')) := by
          refine Finset.sum_congr rfl fun p₂ _ ↦ Finset.sum_congr rfl fun p₁ _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun α' _ ↦ ?_
          dsimp only [term]; ring
      _ = ∑ p₁ : d₁ × r₁, ∑ p₂ : d₁ × r₁, ∑ α : Fin e, ∑ α' : Fin e,
            term p ((p₁, p₂), (α, α')) := Finset.sum_comm
      _ = ∑ x : ((d₁ × r₁) × (d₁ × r₁)) × (Fin e × Fin e), term p x := by
          symm
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
          rw [Fintype.sum_prod_type]
  have hpre (i₁ j₁ : d₁) (α α' : Fin e) :
      ψ_pre (CStarMatrix.stdBasis i₂ j₂) (i₁, α) (j₁, α') = star (A α i₁ i₂) * A α' j₁ j₂ := by
    rw [hψ_pre, CStarMatrix.mul_apply, Finset.sum_eq_single j₂]
    · rw [CStarMatrix.mul_apply, Finset.sum_eq_single i₂]
      · simp [hV, CStarMatrix.stdBasis_apply]
      · intro x _ hxi; simp [CStarMatrix.stdBasis_apply, hxi.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i₂))
    · intro y _ hyj
      rw [CStarMatrix.mul_apply]
      have h0 : ∑ x : d₂, V (i₁, α) x * CStarMatrix.stdBasis i₂ j₂ x y = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by simp [CStarMatrix.stdBasis_apply, hyj.symm]
      rw [h0, zero_mul]
    · intro hj; exact False.elim (hj (Finset.mem_univ j₂))
  have hmid (q₁ q₂ : r₁ × Fin e) :
      linearMapTensor φ LinearMap.id (ψ_pre (CStarMatrix.stdBasis i₂ j₂)) q₁ q₂ =
        ∑ i₁ : d₁, ∑ j₁ : d₁,
          star (A q₁.2 i₁ i₂) * A q₂.2 j₁ j₂ * φ (CStarMatrix.stdBasis i₁ j₁) q₁.1 q₂.1 := by
    rw [linearMapTensor_apply]
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, cstarKronecker_apply,
      LinearMap.id_apply, CStarMatrix.stdBasis_apply]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_eq_single q₁.2]
    · rw [Finset.sum_eq_single q₂.2]
      · simp [hpre]
      · intro β' _ hβ'; simp [hβ']
      · intro hα'; exact False.elim (hα' (Finset.mem_univ q₂.2))
    · intro β _ hβ
      exact Finset.sum_eq_zero fun β' _ ↦ by simp [hβ]
    · intro hα; exact False.elim (hα (Finset.mem_univ q₁.2))
  have hRHS :
      CStarMatrix.choiEquiv
          (ψ_post.comp ((linearMapTensor φ
            (LinearMap.id : Module.End ℂ (CStarMatrix (Fin e) (Fin e) ℂ))).comp ψ_pre))
          i₂ j₂ β₁ β₂ =
        ∑ p : κ, ∑ y : ((r₁ × Fin e) × (r₁ × Fin e)) × (d₁ × d₁), term p (e₆.symm y) := by
    change ψ_post (linearMapTensor φ LinearMap.id (ψ_pre (CStarMatrix.stdBasis i₂ j₂))) β₁ β₂ = _
    rw [hψ_post, CStarMatrix.krausLinearMap_apply, CStarMatrix.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [CStarMatrix.mul_apply]
    simp_rw [CStarMatrix.mul_apply, Finset.sum_mul, CStarMatrix.conjTranspose_apply, hD, hmid,
      Finset.mul_sum, Finset.sum_mul]
    trans ∑ q₂ : r₁ × Fin e, ∑ q₁ : r₁ × Fin e, ∑ i₁ : d₁, ∑ j₁ : d₁,
        term p (e₆.symm ((q₂, q₁), (i₁, j₁)))
    · rfl
    · symm
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
      rw [Fintype.sum_prod_type]
  rw [hLHS, hLHS_exp, hRHS]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact Fintype.sum_equiv e₆ (term p) (fun y ↦ term p (e₆.symm y)) fun x ↦ by
    rw [e₆.symm_apply_apply]

/-- **Pre/Post-Processing Realization of Quantum Superchannels**: every quantum superchannel
$S : \mathcal{L}(M_{d_1}, M_{r_1}) \to \mathcal{L}(M_{d_2}, M_{r_2})$ with nonempty $r_1, d_2$
admits an ancilla dimension
$e = \mathrm{rank}(\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}})$
with $1 \le e \le |d_1| \cdot |d_2|$, an isometry
$V \in M_{(d_1 \times \mathrm{Fin}\,e) \times d_2}$
inducing an isometric CPTP pre-processing channel $\psi_{\mathrm{pre}}(\rho) = V \rho V^*$, and a
CPTP post-processing channel $\psi_{\mathrm{post}} : M_{r_1 \times \mathrm{Fin}\,e} \to M_{r_2}$
such that $S(\phi) = \psi_{\mathrm{post}} \circ (\phi \otimes \mathrm{id}_e) \circ
\psi_{\mathrm{pre}}$ for all $\phi \in \mathcal{L}(M_{d_1}, M_{r_1})$. -/
theorem exists_pre_post_channels_of_isQuantumSuperchannel
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [Nonempty r₁] [Nonempty d₂]
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : IsQuantumSuperchannel S) :
    let e := (superchannelPreChoi (flatChoiLift d₁ r₁ d₂ r₂ S)).rank
    1 ≤ e ∧ e ≤ Fintype.card d₁ * Fintype.card d₂ ∧
    ∃ (V : CStarMatrix (d₁ × Fin e) d₂ ℂ)
      (ψ_pre : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix (d₁ × Fin e) (d₁ × Fin e) ℂ)
      (ψ_post : CStarMatrix (r₁ × Fin e) (r₁ × Fin e) ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ),
      V.conjTranspose * V = 1 ∧
      (∀ ρ : CStarMatrix d₂ d₂ ℂ, ψ_pre ρ = V * ρ * V.conjTranspose) ∧
      IsCPTP ψ_pre ∧
      IsCPTP ψ_post ∧
      ∀ φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ,
        S φ = ψ_post.comp ((linearMapTensor φ
          (LinearMap.id : Module.End ℂ (CStarMatrix (Fin e) (Fin e) ℂ))).comp ψ_pre) := by
  classical
  dsimp only
  set S_tilde := flatChoiLift d₁ r₁ d₂ r₂ S
  set e := (superchannelPreChoi S_tilde).rank
  obtain ⟨he_pos, he_le⟩ := one_le_rank_superchannelPreChoi hS
  obtain ⟨N, hN_cp, hN_one, hN_pt⟩ :=
    exists_unital_cp_partialTrace_eq_of_isQuantumSuperchannel hS
  have he_eq : e = (choiFlat d₁ d₂ N).rank :=
    rank_superchannelPreChoi_eq_rank_choiFlat S_tilde N hN_pt
  obtain ⟨A₀, hA₀_indep, hN_kraus₀⟩ := exists_minimal_kraus_rank_choiFlat hN_cp
  let σ : Fin e ≃ Fin (choiFlat d₁ d₂ N).rank := finCongr he_eq
  let A : Fin e → CStarMatrix d₁ d₂ ℂ := fun α ↦ A₀ (σ α)
  have hA_indep : LinearIndependent ℂ A := hA₀_indep.comp σ σ.injective
  have hN_kraus : N = CStarMatrix.krausLinearMap A := by
    rw [hN_kraus₀]
    ext X i₂ j₂
    simp only [CStarMatrix.krausLinearMap_apply, CStarMatrix.sum_apply, A]
    exact (Fintype.sum_equiv σ
      (fun k ↦ ((A₀ (σ k)).conjTranspose * X * A₀ (σ k)) i₂ j₂)
      (fun k ↦ ((A₀ k).conjTranspose * X * A₀ k) i₂ j₂) (fun _ ↦ rfl)).symm
  let V : CStarMatrix (d₁ × Fin e) d₂ ℂ :=
    CStarMatrix.ofMatrix fun p i₂ ↦ star (A p.2 p.1 i₂)
  have hV_iso : V.conjTranspose * V = 1 := by
    ext i₂ j₂
    have h1 : ∑ α : Fin e, ((A α).conjTranspose * A α) i₂ j₂ =
        (1 : CStarMatrix d₂ d₂ ℂ) i₂ j₂ := by
      have h0 := congrArg (fun Z : CStarMatrix d₂ d₂ ℂ ↦ Z i₂ j₂) hN_one
      rw [hN_kraus, CStarMatrix.krausLinearMap_apply] at h0
      simp_rw [cstar_mul_one] at h0
      simpa only [CStarMatrix.sum_apply] using h0
    have h1s := congrArg star h1
    simp only [star_sum, CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply,
      star_mul, star_star] at h1s
    rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    have hone : star ((1 : CStarMatrix d₂ d₂ ℂ) i₂ j₂) = (1 : CStarMatrix d₂ d₂ ℂ) i₂ j₂ := by
      simp only [CStarMatrix.one_apply]; split_ifs <;> simp
    rw [hone] at h1s
    rw [← h1s]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [CStarMatrix.conjTranspose_apply]
    change star (star (A α i₁ i₂)) * star (A α i₁ j₂) = star (A α i₁ j₂) * A α i₁ i₂
    rw [star_star, mul_comm]
  let K_pre : Fin 1 → CStarMatrix d₂ (d₁ × Fin e) ℂ := fun _ ↦ V.conjTranspose
  let ψ_pre : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix (d₁ × Fin e) (d₁ × Fin e) ℂ :=
    CStarMatrix.krausLinearMap K_pre
  have hψ_pre_eq (ρ : CStarMatrix d₂ d₂ ℂ) : ψ_pre ρ = V * ρ * V.conjTranspose := by
    change ∑ _ : Fin 1, (V.conjTranspose).conjTranspose * ρ * V.conjTranspose = _
    rw [Fintype.sum_unique]
    have hct : (V.conjTranspose).conjTranspose = V := by ext i j; simp
    rw [hct]
  have hψ_pre_cptp : IsCPTP ψ_pre := by
    rw [isCPTP_iff]
    refine ⟨(isLinearMapCP_iff_choiMatrix_nonneg _).mpr
        (CStarMatrix.krausMap K_pre).choiMatrix_nonneg,
      isTracePreserving_of_kraus_sum_mul_conjTranspose_eq_one K_pre ?_⟩
    rw [Fintype.sum_unique]
    have hct : (K_pre 0).conjTranspose = V := by ext i j; simp [K_pre]
    rw [hct]
    exact hV_iso
  obtain ⟨W, hW_eq⟩ := (isLinearMapCP_iff_exists_kraus S_tilde).mp
    (isLinearMapCP_flatChoiLift_of_isQuantumSuperchannel hS)
  let κ := (d₁ × r₁) × (d₂ × r₂)
  let L : κ × r₂ → CStarMatrix (d₁ × r₁) d₂ ℂ := fun q ↦
    CStarMatrix.ofMatrix fun a i₂ ↦ W q.1 a (i₂, q.2)
  let M : Fin e × r₁ → CStarMatrix (d₁ × r₁) d₂ ℂ := fun q ↦
    CStarMatrix.ofMatrix fun p i₂ ↦ if q.2 = p.2 then A q.1 p.1 i₂ else 0
  have hM_ev (α : Fin e) (γ γ' : r₁) (i₁ : d₁) (x₂ : d₂) :
      M (α, γ) (i₁, γ') x₂ = if γ = γ' then A α i₁ x₂ else 0 := rfl
  have hM_indep : LinearIndependent ℂ M := linearIndependent_blockDiagKraus A hA_indep
  have hLM_eq : CStarMatrix.krausLinearMap L = CStarMatrix.krausLinearMap M :=
    kraus_partialTraceRight_eq S_tilde N hN_pt A hN_kraus W hW_eq
  obtain ⟨U, hU_iso, hL_eq⟩ := exists_isometry_of_kraus_eq hM_indep L hLM_eq
  have hW_factor (p : κ) (i₁ : d₁) (γ : r₁) (i₂ : d₂) (β : r₂) :
      W p (i₁, γ) (i₂, β) = ∑ α : Fin e, U (p, β) (α, γ) * A α i₁ i₂ := by
    have h1 := congrArg (fun Z : CStarMatrix (d₁ × r₁) d₂ ℂ ↦ Z (i₁, γ) i₂) (hL_eq (p, β))
    simp only [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul] at h1
    have hL_ev : L (p, β) (i₁, γ) i₂ = W p (i₁, γ) (i₂, β) := rfl
    rw [hL_ev, Fintype.sum_prod_type] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.sum_eq_single γ]
    · rw [hM_ev, ite_eq_left rfl]
    · intro γ' _ hγ'; rw [hM_ev, ite_eq_right hγ', mul_zero]
    · intro hγ; exact False.elim (hγ (Finset.mem_univ γ))
  let D : κ → CStarMatrix (r₁ × Fin e) r₂ ℂ := fun p ↦
    CStarMatrix.ofMatrix fun q β ↦ U (p, β) (q.2, q.1)
  let ψ_post : CStarMatrix (r₁ × Fin e) (r₁ × Fin e) ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ :=
    CStarMatrix.krausLinearMap D
  have hψ_post_cptp : IsCPTP ψ_post := by
    rw [isCPTP_iff]
    refine ⟨(isLinearMapCP_iff_choiMatrix_nonneg _).mpr
        (CStarMatrix.krausMap D).choiMatrix_nonneg,
      isTracePreserving_of_kraus_sum_mul_conjTranspose_eq_one D ?_⟩
    ext ⟨γ₁, α₁⟩ ⟨γ₂, α₂⟩
    have hiso := congrArg (fun Z : Matrix (Fin e × r₁) (Fin e × r₁) ℂ ↦ Z (α₂, γ₂) (α₁, γ₁))
      hU_iso
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Prod.mk.injEq] at hiso
    rw [CStarMatrix.sum_apply]
    simp only [CStarMatrix.mul_apply, CStarMatrix.conjTranspose_apply, CStarMatrix.one_apply,
      Prod.mk.injEq]
    have hD_ev (p : κ) (γ : r₁) (α : Fin e) (β : r₂) : D p (γ, α) β = U (p, β) (α, γ) := rfl
    simp_rw [hD_ev]
    have hcomm : ∑ p : κ, ∑ β : r₂, U (p, β) (α₁, γ₁) * star (U (p, β) (α₂, γ₂)) =
        ∑ p : κ, ∑ β : r₂, star (U (p, β) (α₂, γ₂)) * U (p, β) (α₁, γ₁) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, hiso]
    by_cases h1 : γ₁ = γ₂ <;> by_cases h2 : α₁ = α₂
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, h2, Ne.symm h1]
    · simp [h1, h2, Ne.symm h2]
  exact ⟨he_pos, he_le, V, ψ_pre, ψ_post, hV_iso, hψ_pre_eq, hψ_pre_cptp, hψ_post_cptp,
    pre_post_realization_eq S A W U hW_eq hW_factor V (fun _ _ _ ↦ rfl) ψ_pre hψ_pre_eq
      D (fun _ _ _ _ ↦ rfl) ψ_post rfl⟩

/-- **Pre/Post-Processing Realization of QSCs**: every QSC
$\Gamma : SCPTP(d_1, r_1) \to SCPTP(d_2, r_2)$ with nonempty $d_1, r_1, d_2$ admits an ancilla
dimension $1 \le e \le |d_1| \cdot |d_2|$, an isometry
$V \in M_{(d_1 \times \mathrm{Fin}\,e) \times d_2}$
with isometric CPTP channel $\psi_{\mathrm{pre}}(\rho) = V \rho V^*$, and a CPTP channel
$\psi_{\mathrm{post}} : M_{r_1 \times \mathrm{Fin}\,e} \to M_{r_2}$ such that
$\Gamma(\phi) = \psi_{\mathrm{post}} \circ (\phi \otimes \mathrm{id}_e) \circ \psi_{\mathrm{pre}}$
for all $\phi \in SCPTP(d_1, r_1)$. -/
theorem exists_pre_post_channels_of_isQSC
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    [Nonempty d₁] [Nonempty r₁] [Nonempty d₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    (hΓ : IsQSC Γ) :
    ∃ (e : ℕ) (V : CStarMatrix (d₁ × Fin e) d₂ ℂ)
      (ψ_pre : CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix (d₁ × Fin e) (d₁ × Fin e) ℂ)
      (ψ_post : CStarMatrix (r₁ × Fin e) (r₁ × Fin e) ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ),
      1 ≤ e ∧ e ≤ Fintype.card d₁ * Fintype.card d₂ ∧
      V.conjTranspose * V = 1 ∧
      (∀ ρ : CStarMatrix d₂ d₂ ℂ, ψ_pre ρ = V * ρ * V.conjTranspose) ∧
      IsCPTP ψ_pre ∧
      IsCPTP ψ_post ∧
      ∀ φ : scptpSubmodule d₁ r₁,
        (Γ φ).1 = ψ_post.comp ((linearMapTensor φ.1
          (LinearMap.id : Module.End ℂ (CStarMatrix (Fin e) (Fin e) ℂ))).comp ψ_pre) := by
  classical
  obtain ⟨S, hS, hS_ext⟩ := exists_quantumSuperchannel_extension_of_isQSC hΓ
  obtain ⟨he_pos, he_le, V, ψ_pre, ψ_post, hV_iso, hψ_pre_eq, hψ_pre_cptp, hψ_post_cptp,
      hS_real⟩ :=
    exists_pre_post_channels_of_isQuantumSuperchannel hS
  refine ⟨_, V, ψ_pre, ψ_post, he_pos, he_le, hV_iso, hψ_pre_eq, hψ_pre_cptp, hψ_post_cptp,
    fun φ ↦ ?_⟩
  rw [← hS_ext φ, hS_real φ.1]

end PrePostRealization

/-! ### Convexity of Extensions and Auxiliary Dimension on `2lads` -/

section ConvexityAndTwoLads

/-- The set of quantum superchannels $\mathcal{L}(M_{d_1}, M_{r_1}) \to
\mathcal{L}(M_{d_2}, M_{r_2})$ is convex over $\mathbb{R}$. -/
theorem convex_isQuantumSuperchannel
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] :
    Convex ℝ
      { S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
          (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ) |
        IsQuantumSuperchannel S } := by
  intro S₁ hS₁ S₂ hS₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isQuantumSuperchannel_iff_choiLift_cp_and_tp] at hS₁ hS₂ ⊢
  have hchoi :
      choiLift d₁ r₁ d₂ r₂ (a • S₁ + b • S₂) =
        a • choiLift d₁ r₁ d₂ r₂ S₁ + b • choiLift d₁ r₁ d₂ r₂ S₂ := by
    rw [map_add, LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower]
  refine ⟨?_, fun φ hφ ↦ ?_⟩
  · rw [hchoi]
    exact (hS₁.1.smul ha).add (hS₂.1.smul hb)
  · rw [QuantumInformation.isTracePreserving_iff]
    intro X
    simp only [LinearMap.add_apply, LinearMap.smul_apply, CStarMatrix.trace_add,
      cstarTrace_real_smul, (QuantumInformation.isTracePreserving_iff _).mp (hS₁.2 φ hφ) X,
      (QuantumInformation.isTracePreserving_iff _).mp (hS₂.2 φ hφ) X]
    rw [← add_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]

/-- The set of quantum superchannel extensions of a QSC $\Gamma : SCPTP(d_1, r_1) \to
SCPTP(d_2, r_2)$. -/
def qscSuperchannelExtensions {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂) :
    Set ((CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) :=
  { S | IsQuantumSuperchannel S ∧ ∀ φ : scptpSubmodule d₁ r₁, S φ.1 = (Γ φ).1 }

/-- Unapplied definition of `qscSuperchannelExtensions`. -/
theorem qscSuperchannelExtensions_def {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂) :
    qscSuperchannelExtensions Γ =
      { S | IsQuantumSuperchannel S ∧ ∀ φ : scptpSubmodule d₁ r₁, S φ.1 = (Γ φ).1 } := by
  rfl

/-- Membership characterization for `qscSuperchannelExtensions`. -/
@[simp, grind =]
theorem mem_qscSuperchannelExtensions_iff {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)} :
    S ∈ qscSuperchannelExtensions Γ ↔
      IsQuantumSuperchannel S ∧ ∀ φ : scptpSubmodule d₁ r₁, S φ.1 = (Γ φ).1 :=
  Iff.rfl

/-- The set of quantum superchannel extensions of any QSC $\Gamma$ is convex over $\mathbb{R}$. -/
theorem convex_qscSuperchannelExtensions {d₁ r₁ d₂ r₂ : Type*}
    [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂) :
    Convex ℝ (qscSuperchannelExtensions Γ) := by
  intro S₁ hS₁ S₂ hS₂ a b ha hb hab
  refine mem_qscSuperchannelExtensions_iff.mpr
    ⟨convex_isQuantumSuperchannel hS₁.1 hS₂.1 ha hb hab, fun φ ↦ ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, hS₁.2 φ, hS₂.2 φ, ← add_smul, hab,
    one_smul]

private lemma flatChoiLift_real_comb
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (p₁ p₂ : ℝ)
    (S₁ S₂ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) :
    flatChoiLift d₁ r₁ d₂ r₂ (p₁ • S₁ + p₂ • S₂) =
      p₁ • flatChoiLift d₁ r₁ d₂ r₂ S₁ + p₂ • flatChoiLift d₁ r₁ d₂ r₂ S₂ := by
  rw [map_add, LinearMapClass.map_smul_of_tower, LinearMapClass.map_smul_of_tower]

private lemma flatChoiLift_mem_superchannelChoiExtensions_of_mem_qsc
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    {S T : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : S ∈ qscSuperchannelExtensions Γ) (hT : T ∈ qscSuperchannelExtensions Γ) :
    flatChoiLift d₁ r₁ d₂ r₂ T ∈
      superchannelChoiExtensions (flatChoiLift d₁ r₁ d₂ r₂ S) := by
  refine mem_superchannelChoiExtensions_iff.mpr
    ⟨isLinearMapCP_flatChoiLift_of_isQuantumSuperchannel hT.1, fun A hA ↦ ?_⟩
  rw [mem_flatChannelChoiSystem_iff] at hA
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := exists_mem_scptpSubmodule_choiMatrix_eq hA
  have hA_eq : A = CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ) := by
    rw [hφ_eq, CStarMatrix.blockNonUnitalStarAlgEquiv.apply_symm_apply]
  rw [hA_eq, flatChoiLift_choiMatrix, flatChoiLift_choiMatrix,
    hT.2 ⟨φ, hφ_mem⟩, hS.2 ⟨φ, hφ_mem⟩]

/-- If $S$ extends $\Gamma$ and its flattened Choi map $\widetilde{S}$ is an extreme point of
`superchannelChoiExtensions`, then $S$ is an extreme point of `qscSuperchannelExtensions Γ`. -/
theorem mem_extremePoints_qscSuperchannelExtensions_of_flatChoiLift
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : S ∈ qscSuperchannelExtensions Γ)
    (hExt : flatChoiLift d₁ r₁ d₂ r₂ S ∈
      (superchannelChoiExtensions (flatChoiLift d₁ r₁ d₂ r₂ S)).extremePoints ℝ) :
    S ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ := by
  rw [mem_extremePoints]
  refine ⟨hS, fun T₁ hT₁ T₂ hT₂ hseg ↦ ?_⟩
  rw [mem_openSegment_iff_div] at hseg
  obtain ⟨a, b, ha, hb, hab⟩ := hseg
  have hT₁_mem := flatChoiLift_mem_superchannelChoiExtensions_of_mem_qsc hS hT₁
  have hT₂_mem := flatChoiLift_mem_superchannelChoiExtensions_of_mem_qsc hS hT₂
  have hseg' : flatChoiLift d₁ r₁ d₂ r₂ S ∈
      openSegment ℝ (flatChoiLift d₁ r₁ d₂ r₂ T₁) (flatChoiLift d₁ r₁ d₂ r₂ T₂) := by
    rw [mem_openSegment_iff_div]
    refine ⟨a, b, ha, hb, ?_⟩
    rw [← flatChoiLift_real_comb, hab]
  have hres := (mem_extremePoints.mp hExt).2 _ hT₁_mem _ hT₂_mem hseg'
  exact ⟨(flatChoiLift d₁ r₁ d₂ r₂).injective hres.1,
    (flatChoiLift d₁ r₁ d₂ r₂).injective hres.2⟩

private lemma mem_qscSuperchannelExtensions_of_flatChoiLift_mem
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : S ∈ qscSuperchannelExtensions Γ)
    {Ttilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ}
    (hTtilde : Ttilde ∈ superchannelChoiExtensions (flatChoiLift d₁ r₁ d₂ r₂ S)) :
    (flatChoiLift d₁ r₁ d₂ r₂).symm Ttilde ∈ qscSuperchannelExtensions Γ := by
  let T := (flatChoiLift d₁ r₁ d₂ r₂).symm Ttilde
  have hT_flat : flatChoiLift d₁ r₁ d₂ r₂ T = Ttilde :=
    (flatChoiLift d₁ r₁ d₂ r₂).apply_symm_apply Ttilde
  obtain ⟨hTtilde_cp, hTtilde_ext⟩ := mem_superchannelChoiExtensions_iff.mp hTtilde
  have hT_scptp : ∀ φ : scptpSubmodule d₁ r₁, T φ.1 = (Γ φ).1 := fun φ ↦ by
    let flat₁ := CStarMatrix.blockNonUnitalStarAlgEquiv (m := d₁) (n := r₁) (A := ℂ)
    let flat₂ := CStarMatrix.blockNonUnitalStarAlgEquiv (m := d₂) (n := r₂) (A := ℂ)
    have hA : flat₁ (CStarMatrix.choiMatrix φ.1) ∈ flatChannelChoiSystem d₁ r₁ := by
      rw [mem_flatChannelChoiSystem_iff, StarAlgEquiv.symm_apply_apply]
      exact choiMatrix_mem_channelChoiSystem_of_mem_scptpSubmodule φ.2
    have hflat_eq := hTtilde_ext _ hA
    rw [← hT_flat, flatChoiLift_choiMatrix, flatChoiLift_choiMatrix] at hflat_eq
    have hmap_eq : T φ.1 = S φ.1 :=
      (CStarMatrix.choiEquiv (n := d₂) (A := CStarMatrix r₂ r₂ ℂ)).injective
        (flat₂.injective hflat_eq)
    exact hmap_eq.trans (hS.2 φ)
  refine mem_qscSuperchannelExtensions_iff.mpr ⟨?_, hT_scptp⟩
  rw [isQuantumSuperchannel_iff_choiLift_cp_and_tp]
  refine ⟨(isLinearMapCP_iff _).mpr fun k M hM ↦ ?_, fun φ hφ_tp ↦ ?_⟩
  · let flat₁ := CStarMatrix.blockNonUnitalStarAlgEquiv (m := d₁) (n := r₁) (A := ℂ)
    let flat₂ := CStarMatrix.blockNonUnitalStarAlgEquiv (m := d₂) (n := r₂) (A := ℂ)
    have hpos := (isLinearMapCP_iff _).mp hTtilde_cp k (M.map flat₁)
      (_root_.map_nonneg (CStarMatrix.mapₙₐ (n := Fin k) flat₁.toNonUnitalStarAlgHom) hM)
    have heq : M.map (choiLift d₁ r₁ d₂ r₂ T) =
        CStarMatrix.mapₙₐ (n := Fin k) flat₂.symm.toNonUnitalStarAlgHom
          ((M.map flat₁).map Ttilde) := by
      ext i j u v a b
      rw [← hT_flat]
      simp [flatChoiLift_apply, flat₁, flat₂]
    rw [heq]
    exact _root_.map_nonneg (CStarMatrix.mapₙₐ (n := Fin k) flat₂.symm.toNonUnitalStarAlgHom) hpos
  · have hmem := choiMatrix_mem_channelChoiSystem_of_isTracePreserving d₁ r₁ hφ_tp
    obtain ⟨ψ, hψ_mem, hψ_eq⟩ := exists_mem_scptpSubmodule_choiMatrix_eq hmem
    have hφ_eq : φ = ψ :=
      (CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).injective hψ_eq.symm
    have hTφ : T φ = S φ := by
      rw [hφ_eq, hT_scptp ⟨ψ, hψ_mem⟩, hS.2 ⟨ψ, hψ_mem⟩]
    rw [hTφ]
    exact ((isQuantumSuperchannel_iff_choiLift_cp_and_tp S).mp hS.1).2 φ hφ_tp

/-- Bidirectional extremality equivalence (`main.tex` lines 435–437): an extension
$S \in \mathrm{qscSuperchannelExtensions}(\Gamma)$ is an extreme point of
`qscSuperchannelExtensions Γ` if and only if its flattened Choi lift $\widetilde{S}$ is an
extreme point of `superchannelChoiExtensions (flatChoiLift ... S)`. -/
theorem mem_extremePoints_qscSuperchannelExtensions_iff
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : S ∈ qscSuperchannelExtensions Γ) :
    S ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ ↔
      flatChoiLift d₁ r₁ d₂ r₂ S ∈
        (superchannelChoiExtensions (flatChoiLift d₁ r₁ d₂ r₂ S)).extremePoints ℝ := by
  refine ⟨fun hExt ↦ ?_, mem_extremePoints_qscSuperchannelExtensions_of_flatChoiLift hS⟩
  rw [mem_extremePoints]
  refine ⟨flatChoiLift_mem_superchannelChoiExtensions_of_mem_qsc hS hS,
    fun Ttilde₁ hT₁ Ttilde₂ hT₂ hseg ↦ ?_⟩
  rw [mem_openSegment_iff_div] at hseg
  obtain ⟨a, b, ha, hb, hab⟩ := hseg
  let T₁ := (flatChoiLift d₁ r₁ d₂ r₂).symm Ttilde₁
  let T₂ := (flatChoiLift d₁ r₁ d₂ r₂).symm Ttilde₂
  have hT₁_mem := mem_qscSuperchannelExtensions_of_flatChoiLift_mem hS hT₁
  have hT₂_mem := mem_qscSuperchannelExtensions_of_flatChoiLift_mem hS hT₂
  have hseg' : S ∈ openSegment ℝ T₁ T₂ := by
    rw [mem_openSegment_iff_div]
    refine ⟨a, b, ha, hb, (flatChoiLift d₁ r₁ d₂ r₂).injective ?_⟩
    rw [flatChoiLift_real_comb, (flatChoiLift d₁ r₁ d₂ r₂).apply_symm_apply,
      (flatChoiLift d₁ r₁ d₂ r₂).apply_symm_apply, hab]
  have hres := (mem_extremePoints.mp hExt).2 T₁ hT₁_mem T₂ hT₂_mem hseg'
  exact ⟨by simpa [T₁] using congrArg (flatChoiLift d₁ r₁ d₂ r₂) hres.1,
    by simpa [T₂] using congrArg (flatChoiLift d₁ r₁ d₂ r₂) hres.2⟩

/-- Kraus-operator characterization of extreme quantum superchannel extensions
(`main.tex` lines 435–437): $S \in \mathrm{qscSuperchannelExtensions}(\Gamma)$ is extreme iff
its flattened Choi lift $\widetilde{S}(X) = \sum_i V_i^* X V_i$ satisfies linear independence of
$\{\bigoplus_k V_i^* A_k V_j\}_{i,j}$ for every self-adjoint spanning set $\{A_k\}$ of the
flattened Choi system $S(d_1, r_1)$. -/
theorem mem_extremePoints_qscSuperchannelExtensions_iff_kraus
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Nonempty d₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {Γ : scptpSubmodule d₁ r₁ →ₗ[ℂ] scptpSubmodule d₂ r₂}
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : S ∈ qscSuperchannelExtensions Γ) :
    S ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ ↔
      ∃ (r : ℕ) (V : Fin r → CStarMatrix (d₁ × r₁) (d₂ × r₂) ℂ),
        (∀ X : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
          flatChoiLift d₁ r₁ d₂ r₂ S X = ∑ i : Fin r, (V i).conjTranspose * X * V i) ∧
        ∀ {ι₁ : Type*} (A : ι₁ → CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ),
          (∀ k : ι₁, IsSelfAdjoint (A k)) →
          Submodule.span ℂ (Set.range A) = flatChannelChoiSystem d₁ r₁ →
          LinearIndependent ℂ (fun p : Fin r × Fin r ↦
            fun k : ι₁ ↦ (V p.1).conjTranspose * A k * V p.2) := by
  rw [mem_extremePoints_qscSuperchannelExtensions_iff hS]
  exact mem_extremePoints_superchannelChoiExtensions_iff
    (flatChoiLift_mem_superchannelChoiExtensions_of_mem_qsc hS hS)

/-- Entrywise evaluation of the flattened Choi lift of the first `2lads` extension
$\widetilde{\Gamma}_1$. -/
@[simp]
theorem flatChoiLift_choiLift_symm_nonUniqueExt1_apply {r₁ : Type*} [Fintype r₁]
    (C : CStarMatrix (Fin 2 × r₁) (Fin 2 × r₁) ℂ) (p q : Fin 1 × Fin 1) :
    flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
        ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁)) C p q =
      ∑ a : r₁, C (0, a) (0, a) := by
  rw [flatChoiLift_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
    (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).apply_symm_apply, nonUniqueExt1_apply,
    cstarTrace_eq_sum]
  rfl

/-- Entrywise evaluation of the flattened Choi lift of the second `2lads` extension
$\widetilde{\Gamma}_2$. -/
@[simp]
theorem flatChoiLift_choiLift_symm_nonUniqueExt2_apply {r₁ : Type*} [Fintype r₁]
    (C : CStarMatrix (Fin 2 × r₁) (Fin 2 × r₁) ℂ) (p q : Fin 1 × Fin 1) :
    flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
        ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁)) C p q =
      ∑ a : r₁, C (1, a) (1, a) := by
  rw [flatChoiLift_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
    (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).apply_symm_apply, nonUniqueExt2_apply,
    cstarTrace_eq_sum]
  rfl

/-- Explicit flattened Choi matrix $C_{\widetilde{\Gamma}_1} = \mathrm{diag}(1, 1, 0, 0)$ for the
first `2lads` extension at $r_1 = 2$. -/
theorem choiFlat_flatChoiLift_nonUniqueExt1 :
    choiFlat (Fin 2 × Fin 2) (Fin 1 × Fin 1)
        (flatChoiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)
          ((choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 2)))) =
      Matrix.diagonal (fun s : (Fin 2 × Fin 2) × (Fin 1 × Fin 1) ↦
        if s.1.1 = 0 then (1 : ℂ) else 0) := by
  ext ⟨u, p⟩ ⟨v, q⟩
  rw [choiFlat_apply, flatChoiLift_choiLift_symm_nonUniqueExt1_apply, Matrix.diagonal_apply,
    Subsingleton.elim p (0, 0), Subsingleton.elim q (0, 0)]
  fin_cases u <;> fin_cases v <;> simp [CStarMatrix.stdBasis_apply]

/-- Explicit flattened Choi matrix $C_{\widetilde{\Gamma}_2} = \mathrm{diag}(0, 0, 1, 1)$ for the
second `2lads` extension at $r_1 = 2$. -/
theorem choiFlat_flatChoiLift_nonUniqueExt2 :
    choiFlat (Fin 2 × Fin 2) (Fin 1 × Fin 1)
        (flatChoiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)
          ((choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 2)))) =
      Matrix.diagonal (fun s : (Fin 2 × Fin 2) × (Fin 1 × Fin 1) ↦
        if s.1.1 = 1 then (1 : ℂ) else 0) := by
  ext ⟨u, p⟩ ⟨v, q⟩
  rw [choiFlat_apply, flatChoiLift_choiLift_symm_nonUniqueExt2_apply, Matrix.diagonal_apply,
    Subsingleton.elim p (0, 0), Subsingleton.elim q (0, 0)]
  fin_cases u <;> fin_cases v <;> simp [CStarMatrix.stdBasis_apply]

/-- Double partial trace $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{\Gamma}_1} =
\mathrm{diag}(2, 0)$ for the first `2lads` extension at $r_1 = 2$. -/
theorem superchannelPreChoi_flatChoiLift_nonUniqueExt1 :
    superchannelPreChoi
        (flatChoiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)
          ((choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 2)))) =
      Matrix.diagonal (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (2 : ℂ) else 0) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, superchannelPreChoi_apply,
    Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [CStarMatrix.stdBasis_apply]

/-- Double partial trace $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{\Gamma}_2} =
\mathrm{diag}(0, 2)$ for the second `2lads` extension at $r_1 = 2$. -/
theorem superchannelPreChoi_flatChoiLift_nonUniqueExt2 :
    superchannelPreChoi
        (flatChoiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)
          ((choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 2)))) =
      Matrix.diagonal (fun p : Fin 2 × Fin 1 ↦ if p.1 = 1 then (2 : ℂ) else 0) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, superchannelPreChoi_apply,
    Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp [CStarMatrix.stdBasis_apply]

private lemma rank_diagonal_indicator {α : Type*} [Fintype α] [DecidableEq α]
    (i₀ : α) (c : ℂ) (hc : c ≠ 0) :
    (Matrix.diagonal (fun p : α ↦ if p = i₀ then c else 0)).rank = 1 := by
  let u : α → ℂ := fun p ↦ if p = i₀ then c else 0
  let v : α → ℂ := fun p ↦ if p = i₀ then 1 else 0
  have hdiag : Matrix.diagonal (fun p : α ↦ if p = i₀ then c else 0) = Matrix.vecMulVec u v := by
    ext p q
    simp only [Matrix.diagonal_apply, Matrix.vecMulVec_apply, u, v]
    by_cases hp : p = i₀ <;> by_cases hq : q = i₀ <;> by_cases hpq : p = q <;> simp_all
  rw [hdiag]
  refine le_antisymm (Matrix.rank_vecMulVec_le u v) (Nat.pos_of_ne_zero fun h0 ↦ ?_)
  rw [Matrix.rank, Submodule.finrank_eq_zero] at h0
  have hmem : (Matrix.vecMulVec u v).mulVecLin (Pi.single i₀ 1) ∈
      LinearMap.range (Matrix.vecMulVec u v).mulVecLin := LinearMap.mem_range_self _ _
  rw [h0, Submodule.mem_bot] at hmem
  have hi₀ := congrFun hmem i₀
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Pi.zero_apply, u, v] at hi₀
  rw [Finset.sum_eq_single i₀] at hi₀
  · simp only [↓reduceIte, Pi.single_eq_same, mul_one] at hi₀
    exact hc hi₀
  · intro q _ hq; simp [hq]
  · intro h; exact False.elim (h (Finset.mem_univ i₀))

/-- The first `2lads` extension at $r_1 = 2$ has auxiliary dimension
$\mathrm{rank}(\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{\Gamma}_1}) = 1$. -/
theorem rank_superchannelPreChoi_flatChoiLift_nonUniqueExt1 :
    (superchannelPreChoi
        (flatChoiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)
          ((choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 2))))).rank =
      1 := by
  rw [superchannelPreChoi_flatChoiLift_nonUniqueExt1]
  have heq : (fun p : Fin 2 × Fin 1 ↦ if p.1 = 0 then (2 : ℂ) else 0) =
      fun p : Fin 2 × Fin 1 ↦ if p = (0, 0) then (2 : ℂ) else 0 := by
    ext ⟨i, a⟩; rw [Subsingleton.elim a 0]; simp
  rw [heq]
  exact rank_diagonal_indicator (0, 0) 2 (by norm_num)

/-- The second `2lads` extension at $r_1 = 2$ has auxiliary dimension
$\mathrm{rank}(\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{\Gamma}_2}) = 1$. -/
theorem rank_superchannelPreChoi_flatChoiLift_nonUniqueExt2 :
    (superchannelPreChoi
        (flatChoiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)
          ((choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 2))))).rank =
      1 := by
  rw [superchannelPreChoi_flatChoiLift_nonUniqueExt2]
  have heq : (fun p : Fin 2 × Fin 1 ↦ if p.1 = 1 then (2 : ℂ) else 0) =
      fun p : Fin 2 × Fin 1 ↦ if p = (1, 0) then (2 : ℂ) else 0 := by
    ext ⟨i, a⟩; rw [Subsingleton.elim a 0]; simp
  rw [heq]
  exact rank_diagonal_indicator (1, 0) 2 (by norm_num)

/-- Every convex combination $p_1 S_1 + p_2 S_2$ ($p_1, p_2 > 0$, $p_1 + p_2 = 1$) of the
`2lads` extensions is an equivalent quantum superchannel agreeing with $S_1$ and $S_2$ on
$SCPTP(2, r_1)$. -/
theorem convex_comb_nonUniqueExt_isQuantumSuperchannel_and_eq
    {r₁ : Type*} [Fintype r₁] {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) (hsum : p₁ + p₂ = 1) :
    let S₁ := (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁)
    let S₂ := (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁)
    IsQuantumSuperchannel (p₁ • S₁ + p₂ • S₂) ∧
      (∀ φ : scptpSubmodule (Fin 2) r₁, (p₁ • S₁ + p₂ • S₂) φ.1 = S₁ φ.1) ∧
      (∀ φ : scptpSubmodule (Fin 2) r₁, (p₁ • S₁ + p₂ • S₂) φ.1 = S₂ φ.1) := by
  dsimp only
  refine ⟨convex_isQuantumSuperchannel (isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 r₁)
    (isQuantumSuperchannel_choiLift_symm_nonUniqueExt2 r₁) (le_of_lt hp₁) (le_of_lt hp₂) hsum,
    fun φ ↦ ?_, fun φ ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply,
      ← choiLift_symm_nonUniqueExt1_eq_on_scptpSubmodule φ, ← add_smul, hsum, one_smul]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply,
      choiLift_symm_nonUniqueExt1_eq_on_scptpSubmodule φ, ← add_smul, hsum, one_smul]

/-- Explicit flattened Choi matrix
$C_{p_1 \widetilde{\Gamma}_1 + p_2 \widetilde{\Gamma}_2} = \mathrm{diag}(p_1, p_1, p_2, p_2)$
for convex combinations of the `2lads` extensions at $r_1 = 2$. -/
theorem choiFlat_convex_comb_nonUniqueExt (p₁ p₂ : ℝ) :
    let S₁ := (choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 2))
    let S₂ := (choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 2))
    choiFlat (Fin 2 × Fin 2) (Fin 1 × Fin 1)
        (flatChoiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1) (p₁ • S₁ + p₂ • S₂)) =
      Matrix.diagonal (fun s : (Fin 2 × Fin 2) × (Fin 1 × Fin 1) ↦
        if s.1.1 = 0 then (p₁ : ℂ) else (p₂ : ℂ)) := by
  dsimp only
  rw [flatChoiLift_real_comb, map_add, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower, choiFlat_flatChoiLift_nonUniqueExt1,
    choiFlat_flatChoiLift_nonUniqueExt2]
  ext ⟨⟨i, a⟩, u⟩ ⟨⟨j, b⟩, v⟩
  rw [Subsingleton.elim u (0, 0), Subsingleton.elim v (0, 0)]
  fin_cases i <;> fin_cases j <;> by_cases hab : a = b <;> simp [hab, Complex.real_smul]

/-- Explicit double partial trace
$\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{p_1 \widetilde{\Gamma}_1 + p_2 \widetilde{\Gamma}_2} =
\mathrm{diag}(2 p_1, 2 p_2)$ for convex combinations of the `2lads` extensions at $r_1 = 2$. -/
theorem superchannelPreChoi_convex_comb_nonUniqueExt (p₁ p₂ : ℝ) :
    let S₁ := (choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 2))
    let S₂ := (choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 2))
    superchannelPreChoi (flatChoiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1) (p₁ • S₁ + p₂ • S₂)) =
      Matrix.diagonal (fun p : Fin 2 × Fin 1 ↦
        if p.1 = 0 then (2 * p₁ : ℂ) else (2 * p₂ : ℂ)) := by
  dsimp only
  rw [flatChoiLift_real_comb, superchannelPreChoi_add, superchannelPreChoi_real_smul,
    superchannelPreChoi_real_smul, superchannelPreChoi_flatChoiLift_nonUniqueExt1,
    superchannelPreChoi_flatChoiLift_nonUniqueExt2]
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  fin_cases i <;> fin_cases j <;> simp [Complex.real_smul] <;> ring

/-- Any strictly interior convex combination $p_1 S_1 + p_2 S_2$ ($p_1, p_2 > 0$) of the two
minimal-rank `2lads` extensions at $r_1 = 2$ increases the auxiliary dimension from $1$ to $2$. -/
theorem rank_superchannelPreChoi_convex_comb_nonUniqueExt
    {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    let S₁ := (choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 2))
    let S₂ := (choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 2))
    (superchannelPreChoi
      (flatChoiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1) (p₁ • S₁ + p₂ • S₂))).rank = 2 := by
  dsimp only
  rw [superchannelPreChoi_convex_comb_nonUniqueExt]
  let d : Fin 2 × Fin 1 → ℂ := fun p ↦ if p.1 = 0 then (2 * p₁ : ℂ) else (2 * p₂ : ℂ)
  let dInv : Fin 2 × Fin 1 → ℂ :=
    fun p ↦ if p.1 = 0 then (2 * p₁ : ℂ)⁻¹ else (2 * p₂ : ℂ)⁻¹
  have hmul : Matrix.diagonal d * Matrix.diagonal dInv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext p q
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hpq
    · subst hpq; dsimp only [d, dInv]; split_ifs
      · exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hp₁.ne'))
      · exact mul_inv_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hp₂.ne'))
    · rfl
  have hrange : LinearMap.range (Matrix.diagonal d).mulVecLin = ⊤ := by
    rw [eq_top_iff]
    refine fun y _ ↦ ⟨(Matrix.diagonal dInv).mulVec y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  rw [Matrix.rank, hrange, finrank_top, Module.finrank_pi_fintype, Module.finrank_self,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  norm_num

private lemma superchannelChoiExtensions_congr
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂]
    {Φ₁ Φ₂ : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ}
    (h : ∀ A ∈ flatChannelChoiSystem d₁ r₁, Φ₁ A = Φ₂ A) :
    superchannelChoiExtensions Φ₁ = superchannelChoiExtensions Φ₂ := by
  ext Stilde
  simp only [mem_superchannelChoiExtensions_iff]
  refine and_congr Iff.rfl ⟨fun h1 A hA ↦ (h1 A hA).trans (h A hA),
    fun h2 A hA ↦ (h2 A hA).trans (h A hA).symm⟩

private lemma flatChoiLift_nonUniqueExt1_eq_on_flatChannelChoiSystem
    (r₁ : Type*) [Fintype r₁] [DecidableEq r₁] :
    ∀ A ∈ flatChannelChoiSystem (Fin 2) r₁,
      flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
          ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁)) A =
        flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
          ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁)) A := by
  intro A hA
  rw [mem_flatChannelChoiSystem_iff] at hA
  ext p q
  rw [flatChoiLift_choiLift_symm_nonUniqueExt1_apply,
    flatChoiLift_choiLift_symm_nonUniqueExt2_apply]
  have h01 := ((mem_channelChoiSystem_iff (Fin 2) r₁).mp hA).1 0 1
  simp only [cstarTrace_eq_sum] at h01
  exact h01

private lemma twoLads_block_basis_mem_flatChannelChoiSystem
    {r₁ : Type*} [Fintype r₁] [DecidableEq r₁] (idx : Fin 2) (b₁ b₂ : r₁) :
    ∃ X ∈ flatChannelChoiSystem (Fin 2) r₁,
      ∀ a₁ a₂ : r₁, X (idx, a₁) (idx, a₂) = if a₁ = b₁ ∧ a₂ = b₂ then 1 else 0 := by
  let P : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix r₁ r₁ ℂ) :=
    CStarMatrix.ofMatrix fun i j ↦
      if b₁ = b₂ then (if i = j then CStarMatrix.stdBasis b₁ b₂ else 0)
      else (if i = idx ∧ j = idx then CStarMatrix.stdBasis b₁ b₂ else 0)
  have hP_ev (i j : Fin 2) : P i j =
      if b₁ = b₂ then (if i = j then CStarMatrix.stdBasis b₁ b₂ else 0)
      else (if i = idx ∧ j = idx then CStarMatrix.stdBasis b₁ b₂ else 0) := rfl
  have hP_mem : P ∈ channelChoiSystem (Fin 2) r₁ := by
    rw [mem_channelChoiSystem_iff]
    by_cases hb : b₁ = b₂
    · refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
      · simp [hP_ev, hb]
      · simp [hP_ev, hb, hij]
    · have h0 (i j : Fin 2) : CStarMatrix.trace (P i j) = 0 := by
        rw [hP_ev]; split_ifs <;> simp [CStarMatrix.trace_stdBasis, hb]
      exact ⟨fun i j ↦ (h0 i i).trans (h0 j j).symm, fun i j _ ↦ h0 i j⟩
  refine ⟨CStarMatrix.blockNonUnitalStarAlgEquiv P, ?_, fun a₁ a₂ ↦ ?_⟩
  · rwa [mem_flatChannelChoiSystem_iff, CStarMatrix.blockNonUnitalStarAlgEquiv.symm_apply_apply]
  · change P idx idx a₁ a₂ = _
    rw [hP_ev]
    by_cases hb : b₁ = b₂ <;> simp [hb, CStarMatrix.stdBasis_apply, eq_comm]

private lemma flatChoiLift_nonUniqueExt_extreme_aux
    (r₁ : Type*) [Fintype r₁] [DecidableEq r₁] (idx : Fin 2) :
    let S_idx :=
      flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
        ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm
          (if idx = 0 then nonUniqueExt1 r₁ else nonUniqueExt2 r₁))
    S_idx ∈ (superchannelChoiExtensions S_idx).extremePoints ℝ := by
  classical
  dsimp only
  let S_idx : CStarMatrix (Fin 2 × r₁) (Fin 2 × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ :=
    flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
      ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm
        (if idx = 0 then nonUniqueExt1 r₁ else nonUniqueExt2 r₁))
  have hS_mem : S_idx ∈ superchannelChoiExtensions S_idx := by
    refine mem_superchannelChoiExtensions_iff.mpr ⟨?_, fun _ _ ↦ rfl⟩
    fin_cases idx
    · exact isLinearMapCP_flatChoiLift_of_isQuantumSuperchannel
        (isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 r₁)
    · exact isLinearMapCP_flatChoiLift_of_isQuantumSuperchannel
        (isQuantumSuperchannel_choiLift_symm_nonUniqueExt2 r₁)
  rw [mem_extremePoints_superchannelChoiExtensions_iff.{_, _, _, _, 0} hS_mem]
  let m := Fintype.card r₁
  let e : Fin m ≃ r₁ := (Fintype.equivFin r₁).symm
  let V : Fin m → CStarMatrix (Fin 2 × r₁) (Fin 1 × Fin 1) ℂ := fun i ↦
    CStarMatrix.ofMatrix fun p _ ↦ if p.1 = idx ∧ p.2 = e i then 1 else 0
  have hV_ev (i : Fin m) (j : Fin 2) (a : r₁) :
      V i (j, a) (0, 0) = if j = idx ∧ a = e i then 1 else 0 := rfl
  have hquad (i₁ i₂ : Fin m) (Z : CStarMatrix (Fin 2 × r₁) (Fin 2 × r₁) ℂ) :
      ((V i₁).conjTranspose * Z * V i₂) (0, 0) (0, 0) = Z (idx, e i₁) (idx, e i₂) := by
    rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single idx]
    · rw [Finset.sum_eq_single (e i₂)]
      · rw [CStarMatrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single idx]
        · rw [Finset.sum_eq_single (e i₁)]
          · simp [hV_ev]
          · intro a _ ha; simp [hV_ev, ha]
          · intro ha; exact False.elim (ha (Finset.mem_univ (e i₁)))
        · intro j _ hj; exact Finset.sum_eq_zero fun a _ ↦ by simp [hV_ev, hj]
        · intro hj; exact False.elim (hj (Finset.mem_univ idx))
      · intro a _ ha; simp [hV_ev, ha]
      · intro ha; exact False.elim (ha (Finset.mem_univ (e i₂)))
    · intro j _ hj; exact Finset.sum_eq_zero fun a _ ↦ by simp [hV_ev, hj]
    · intro hj; exact False.elim (hj (Finset.mem_univ idx))
  refine ⟨m, V, fun X ↦ ?_, fun {ι₁} A _ hA_span ↦ ?_⟩
  · ext p q
    rw [Subsingleton.elim p (0, 0), Subsingleton.elim q (0, 0), CStarMatrix.sum_apply]
    have hLHS : S_idx X (0, 0) (0, 0) = ∑ a : r₁, X (idx, a) (idx, a) := by
      fin_cases idx <;> simp [S_idx]
    have hRHS : ∑ i : Fin m, ((V i).conjTranspose * X * V i) (0, 0) (0, 0) =
        ∑ a : r₁, X (idx, a) (idx, a) := by
      simp_rw [hquad]
      exact e.sum_comp fun a ↦ X (idx, a) (idx, a)
    exact hLHS.trans hRHS.symm
  · rw [Fintype.linearIndependent_iff]
    intro c hc ⟨i₀, j₀⟩
    have hX_zero (X : CStarMatrix (Fin 2 × r₁) (Fin 2 × r₁) ℂ)
        (hX : X ∈ flatChannelChoiSystem (Fin 2) r₁) :
        ∑ p : Fin m × Fin m, c p * X (idx, e p.1) (idx, e p.2) = 0 := by
      rw [← hA_span, Finsupp.mem_span_range_iff_exists_finsupp] at hX
      obtain ⟨f, rfl⟩ := hX
      have hterm (k : ι₁) :
          ∑ p : Fin m × Fin m, c p * A k (idx, e p.1) (idx, e p.2) = 0 := by
        have hk := congrArg
          (fun M : CStarMatrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ ↦ M (0, 0) (0, 0))
          (congrFun hc k)
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, CStarMatrix.sum_apply,
          CStarMatrix.smul_apply, smul_eq_mul, CStarMatrix.zero_apply, hquad] at hk
        exact hk
      rw [Finsupp.sum]
      simp_rw [CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hfac : ∑ p : Fin m × Fin m, c p * (f k * A k (idx, e p.1) (idx, e p.2)) =
          f k * ∑ p : Fin m × Fin m, c p * A k (idx, e p.1) (idx, e p.2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hfac, hterm k, mul_zero]
    obtain ⟨X, hX_mem, hX_entry⟩ :=
      twoLads_block_basis_mem_flatChannelChoiSystem idx (e i₀) (e j₀)
    have h0 := hX_zero X hX_mem
    simp_rw [hX_entry] at h0
    rw [Finset.sum_eq_single (i₀, j₀)] at h0
    · rw [ite_eq_left ⟨rfl, rfl⟩, mul_one] at h0; exact h0
    · intro ⟨i, j⟩ _ hij
      have hne : ¬ (e i = e i₀ ∧ e j = e j₀) := fun ⟨h1, h2⟩ ↦
        hij (Prod.ext (e.injective h1) (e.injective h2))
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ (i₀, j₀)))

/-- The first `2lads` extension $\widetilde{\Gamma}_1$ is an extreme point of
`superchannelChoiExtensions Stilde₁`. -/
theorem flatChoiLift_nonUniqueExt1_mem_extremePoints
    (r₁ : Type*) [Fintype r₁] [DecidableEq r₁] :
    let Stilde₁ := flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
      ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁))
    Stilde₁ ∈ (superchannelChoiExtensions Stilde₁).extremePoints ℝ := by
  simpa using flatChoiLift_nonUniqueExt_extreme_aux r₁ 0

/-- The second `2lads` extension $\widetilde{\Gamma}_2$ is an extreme point of
`superchannelChoiExtensions Stilde₁` (equivalently `superchannelChoiExtensions Stilde₂`). -/
theorem flatChoiLift_nonUniqueExt2_mem_extremePoints
    (r₁ : Type*) [Fintype r₁] [DecidableEq r₁] :
    let Stilde₁ := flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
      ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁))
    let Stilde₂ := flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
      ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁))
    Stilde₂ ∈ (superchannelChoiExtensions Stilde₁).extremePoints ℝ := by
  dsimp only
  have hcongr : superchannelChoiExtensions
      (flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
        ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁))) =
      superchannelChoiExtensions
      (flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1)
        ((choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁))) :=
    superchannelChoiExtensions_congr (flatChoiLift_nonUniqueExt1_eq_on_flatChannelChoiSystem r₁)
  rw [hcongr]
  simpa using flatChoiLift_nonUniqueExt_extreme_aux r₁ 1

/-- The first `2lads` quantum superchannel $S_1$ is an extreme point of the convex set
`qscSuperchannelExtensions Γ` for the shared underlying QSC $\Gamma$ on $SCPTP(2, r_1)$. -/
theorem nonUniqueExt1_mem_extremePoints_qscSuperchannelExtensions
    (r₁ : Type*) [Fintype r₁] :
    let S₁ := (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁)
    let Γ := restrictToQSC S₁ (isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 r₁)
    S₁ ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ := by
  classical
  dsimp only
  refine mem_extremePoints_qscSuperchannelExtensions_of_flatChoiLift
    (mem_qscSuperchannelExtensions_iff.mpr
      ⟨isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 r₁,
        fun _ ↦ by rw [coe_restrictToQSC_apply]⟩)
    (flatChoiLift_nonUniqueExt1_mem_extremePoints r₁)

/-- The second `2lads` quantum superchannel $S_2$ is an extreme point of the convex set
`qscSuperchannelExtensions Γ` for the shared underlying QSC $\Gamma$ on $SCPTP(2, r_1)$. -/
theorem nonUniqueExt2_mem_extremePoints_qscSuperchannelExtensions
    (r₁ : Type*) [Fintype r₁] :
    let S₁ := (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁)
    let S₂ := (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁)
    let Γ := restrictToQSC S₁ (isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 r₁)
    S₂ ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ := by
  classical
  dsimp only
  let S₁ := (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt1 r₁)
  let S₂ := (choiLift (Fin 2) r₁ (Fin 1) (Fin 1)).symm (nonUniqueExt2 r₁)
  let Γ := restrictToQSC S₁ (isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 r₁)
  have hS₂_mem : S₂ ∈ qscSuperchannelExtensions Γ :=
    mem_qscSuperchannelExtensions_iff.mpr
      ⟨isQuantumSuperchannel_choiLift_symm_nonUniqueExt2 r₁, fun φ ↦ by
        rw [coe_restrictToQSC_apply]
        exact (choiLift_symm_nonUniqueExt1_eq_on_scptpSubmodule φ).symm⟩
  have hExt : flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1) S₂ ∈
      (superchannelChoiExtensions
        (flatChoiLift (Fin 2) r₁ (Fin 1) (Fin 1) S₂)).extremePoints ℝ := by
    simpa using flatChoiLift_nonUniqueExt_extreme_aux r₁ 1
  exact mem_extremePoints_qscSuperchannelExtensions_of_flatChoiLift hS₂_mem hExt

end ConvexityAndTwoLads

/-! ### Extremality of Unitary Quantum Superchannels -/

section UnitaryExtremality

/-- The identity matrix $1 \in M_{d \times r}(\mathbb{C})$ belongs to the flattened channel Choi
operator system $S(d, r)$. -/
theorem one_mem_flatChannelChoiSystem (d r : Type*) [Fintype d] [DecidableEq d]
    [Fintype r] [DecidableEq r] :
    (1 : CStarMatrix (d × r) (d × r) ℂ) ∈ flatChannelChoiSystem d r := by
  rw [mem_flatChannelChoiSystem_iff]
  have h1 : CStarMatrix.blockNonUnitalStarAlgEquiv.symm
      (1 : CStarMatrix (d × r) (d × r) ℂ) = (1 : CStarMatrix d d (CStarMatrix r r ℂ)) := by
    ext i j a b
    simp only [CStarMatrix.blockNonUnitalStarAlgEquiv_symm_apply, CStarMatrix.one_apply,
      Prod.mk.injEq]
    by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab, CStarMatrix.one_apply]
  rw [h1]
  exact (channelChoiSystem d r).one_mem'

/-- Any unitary conjugation map $\widetilde{S}(C) = U C U^*$ is an extreme point of
`superchannelChoiExtensions (unitaryConjMap U)` when $d$ and $r$ are nonempty. -/
theorem unitaryConj_mem_extremePoints_superchannelChoiExtensions_general
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] [Nonempty r] (U : Matrix.unitaryGroup (d × r) ℂ) :
    unitaryConjMap U ∈ (superchannelChoiExtensions (unitaryConjMap U)).extremePoints ℝ := by
  have hmem : unitaryConjMap U ∈ superchannelChoiExtensions (unitaryConjMap U) :=
    mem_superchannelChoiExtensions_iff.mpr ⟨isLinearMapCP_unitaryConjMap U, fun _ _ ↦ rfl⟩
  rw [mem_extremePoints_superchannelChoiExtensions_iff.{_, _, _, _, 0} hmem]
  let V : Fin 1 → CStarMatrix (d × r) (d × r) ℂ := fun _ ↦ star (CStarMatrix.ofMatrix U.1)
  have hV_conj : (V 0).conjTranspose = CStarMatrix.ofMatrix U.1 := by
    ext p q; simp [V, CStarMatrix.star_apply]
  refine ⟨1, V, fun X ↦ ?_, fun {ι₁} A _ hA_span ↦ ?_⟩
  · rw [Fintype.sum_unique, hV_conj, unitaryConjMap_apply]
  · rw [Fintype.linearIndependent_iff]
    intro c hc ⟨i, j⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    have h1 : (1 : CStarMatrix (d × r) (d × r) ℂ) ∈ Submodule.span ℂ (Set.range A) := by
      rw [hA_span]; exact one_mem_flatChannelChoiSystem d r
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1
    obtain ⟨f, hf⟩ := h1
    have hc0 : c (0, 0) • (fun k : ι₁ ↦ (V 0).conjTranspose * A k * V 0) = 0 := by
      rwa [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one] at hc
    have hconj_zero (k : ι₁) : c (0, 0) • (CStarMatrix.ofMatrix U.1 * A k *
        star (CStarMatrix.ofMatrix U.1)) = 0 := by
      have hk := congrFun hc0 k
      simpa [Pi.smul_apply, hV_conj, V] using hk
    have hsum1 : c (0, 0) • (CStarMatrix.ofMatrix U.1 * (1 : CStarMatrix (d × r) (d × r) ℂ) *
        star (CStarMatrix.ofMatrix U.1)) = 0 := by
      have hf' : (1 : CStarMatrix (d × r) (d × r) ℂ) = ∑ k ∈ f.support, f k • A k := hf.symm
      rw [hf', Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [CStarMatrix.mul_smul, CStarMatrix.smul_mul, smul_comm, hconj_zero k, smul_zero]
    have hU1 : CStarMatrix.ofMatrix U.1 * (1 : CStarMatrix (d × r) (d × r) ℂ) *
        star (CStarMatrix.ofMatrix U.1) = 1 := by
      rw [mul_one]
      exact CStarMatrix.ofMatrix.symm.injective (Matrix.mem_unitaryGroup_iff.mp U.2)
    rw [hU1] at hsum1
    obtain ⟨i₀⟩ := ‹Nonempty d›
    obtain ⟨a₀⟩ := ‹Nonempty r›
    have hentry := congrArg
      (fun M : CStarMatrix (d × r) (d × r) ℂ ↦ M (i₀, a₀) (i₀, a₀)) hsum1
    simpa using hentry

/-- **Extremality of Unitary Superchannels**: for unitaries $U_1 \in \mathcal{U}(d)$ and
$U_2 \in \mathcal{U}(r)$ on nonempty finite systems, conjugation by $U_1 \otimes U_2$ is an
extreme point of `superchannelChoiExtensions (unitaryConjMap (unitaryKronecker U₁ U₂))`. -/
theorem unitaryConj_mem_extremePoints_superchannelChoiExtensions
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] [Nonempty r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ) :
    let Stilde := unitaryConjMap (unitaryKronecker U₁ U₂)
    Stilde ∈ (superchannelChoiExtensions Stilde).extremePoints ℝ :=
  unitaryConj_mem_extremePoints_superchannelChoiExtensions_general (unitaryKronecker U₁ U₂)

/-- Every product unitary superchannel $C \mapsto (U_1 \otimes U_2) C (U_1 \otimes U_2)^*$ is an
extreme point of the set of quantum superchannel extensions of its restriction to $SCPTP(d, r)$. -/
theorem unitaryConj_kronecker_mem_extremePoints_qscSuperchannelExtensions
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] [Nonempty r]
    (U₁ : Matrix.unitaryGroup d ℂ) (U₂ : Matrix.unitaryGroup r ℂ) :
    let S := (flatChoiLift d r d r).symm (unitaryConjMap (unitaryKronecker U₁ U₂))
    let Γ := restrictToQSC S (unitaryConj_kronecker_isQuantumSuperchannel U₁ U₂)
    S ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ := by
  dsimp only
  let S := (flatChoiLift d r d r).symm (unitaryConjMap (unitaryKronecker U₁ U₂))
  let Γ := restrictToQSC S (unitaryConj_kronecker_isQuantumSuperchannel U₁ U₂)
  have hS_mem : S ∈ qscSuperchannelExtensions Γ :=
    mem_qscSuperchannelExtensions_iff.mpr
      ⟨unitaryConj_kronecker_isQuantumSuperchannel U₁ U₂,
        fun _ ↦ by rw [coe_restrictToQSC_apply]⟩
  have hExt : flatChoiLift d r d r S ∈
      (superchannelChoiExtensions (flatChoiLift d r d r S)).extremePoints ℝ := by
    change flatChoiLift d r d r
        ((flatChoiLift d r d r).symm (unitaryConjMap (unitaryKronecker U₁ U₂))) ∈ _
    rw [(flatChoiLift d r d r).apply_symm_apply]
    exact unitaryConj_mem_extremePoints_superchannelChoiExtensions U₁ U₂
  exact mem_extremePoints_qscSuperchannelExtensions_of_flatChoiLift hS_mem hExt

/-- Every unitary quantum superchannel $C \mapsto U C U^*$ is an extreme point of the set of
quantum superchannel extensions of its restriction to $SCPTP(d, r)$. -/
theorem unitaryConj_mem_extremePoints_qscSuperchannelExtensions
    {d r : Type*} [Fintype d] [DecidableEq d] [Fintype r] [DecidableEq r]
    [Nonempty d] [Nonempty r]
    (U : Matrix.unitaryGroup (d × r) ℂ)
    (hS : IsQuantumSuperchannel ((flatChoiLift d r d r).symm (unitaryConjMap U))) :
    let S := (flatChoiLift d r d r).symm (unitaryConjMap U)
    let Γ := restrictToQSC S hS
    S ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ := by
  dsimp only
  let S := (flatChoiLift d r d r).symm (unitaryConjMap U)
  let Γ := restrictToQSC S hS
  have hS_mem : S ∈ qscSuperchannelExtensions Γ :=
    mem_qscSuperchannelExtensions_iff.mpr ⟨hS, fun _ ↦ by rw [coe_restrictToQSC_apply]⟩
  have hExt : flatChoiLift d r d r S ∈
      (superchannelChoiExtensions (flatChoiLift d r d r S)).extremePoints ℝ := by
    change flatChoiLift d r d r ((flatChoiLift d r d r).symm (unitaryConjMap U)) ∈ _
    rw [(flatChoiLift d r d r).apply_symm_apply]
    exact unitaryConj_mem_extremePoints_superchannelChoiExtensions_general U
  exact mem_extremePoints_qscSuperchannelExtensions_of_flatChoiLift hS_mem hExt

end UnitaryExtremality

/-! ### Non-Vacuity Witnesses (`Fin 2`) -/

section NonVacuityWitnesses

/-- Concrete `Fin 2` non-vacuity witness for the pre/post-processing realization theorem on
$SCPTP(2, 2)$. -/
theorem exists_pre_post_channels_fin_two :
    ∃ (e : ℕ) (V : CStarMatrix (Fin 2 × Fin e) (Fin 2) ℂ)
      (ψ_pre : CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ]
        CStarMatrix (Fin 2 × Fin e) (Fin 2 × Fin e) ℂ)
      (ψ_post : CStarMatrix (Fin 2 × Fin e) (Fin 2 × Fin e) ℂ →ₗ[ℂ]
        CStarMatrix (Fin 2) (Fin 2) ℂ),
      1 ≤ e ∧ e ≤ 4 ∧ V.conjTranspose * V = 1 ∧
      (∀ ρ, ψ_pre ρ = V * ρ * V.conjTranspose) ∧
      IsCPTP ψ_pre ∧ IsCPTP ψ_post ∧
      ∀ φ : scptpSubmodule (Fin 2) (Fin 2),
        φ.1 = ψ_post.comp ((linearMapTensor φ.1
          (LinearMap.id : Module.End ℂ (CStarMatrix (Fin e) (Fin e) ℂ))).comp ψ_pre) := by
  have hId : IsQuantumSuperchannel
      (LinearMap.id : (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ]
        (CStarMatrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ)) := by
    rw [isQuantumSuperchannel_iff]
    exact ⟨fun _ h ↦ h, fun _ _ _ _ _ h ↦ by simpa using h, fun _ h ↦ h⟩
  simpa [coe_restrictToQSC_apply] using
    exists_pre_post_channels_of_isQSC (isQSC_restrictToQSC _ hId)

/-- Concrete `Fin 2` non-vacuity witness showing two distinct extreme quantum superchannel
extensions in `qscSuperchannelExtensions Γ` for the `2lads` QSC on $SCPTP(2, 2)$. -/
theorem exists_extreme_qscSuperchannelExtension_fin_two :
    let S₁ := (choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt1 (Fin 2))
    let S₂ := (choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)).symm (nonUniqueExt2 (Fin 2))
    let Γ := restrictToQSC S₁ (isQuantumSuperchannel_choiLift_symm_nonUniqueExt1 (Fin 2))
    S₁ ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ ∧
      S₂ ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ ∧ S₁ ≠ S₂ := by
  refine ⟨nonUniqueExt1_mem_extremePoints_qscSuperchannelExtensions (Fin 2),
    nonUniqueExt2_mem_extremePoints_qscSuperchannelExtensions (Fin 2), fun h ↦ ?_⟩
  apply nonUniqueExt1_ne_nonUniqueExt2 (Fin 2)
  have h' := congrArg (choiLift (Fin 2) (Fin 2) (Fin 1) (Fin 1)) h
  simpa using h'

/-- Concrete `Fin 2` non-vacuity witness for unitary conjugation extremality in
`qscSuperchannelExtensions`. -/
theorem exists_unitaryConj_mem_extremePoints_fin_two :
    let U₁ : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let U₂ : Matrix.unitaryGroup (Fin 2) ℂ := 1
    let S := (flatChoiLift (Fin 2) (Fin 2) (Fin 2) (Fin 2)).symm
      (unitaryConjMap (unitaryKronecker U₁ U₂))
    let Γ := restrictToQSC S (unitaryConj_kronecker_isQuantumSuperchannel U₁ U₂)
    S ∈ (qscSuperchannelExtensions Γ).extremePoints ℝ :=
  unitaryConj_kronecker_mem_extremePoints_qscSuperchannelExtensions
    (1 : Matrix.unitaryGroup (Fin 2) ℂ) (1 : Matrix.unitaryGroup (Fin 2) ℂ)

end NonVacuityWitnesses

end Papers.arxiv_2210_00370
