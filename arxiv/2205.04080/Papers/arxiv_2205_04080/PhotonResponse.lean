module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guofeng Zhang, Zhiyuan Dong, "Linear
   quantum systems: a tutorial", arXiv:2205.04080 (v1), https://arxiv.org/abs/2205.04080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SymmetricFock.SecondQuantization
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Papers.arxiv_2205_04080.ControlConcepts

/-!
# Continuous-Mode Single-Photon States and Passive Steady-State Fock Scattering

Formalizes Subsection 7.1 and passive single-photon and multi-channel product Fock scattering in
Subsection 7.2 of Guofeng Zhang and Zhiyuan Dong, *"Linear quantum systems: a tutorial"*,
`arXiv:2205.04080v1`, under standard Lean axioms.

## Main declarations
- `WavePacket`, `MultiWavePacket`, `FieldFock`, `singlePhotonState`, `multiFourierUnitary`,
  `fieldFourierUnitary`, `binIndicator`, `passiveFockScatter`, `multiChannelSinglePhotonProduct`,
  `exists_passive_hurwitz_multiChannelProduct_ne`.

## Source correspondence
- Subsection 7.1 (`1 photon jan21`, `1 photon jan28`, and Itô increment remark, lines 2612–2651):
  `WavePacket`, `FieldFock`, `singlePhotonState`, `inner_singlePhotonState_self_eq_one`,
  `fieldFourierUnitary_singlePhotonState`, `inner_annihilOp_binIndicator_channelSinglePhoton`,
  `norm_sq_setIntegral_Ioc_le_mul_sq_of_ae_le`, `tendsto_norm_sq_setIntegral_Ioc_div_zero`.
- Subsection 7.2 (`eq:rho_inf_g`, `eq:multichannel`, `\label{cor:passive}`, lines 2663–2695):
  `tendsto_exp_sysA_sub_atBot_zero`, `passiveFockScatter_singlePhotonState`,
  `multiChannelSinglePhotonProduct`, `passiveFockScatter_multiChannelSinglePhotonProduct`,
  `passiveFockScatter_multiChannelProduct_of_isDiag`,
  `passiveFockScatter_multiChannelProduct_of_subsingleton`,
  `exists_passive_hurwitz_multiChannelProduct_ne`.
-/

@[expose] public section
namespace Papers.arxiv_2205_04080
open Complex Filter MeasureTheory Matrix SymmetricFock Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap Matrix
variable {ι κ μ : Type*}

private lemma quadA_unfold [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
    [DecidableEq μ] (P : BosonicSLH ι κ μ) :
    quadA P = quadratureUnitary ι * sysA P * (quadratureUnitary ι)ᴴ := rfl
private lemma passiveA_unfold [Fintype κ] (Ωminus : Matrix ι ι ℂ) (Cminus : Matrix κ ι ℂ) :
    passiveA Ωminus Cminus = -Complex.I • Ωminus - (1 / 2 : ℂ) • (Cminusᴴ * Cminus) := rfl
private lemma passiveTransferMatrix_unfold [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Ωminus : Matrix ι ι ℂ) (Cminus : Matrix κ ι ℂ) (S : Matrix κ κ ℂ) (s : ℂ) :
    passiveTransferMatrix Ωminus Cminus S s =
      S - Cminus * (s • 1 + Complex.I • Ωminus + (1 / 2 : ℂ) • (Cminusᴴ * Cminus))⁻¹ *
        Cminusᴴ * S := rfl
private lemma inner_self_eq_ofReal_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : E) : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
private lemma map_ofReal_eq {m n : Type*} {M N : Matrix m n ℝ}
    (h : M.map Complex.ofReal = N.map Complex.ofReal) : M = N :=
  Matrix.ext fun i j ↦ Complex.ofReal_injective (congr_fun (congr_fun h i) j)
private lemma isHurwitzStable_neg_smul_one {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) : (-(c) • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]; intro lam v hv hAv
  have hm : ((-(c) • (1 : Matrix n n ℝ)).map (algebraMap ℝ ℂ)) = (-(c : ℂ)) • 1 := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hm, smul_mulVec, one_mulVec] at hAv; obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
  rw [show lam = -(c : ℂ) from mul_right_cancel₀ hp (congrFun hAv p).symm]; simp [hc]
private lemma memLp_bdd_mul_const {α : Type*} [MeasurableSpace α] {μ_m : Measure α}
    {m g : α → ℂ} {C : ℝ} (hg : MemLp g 2 μ_m) (hm : AEStronglyMeasurable m μ_m)
    (hb : ∀ x, ‖m x‖ ≤ C) : MemLp (fun x ↦ m x * g x) 2 μ_m :=
  hg.of_le_mul (c := max C 0) (hm.mul hg.aestronglyMeasurable) (Eventually.of_forall fun x ↦
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right ((hb x).trans (le_max_left C 0))
      (norm_nonneg _)))
private lemma norm_entry_le_one_of_conjTranspose_mul_self {Θ : Type*} [Fintype Θ] [DecidableEq Θ]
    {M : Matrix Θ Θ ℂ} (hM : Mᴴ * M = 1) (i j : Θ) : ‖M i j‖ ≤ 1 := by
  have hre := congrArg Complex.re (show (Mᴴ * M) j j = 1 by rw [hM]; simp)
  simp only [Matrix.mul_apply, conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
  have hterm : ∀ k : Θ, (star (M k j) * M k j).re = ‖M k j‖ ^ 2 := fun k ↦ by
    rw [Complex.star_def, Complex.conj_mul']; norm_cast
  simp_rw [hterm] at hre; exact (sq_le_one_iff₀ (norm_nonneg _)).mp <| hre ▸
    Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖M k j‖) (Finset.mem_univ i)

section UnitaryPiLp
variable {α Θ : Type*} [MeasurableSpace α] {μ_m : Measure α} [Fintype Θ] [DecidableEq Θ]
theorem memLp_matrixMul (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j)
    (hL : ∀ x, (U x)ᴴ * U x = 1) (ξ : PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m)) (i : Θ) :
    MemLp (fun x ↦ ∑ j : Θ, U x i j * ξ.ofLp j x) 2 μ_m := by
  rw [show (fun x ↦ ∑ j : Θ, U x i j * ξ.ofLp j x) = ∑ j : Θ, fun x ↦ U x i j * ξ.ofLp j x by
    ext x; simp]
  exact Finset.sum_induction (fun j x ↦ U x i j * ξ.ofLp j x) (fun f ↦ MemLp f 2 μ_m)
    (fun _ _ hf hg ↦ hf.add hg) MemLp.zero fun j _ ↦ memLp_bdd_mul_const (Lp.memLp (ξ.ofLp j))
      (hU i j).aestronglyMeasurable (fun x ↦ norm_entry_le_one_of_conjTranspose_mul_self (hL x) i j)
/-- Pointwise matrix-vector action of a measurable left-isometric matrix family on `PiLp 2`. -/
noncomputable def matrixMulPiLp (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j)
    (hL : ∀ x, (U x)ᴴ * U x = 1) (ξ : PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m)) :
    PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m) :=
  WithLp.toLp 2 fun i ↦ (memLp_matrixMul U hU hL ξ i).toLp (fun x ↦ ∑ j : Θ, U x i j * ξ.ofLp j x)
theorem coeFn_matrixMulPiLp (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j)
    (hL : ∀ x, (U x)ᴴ * U x = 1) (ξ : PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m)) (i : Θ) :
    (matrixMulPiLp U hU hL ξ).ofLp i =ᵐ[μ_m] fun x ↦ ∑ j : Θ, U x i j * ξ.ofLp j x :=
  (memLp_matrixMul U hU hL ξ i).coeFn_toLp
theorem matrixMulPiLp_add (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j)
    (hL : ∀ x, (U x)ᴴ * U x = 1) (ξ η : PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m)) :
    matrixMulPiLp U hU hL (ξ + η) = matrixMulPiLp U hU hL ξ + matrixMulPiLp U hU hL η := by
  ext i; filter_upwards [coeFn_matrixMulPiLp U hU hL (ξ + η) i,
    Lp.coeFn_add ((matrixMulPiLp U hU hL ξ).ofLp i) ((matrixMulPiLp U hU hL η).ofLp i),
    coeFn_matrixMulPiLp U hU hL ξ i, coeFn_matrixMulPiLp U hU hL η i,
    eventually_all.mpr fun j : Θ ↦ Lp.coeFn_add (ξ.ofLp j) (η.ofLp j)] with x h1 h2 h3 h4 h5
  simp only [WithLp.ofLp_add, Pi.add_apply] at h1 ⊢
  rw [h1, h2, Pi.add_apply, h3, h4, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h5 j, Pi.add_apply, mul_add]
theorem matrixMulPiLp_smul (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j)
    (hL : ∀ x, (U x)ᴴ * U x = 1) (c : ℂ) (ξ : PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m)) :
    matrixMulPiLp U hU hL (c • ξ) = c • matrixMulPiLp U hU hL ξ := by
  ext i; filter_upwards [coeFn_matrixMulPiLp U hU hL (c • ξ) i,
    Lp.coeFn_smul c ((matrixMulPiLp U hU hL ξ).ofLp i), coeFn_matrixMulPiLp U hU hL ξ i,
    eventually_all.mpr fun j : Θ ↦ Lp.coeFn_smul c (ξ.ofLp j)] with x h1 h2 h3 h4
  simp only [WithLp.ofLp_smul, Pi.smul_apply] at h1 ⊢
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [h4 j, Pi.smul_apply, smul_eq_mul]; ring
theorem matrixMulPiLp_comp (U V : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j)
    (hV : ∀ i j, Measurable fun x ↦ V x i j) (hLU : ∀ x, (U x)ᴴ * U x = 1)
    (hLV : ∀ x, (V x)ᴴ * V x = 1) (hId : ∀ x, U x * V x = 1)
    (ξ : PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m)) :
    matrixMulPiLp U hU hLU (matrixMulPiLp V hV hLV ξ) = ξ := by
  ext i; filter_upwards [coeFn_matrixMulPiLp U hU hLU (matrixMulPiLp V hV hLV ξ) i,
    eventually_all.mpr fun l : Θ ↦ coeFn_matrixMulPiLp V hV hLV ξ l] with x h1 h2
  rw [h1]; calc ∑ l : Θ, U x i l * (matrixMulPiLp V hV hLV ξ).ofLp l x
    _ = ∑ l : Θ, ∑ j : Θ, U x i l * V x l j * ξ.ofLp j x := Finset.sum_congr rfl fun l _ ↦ by
          rw [h2 l, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j : Θ, (U x * V x) i j * ξ.ofLp j x := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by
            simp [Matrix.mul_apply, Finset.sum_mul]
    _ = ξ.ofLp i x := by simp [hId x, Matrix.one_apply]
theorem norm_matrixMulPiLp (U : α → Matrix Θ Θ ℂ) (hU : ∀ i j, Measurable fun x ↦ U x i j)
    (hL : ∀ x, (U x)ᴴ * U x = 1) (ξ : PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m)) :
    ‖matrixMulPiLp U hU hL ξ‖ = ‖ξ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h : ⟪matrixMulPiLp U hU hL ξ, matrixMulPiLp U hU hL ξ⟫_ℂ = ⟪ξ, ξ⟫_ℂ := by
    simp only [PiLp.inner_apply, L2.inner_def]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ L2.integrable_inner _ _,
      ← MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ L2.integrable_inner _ _]
    refine integral_congr_ae ?_
    filter_upwards [eventually_all.mpr fun i : Θ ↦ coeFn_matrixMulPiLp U hU hL ξ i] with x hx
    have hpt : ∀ i : Θ, ⟪(matrixMulPiLp U hU hL ξ).ofLp i x, (matrixMulPiLp U hU hL ξ).ofLp i x⟫_ℂ =
        ∑ j : Θ, ∑ k : Θ, ((U x)ᴴ j i * U x i k) * ⟪ξ.ofLp j x, ξ.ofLp k x⟫_ℂ := fun i ↦ by
      rw [hx i, sum_inner]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ⟪U x i j • ξ.ofLp j x, U x i k • ξ.ofLp k x⟫_ℂ = _
      rw [inner_smul_left, inner_smul_right, conjTranspose_apply, RCLike.star_def]; ring
    simp_rw [hpt]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmul : (∑ k : Θ, ∑ i : Θ, ((U x)ᴴ j i * U x i k) * ⟪ξ.ofLp j x, ξ.ofLp k x⟫_ℂ) =
        ∑ k : Θ, ((U x)ᴴ * U x) j k * ⟪ξ.ofLp j x, ξ.ofLp k x⟫_ℂ :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul]; rfl
    rw [Finset.sum_comm, hmul, Finset.sum_eq_single j]
    · simp [hL x]
    · intro k _ hkj; simp [hL x, Ne.symm hkj]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  rw [inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at h
  exact Complex.ofReal_injective h
/-- Unitary `LinearIsometryEquiv` induced on `PiLp 2` by a measurable unitary matrix family. -/
noncomputable def unitaryMatrixPiLpEquiv (U : α → Matrix Θ Θ ℂ)
    (hmeas : ∀ i j, Measurable fun x ↦ U x i j) (hL : ∀ x, (U x)ᴴ * U x = 1)
    (hR : ∀ x, U x * (U x)ᴴ = 1) :
    PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Θ ↦ Lp ℂ 2 μ_m) where
  toFun := matrixMulPiLp U hmeas hL
  invFun := matrixMulPiLp (fun x ↦ (U x)ᴴ)
    (fun i j ↦ continuous_star.measurable.comp (hmeas j i)) (fun x ↦ by simpa using hR x)
  map_add' := matrixMulPiLp_add U hmeas hL; map_smul' := matrixMulPiLp_smul U hmeas hL
  left_inv := matrixMulPiLp_comp (fun x ↦ (U x)ᴴ) U
    (fun i j ↦ continuous_star.measurable.comp (hmeas j i)) hmeas
    (fun x ↦ by simpa using hR x) hL hL
  right_inv := matrixMulPiLp_comp U (fun x ↦ (U x)ᴴ) hmeas
    (fun i j ↦ continuous_star.measurable.comp (hmeas j i)) hL (fun x ↦ by simpa using hR x) hR
  norm_map' := norm_matrixMulPiLp U hmeas hL
end UnitaryPiLp

/-! ### Subsection 7.1: Continuous-Mode Bosonic Fock Space and Single-Photon States -/
/-- Single-channel temporal wave-packet Hilbert space $L^2(\mathbb{R}, \mathbb{C})$. -/
abbrev WavePacket : Type := MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)
/-- Multi-channel temporal wave-packet Hilbert space $L^2(\mathbb{R}, \mathbb{C})^\kappa$. -/
abbrev MultiWavePacket (κ : Type*) : Type _ := PiLp 2 (fun _ : κ ↦ WavePacket)
/-- Continuous-mode bosonic field Fock space $\Gamma_s(L^2(\mathbb{R}, \mathbb{C})^\kappa)$. -/
abbrev FieldFock (κ : Type*) [Fintype κ] : Type _ := SymmetricFock.SymFock (MultiWavePacket κ)
/-- Continuous-mode field vacuum state $|\Phi_0\rangle$. -/
noncomputable abbrev fieldVacuum (κ : Type*) [Fintype κ] : FieldFock κ := SymmetricFock.vacuum
/-- Embeds a single-channel pulse `f : WavePacket` into channel `j : κ` of `MultiWavePacket κ`. -/
noncomputable def channelWavePacket [DecidableEq κ] (j : κ) (f : WavePacket) : MultiWavePacket κ :=
  PiLp.single 2 j f
@[simp, grind =] theorem inner_channelWavePacket [Fintype κ] [DecidableEq κ] (j k : κ)
    (f g : WavePacket) :
    ⟪channelWavePacket j f, channelWavePacket k g⟫_ℂ = if j = k then ⟪f, g⟫_ℂ else 0 := by
  simp only [channelWavePacket, PiLp.inner_apply]; rw [Finset.sum_eq_single j]
  · by_cases hjk : j = k <;> simp [hjk]
  · intro i _ hij; simp [hij]
  · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
@[simp, grind =] theorem norm_channelWavePacket [Fintype κ] [DecidableEq κ] (j : κ)
    (f : WavePacket) : ‖channelWavePacket j f‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have h := inner_channelWavePacket j j f f; simp only [↓reduceIte] at h
  rw [inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at h
  exact Complex.ofReal_injective h

section FockIntertwining
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private lemma sectorIncl_mem_numberOp_domain (n : ℕ) (ψ : SymSector H n) :
    sectorIncl n ψ ∈ (numberOp (H := H)).domain := by
  rw [numberOp_def, fockWeightOp_domain]; exact sectorIncl_mem_fockWeightDomain _ n ψ
/-- Single-sector Fock states lie in `numberOpSqrt.domain`. -/
theorem sectorIncl_mem_numberOpSqrt_domain (n : ℕ) (ψ : SymSector H n) :
    sectorIncl n ψ ∈ (numberOpSqrt (H := H)).domain :=
  numberOp_domain_le_numberOpSqrt_domain (sectorIncl_mem_numberOp_domain n ψ)
private lemma createSector_zero_symPow_zero (f : H) :
    createSector 0 f (symPow 0 (0 : H)) = symPow 1 f := by
  rw [createSector_symPow 0 f (0 : H)]; norm_num; apply Subtype.ext
  change TensorPow.dirDerivPurePow 1 (0 : H) f = TensorPow.purePow 1 f
  simp [TensorPow.dirDerivPurePow_succ, TensorPow.purePow_succ, TensorPow.purePow_zero]
private lemma createOp_sectorIncl (n : ℕ) (f : H) (ψ : SymSector H n) :
    createOp f (⟨sectorIncl n ψ, sectorIncl_mem_numberOpSqrt_domain n ψ⟩ :
      (numberOpSqrt (H := H)).domain) = sectorIncl (n + 1) (createSector n f ψ) := by
  refine lp.ext (funext fun k ↦ ?_); cases k with
  | zero => change createOp f (⟨sectorIncl n ψ, _⟩ : (numberOpSqrt (H := H)).domain) 0 = _
            rw [createOp_apply_zero, sectorIncl_apply_of_ne (Nat.zero_ne_add_one n)]
  | succ m =>
    change createOp f (⟨sectorIncl n ψ, _⟩ : (numberOpSqrt (H := H)).domain) (m + 1) = _
    rw [createOp_apply_succ]; by_cases hmn : m = n
    · subst hmn; simp
    · rw [sectorIncl_apply_of_ne hmn, map_zero,
        sectorIncl_apply_of_ne (Nat.succ_ne_succ_iff.mpr hmn)]
/-- Unitary second quantization preserves `numberOpSqrt.domain`. -/
theorem secondQuantUnitary_mem_numberOpSqrt_domain (U : H ≃ₗᵢ[ℂ] H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ (numberOpSqrt (H := H)).domain) :
    secondQuantUnitary U Ψ ∈ (numberOpSqrt (H := H)).domain := by
  rw [mem_numberOpSqrt_domain_iff] at hΨ ⊢
  exact hΨ.congr fun n ↦ by rw [secondQuantUnitary_apply, LinearIsometryEquiv.norm_map]
/-- Unitary second quantization intertwines bosonic creation operators. -/
theorem secondQuantUnitary_createOp [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (f : H)
    (Ψ : (numberOpSqrt (H := H)).domain) :
    secondQuantUnitary U (createOp f Ψ) = createOp (U f) (⟨secondQuantUnitary U Ψ,
      secondQuantUnitary_mem_numberOpSqrt_domain U Ψ.2⟩ : (numberOpSqrt (H := H)).domain) := by
  refine lp.ext (funext fun n ↦ ?_); cases n with
  | zero => simp
  | succ m =>
    rw [secondQuantUnitary_apply]
    change symEquiv (m + 1) U (createOp f Ψ (m + 1)) =
      createOp (U f) (⟨secondQuantUnitary U Ψ, _⟩ : (numberOpSqrt (H := H)).domain) (m + 1)
    rw [createOp_apply_succ, createOp_apply_succ, secondQuantUnitary_apply]
    exact symMap_createSector m U.toContinuousLinearEquiv.toContinuousLinearMap f
      ((Ψ : SymFock H) m)
end FockIntertwining

section SinglePhotonStates
variable [Fintype κ]
/-- Continuous-mode single-photon Fock state $|1_\xi\rangle$. -/
noncomputable def singlePhotonState (ξ : MultiWavePacket κ) : FieldFock κ :=
  SymmetricFock.createOp ξ (⟨fieldVacuum κ, SymmetricFock.vacuum_mem_numberOpSqrt_domain⟩ :
    (SymmetricFock.numberOpSqrt (H := MultiWavePacket κ)).domain)
/-- Single-photon state in channel `j : κ` with scalar pulse shape `f : WavePacket`. -/
noncomputable def channelSinglePhoton [DecidableEq κ] (j : κ) (f : WavePacket) : FieldFock κ :=
  singlePhotonState (channelWavePacket j f)
theorem singlePhotonState_eq_sectorIncl (ξ : MultiWavePacket κ) :
    singlePhotonState ξ = SymmetricFock.sectorIncl 1 (SymmetricFock.symPow 1 ξ) := by
  rw [singlePhotonState, show (⟨fieldVacuum κ, vacuum_mem_numberOpSqrt_domain⟩ :
      (numberOpSqrt (H := MultiWavePacket κ)).domain) =
      ⟨sectorIncl 0 (symPow 0 0), sectorIncl_mem_numberOpSqrt_domain 0 _⟩ from
    Subtype.ext vacuum_def, createOp_sectorIncl, createSector_zero_symPow_zero]
theorem singlePhotonState_mem_numberOp_domain (ξ : MultiWavePacket κ) :
    singlePhotonState ξ ∈ (SymmetricFock.numberOp (H := MultiWavePacket κ)).domain :=
  singlePhotonState_eq_sectorIncl ξ ▸ sectorIncl_mem_numberOp_domain 1 _
@[simp, grind =] theorem inner_singlePhotonState (ξ η : MultiWavePacket κ) :
    ⟪singlePhotonState ξ, singlePhotonState η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  rw [singlePhotonState_eq_sectorIncl, singlePhotonState_eq_sectorIncl,
    inner_sectorIncl_left, sectorIncl_apply_same, inner_symPow, pow_one]
@[simp, grind =] theorem norm_singlePhotonState (ξ : MultiWavePacket κ) :
    ‖singlePhotonState ξ‖ = ‖ξ‖ := by
  rw [singlePhotonState_eq_sectorIncl, norm_sectorIncl, norm_symPow, pow_one]
theorem inner_singlePhotonState_self_eq_one {ξ : MultiWavePacket κ} (hξ : ‖ξ‖ = 1) :
    ⟪singlePhotonState ξ, singlePhotonState ξ⟫_ℂ = 1 := by
  rw [inner_singlePhotonState, inner_self_eq_ofReal_norm_sq, hξ]; simp
end SinglePhotonStates
/-- Multi-channel Plancherel Fourier unitary on `MultiWavePacket κ`. -/
noncomputable def multiFourierUnitary (κ : Type*) [Fintype κ] :
    MultiWavePacket κ ≃ₗᵢ[ℂ] MultiWavePacket κ :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : κ ↦ MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ
@[simp, grind =] theorem multiFourierUnitary_apply [Fintype κ] (ξ : MultiWavePacket κ) (k : κ) :
    (multiFourierUnitary κ ξ).ofLp k = MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ (ξ.ofLp k) := rfl
/-- Second-quantized Fock-space Fourier unitary $\Gamma(\mathcal{F}_\kappa)$. -/
noncomputable def fieldFourierUnitary (κ : Type*) [Fintype κ] : FieldFock κ ≃ₗᵢ[ℂ] FieldFock κ :=
  SymmetricFock.secondQuantUnitary (multiFourierUnitary κ)
theorem fieldFourierUnitary_singlePhotonState [Fintype κ] (ξ : MultiWavePacket κ) :
    fieldFourierUnitary κ (singlePhotonState ξ) = singlePhotonState (multiFourierUnitary κ ξ) := by
  rw [fieldFourierUnitary, singlePhotonState, secondQuantUnitary_createOp, singlePhotonState]
  exact congrArg (createOp _) (Subtype.ext (secondQuantUnitary_vacuum (multiFourierUnitary κ)))

/-! ### Quantum Itô Increment Scaling of Single-Photon States -/
/-- Indicator wave packet $\mathbf{1}_{(t, t + h]} \in L^2(\mathbb{R}, \mathbb{C})$. -/
noncomputable def binIndicator (t h : ℝ) : WavePacket :=
  MeasureTheory.indicatorConstLp 2 measurableSet_Ioc
    (by simp : MeasureTheory.volume (Set.Ioc t (t + h)) ≠ ∞) (1 : ℂ)
private lemma norm_sq_binIndicator (t : ℝ) {h : ℝ} (hh : 0 ≤ h) : ‖binIndicator t h‖ ^ 2 = h := by
  have h1 := inner_self_eq_ofReal_norm_sq (binIndicator t h)
  have h2 : ⟪binIndicator t h, binIndicator t h⟫_ℂ =
      (volume.real (Set.Ioc t (t + h) ∩ Set.Ioc t (t + h)) : ℂ) :=
    MeasureTheory.L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) (μ := volume)
      (s := Set.Ioc t (t + h)) (t := Set.Ioc t (t + h)) measurableSet_Ioc measurableSet_Ioc
      (by simp) (by simp)
  exact Complex.ofReal_injective (h1.symm.trans (h2.trans (by
    simp [Measure.real, Real.volume_Ioc, hh])))
private lemma norm_binIndicator_zero_one : ‖binIndicator 0 1‖ = 1 :=
  (sq_eq_one_iff.mp (norm_sq_binIndicator 0 zero_le_one)).resolve_right
    (by linarith [norm_nonneg (binIndicator 0 1)])
@[simp, grind =] theorem inner_binIndicator_wavePacket (t h : ℝ) (ξ : WavePacket) :
    ⟪binIndicator t h, ξ⟫_ℂ = ∫ τ in Set.Ioc t (t + h), ξ τ :=
  MeasureTheory.L2.inner_indicatorConstLp_one measurableSet_Ioc _ ξ
/-- Action of the field annihilation increment over $(t, t + h]$ on `channelSinglePhoton j ξ`. -/
theorem annihilOp_binIndicator_channelSinglePhoton [Fintype κ] [DecidableEq κ] (j : κ)
    (ξ : WavePacket) (t h : ℝ) :
    SymmetricFock.annihilOp (channelWavePacket j (binIndicator t h))
      ⟨channelSinglePhoton j ξ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain
        (singlePhotonState_mem_numberOp_domain _)⟩ =
      (∫ τ in Set.Ioc t (t + h), ξ τ) • fieldVacuum κ := by
  let hvac := SymmetricFock.vacuum_mem_numberOp_domain (H := MultiWavePacket κ)
  have hccr := SymmetricFock.annihilOp_createOp_sub_createOp_annihilOp
    (channelWavePacket j (binIndicator t h)) (channelWavePacket j ξ) hvac
  have hcr0 : SymmetricFock.createOp (channelWavePacket j ξ)
      ⟨SymmetricFock.annihilOp (channelWavePacket j (binIndicator t h))
        ⟨vacuum, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain hvac⟩,
      SymmetricFock.annihilOp_mem_numberOpSqrt_domain _ hvac⟩ = 0 :=
    (congrArg (SymmetricFock.createOp (channelWavePacket j ξ))
      (Subtype.ext (SymmetricFock.annihilOp_vacuum _))).trans (LinearPMap.map_zero _)
  rw [hcr0, sub_zero, inner_channelWavePacket] at hccr
  simp only [↓reduceIte, inner_binIndicator_wavePacket] at hccr; exact hccr
/-- Expectation $\langle 1_\xi \mid d\mathbf{B}_{\mathrm{in}}^\ast d\mathbf{B}_{\mathrm{in}} \mid
1_\xi \rangle = \left|\int_t^{t+h} \xi(\tau)\,d\tau\right|^2$. -/
theorem inner_annihilOp_binIndicator_channelSinglePhoton [Fintype κ] [DecidableEq κ] (j : κ)
    (ξ : WavePacket) (t h : ℝ) :
    ⟪SymmetricFock.annihilOp (channelWavePacket j (binIndicator t h))
        ⟨channelSinglePhoton j ξ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain
          (singlePhotonState_mem_numberOp_domain _)⟩,
      SymmetricFock.annihilOp (channelWavePacket j (binIndicator t h))
        ⟨channelSinglePhoton j ξ, SymmetricFock.numberOp_domain_le_numberOpSqrt_domain
          (singlePhotonState_mem_numberOp_domain _)⟩⟫_ℂ =
      ((‖∫ τ in Set.Ioc t (t + h), ξ τ‖ ^ 2 : ℝ) : ℂ) := by
  rw [annihilOp_binIndicator_channelSinglePhoton, inner_smul_left, inner_smul_right,
    inner_vacuum_self, mul_one, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
private lemma integrable_norm_sq_wavePacket (ξ : WavePacket) :
    Integrable (fun τ : ℝ ↦ ‖ξ τ‖ ^ 2) volume :=
  (L2.integrable_inner (𝕜 := ℂ) ξ ξ).norm.congr <| Eventually.of_forall fun τ ↦ by
    change ‖⟪ξ τ, ξ τ⟫_ℂ‖ = ‖ξ τ‖ ^ 2
    rw [inner_self_eq_ofReal_norm_sq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
/-- Cauchy–Schwarz time-bin bound $\left|\int_t^{t+h} \xi\right|^2 \le h \int_t^{t+h} \|\xi\|^2$. -/
theorem norm_sq_setIntegral_Ioc_le (ξ : WavePacket) (t : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ‖∫ τ in Set.Ioc t (t + h), ξ τ‖ ^ 2 ≤ h * ∫ τ in Set.Ioc t (t + h), ‖ξ τ‖ ^ 2 := by
  let s := Set.Ioc t (t + h); have hs : MeasurableSet s := measurableSet_Ioc
  let g_mem : MemLp (s.indicator ξ) 2 volume := (Lp.memLp ξ).indicator hs.nullMeasurableSet
  let g : WavePacket := g_mem.toLp (s.indicator ξ)
  have hint_eq : ∫ τ in s, ξ τ = ⟪binIndicator t h, g⟫_ℂ := by
    rw [inner_binIndicator_wavePacket]; refine setIntegral_congr_ae hs ?_
    filter_upwards [g_mem.coeFn_toLp] with τ hτ hτs; rw [hτ, Set.indicator_of_mem hτs]
  have hcs0 : ‖⟪binIndicator t h, g⟫_ℂ‖ ≤ ‖binIndicator t h‖ * ‖g‖ := norm_inner_le_norm _ _
  have hcs := pow_le_pow_left₀ (norm_nonneg _) hcs0 2
  rw [← hint_eq, mul_pow, norm_sq_binIndicator t hh] at hcs
  have hg_sq : ‖g‖ ^ 2 = ∫ τ in s, ‖ξ τ‖ ^ 2 := by
    have h1 : Complex.reCLM (∫ τ : ℝ, ⟪g τ, g τ⟫_ℂ) = ‖g‖ ^ 2 := by
      have h0 := congrArg Complex.re (inner_self_eq_ofReal_norm_sq g)
      rwa [Complex.ofReal_re, L2.inner_def] at h0
    rw [← h1, ← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g), ← integral_indicator hs]
    refine integral_congr_ae ?_; filter_upwards [g_mem.coeFn_toLp] with τ hτ
    change (⟪g τ, g τ⟫_ℂ).re = s.indicator (fun x ↦ ‖ξ x‖ ^ 2) τ
    rw [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re, hτ]; by_cases hτs : τ ∈ s <;> simp [hτs]
  rwa [hg_sq] at hcs
/-- Quadratic $O(h^2)$ bound $\left|\int_t^{t+h} \xi(\tau)\,d\tau\right|^2 \le C^2 h^2$. -/
theorem norm_sq_setIntegral_Ioc_le_mul_sq_of_ae_le (ξ : WavePacket) (t : ℝ) {h C : ℝ}
    (hh : 0 ≤ h) (hb : ∀ᵐ τ ∂volume.restrict (Set.Ioc t (t + h)), ‖ξ τ‖ ≤ C) :
    ‖∫ τ in Set.Ioc t (t + h), ξ τ‖ ^ 2 ≤ C ^ 2 * h ^ 2 := by
  have h2 : ∫ τ in Set.Ioc t (t + h), ‖ξ τ‖ ^ 2 ≤ ∫ _ in Set.Ioc t (t + h), C ^ 2 :=
    integral_mono_ae (integrable_norm_sq_wavePacket ξ).integrableOn (integrableOn_const (by simp))
      (hb.mono fun _ hτ ↦ pow_le_pow_left₀ (norm_nonneg _) hτ 2)
  have hconst : (∫ _ in Set.Ioc t (t + h), C ^ 2) = h * C ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]; simp [hh]
  rw [hconst] at h2
  exact (norm_sq_setIntegral_Ioc_le ξ t hh).trans
    ((mul_le_mul_of_nonneg_left h2 hh).trans_eq (by ring))
/-- Universal $o(h)$ quantum Itô vanishing $\lim_{h \to 0^+} h^{-1}\left|\int_t^{t+h} \xi\right|^2
= 0$ for every `ξ : WavePacket`. -/
theorem tendsto_norm_sq_setIntegral_Ioc_div_zero (ξ : WavePacket) (t : ℝ) :
    Tendsto (fun h : ℝ ↦ ‖∫ τ in Set.Ioc t (t + h), ξ τ‖ ^ 2 / h) (𝓝[>] 0) (𝓝 0) := by
  have hsq_int := integrable_norm_sq_wavePacket ξ
  let F : ℝ → ℝ → ℝ := fun h τ ↦ (Set.Ioc t (t + h)).indicator (fun x ↦ ‖ξ x‖ ^ 2) τ
  have hlim_int : Tendsto (fun h : ℝ ↦ ∫ τ in Set.Ioc t (t + h), ‖ξ τ‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simp_rw [← integral_indicator measurableSet_Ioc]
    have hdom := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (l := 𝓝[>] (0 : ℝ)) (μ := volume) (F := F) (f := fun _ ↦ (0 : ℝ)) (fun τ ↦ ‖ξ τ‖ ^ 2)
      (Eventually.of_forall fun _ ↦ hsq_int.aestronglyMeasurable.indicator measurableSet_Ioc)
      (Eventually.of_forall fun h ↦ Eventually.of_forall fun τ ↦ by
        by_cases hτ : τ ∈ Set.Ioc t (t + h) <;> simp [F, hτ]) hsq_int
      (Eventually.of_forall fun τ ↦ by
        by_cases hτ : τ ≤ t
        · exact tendsto_const_nhds.congr' (Eventually.of_forall fun h ↦ by
            simp [F, show τ ∉ Set.Ioc t (t + h) from fun hm ↦ by linarith [hm.1]])
        · push Not at hτ; refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hτ)] with h hh
          simp [F, show τ ∉ Set.Ioc t (t + h) from fun hm ↦ by linarith [hm.2, hh.2]])
    simpa [F] using hdom
  refine squeeze_zero' ?_ ?_ hlim_int
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h); exact div_nonneg (sq_nonneg _) hh.le
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [div_le_iff₀ hh, mul_comm]; exact norm_sq_setIntegral_Ioc_le ξ t hh.le

/-! ### Subsection 7.2: Hurwitz Passive Scattering, Product States, and HOM Counterexample -/
section HurwitzScattering
open scoped Matrix.Norms.L2Operator
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
/-- Under Hurwitz stability, `s • 1 - sysA P` is invertible whenever `0 ≤ s.re`. -/
theorem isUnit_sub_sysA_of_re_nonneg (P : BosonicSLH ι κ μ)
    (hH : P.toQuadratureSLH.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - sysA P) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨z, hz, hMz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hAz : sysA P *ᵥ z = s • z := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hMz; exact hMz.symm
  let v : ι ⊕ ι → ℂ := quadratureUnitary ι *ᵥ z
  have hv_ne : v ≠ 0 := fun hv0 ↦ hz <| by
    simpa [v, mulVec_mulVec] using congrArg ((quadratureUnitary ι)ᴴ *ᵥ ·) hv0
  have hAv : (realSysA P.toQuadratureSLH).map (algebraMap ℝ ℂ) *ᵥ v = s • v := by
    rw [show (algebraMap ℝ ℂ : ℝ → ℂ) = Complex.ofReal from rfl,
      map_ofReal_realSysA_toQuadratureSLH, quadA_unfold]
    calc (quadratureUnitary ι * sysA P * (quadratureUnitary ι)ᴴ) *ᵥ (quadratureUnitary ι *ᵥ z)
      _ = quadratureUnitary ι *ᵥ (sysA P *ᵥ (((quadratureUnitary ι)ᴴ * quadratureUnitary ι) *ᵥ z))
          := by simp [mulVec_mulVec, Matrix.mul_assoc]
      _ = s • v := by rw [conjTranspose_mul_quadratureUnitary, one_mulVec, hAz, mulVec_smul]
  linarith [(Matrix.isHurwitzStable_iff_forall_eigenvector _).mp hH s v hv_ne hAv]
/-- Remote-past washout $e^{\mathcal{A}(t - t_0)} \breve{\alpha} \to 0$ as $t_0 \to -\infty$. -/
theorem tendsto_exp_sysA_sub_atBot_zero (P : BosonicSLH ι κ μ)
    (hH : P.toQuadratureSLH.IsHurwitzStable) (α_c : ι → ℂ) (t : ℝ) :
    Tendsto (fun t₀ : ℝ ↦ NormedSpace.exp (((t - t₀ : ℝ) : ℂ) • sysA P) *ᵥ doubledVec α_c)
      atBot (𝓝 0) := by
  let _ : NormedAlgebra ℚ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := .restrictScalars ℚ ℝ _
  let Uu : (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ˣ := ⟨quadratureUnitary ι, (quadratureUnitary ι)ᴴ,
    quadratureUnitary_mul_conjTranspose, conjTranspose_mul_quadratureUnitary⟩
  have hexp : ∀ τ : ℝ, NormedSpace.exp ((τ : ℂ) • sysA P) = (quadratureUnitary ι)ᴴ *
      (NormedSpace.exp (τ • realSysA P.toQuadratureSLH)).map (algebraMap ℝ ℂ) *
      quadratureUnitary ι := fun τ ↦ by
    have hmap : (τ • realSysA P.toQuadratureSLH).map (algebraMap ℝ ℂ) = (τ : ℂ) • quadA P := by
      change (τ • realSysA P.toQuadratureSLH).map Complex.ofReal = (τ : ℂ) • quadA P
      rw [← map_ofReal_realSysA_toQuadratureSLH]; ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have h1 : (τ : ℂ) • sysA P = ((Uu⁻¹ : (Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ˣ) : Matrix _ _ ℂ) *
        ((τ • realSysA P.toQuadratureSLH).map (algebraMap ℝ ℂ)) * (Uu : Matrix _ _ ℂ) := by
      rw [hmap]; change (τ : ℂ) • sysA P =
        (quadratureUnitary ι)ᴴ * ((τ : ℂ) • quadA P) * quadratureUnitary ι
      simp [quadA_unfold, Matrix.mul_assoc]
    rw [h1, Matrix.exp_units_conj', ← Matrix.exp_map_ofReal]; rfl
  have htop : Tendsto (fun τ : ℝ ↦ NormedSpace.exp ((τ : ℂ) • sysA P) *ᵥ doubledVec α_c)
      atTop (𝓝 0) := by
    simp_rw [hexp]
    have hcm : Continuous (fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦ M.map (algebraMap ℝ ℂ)) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
    have hc_mat : Continuous fun M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ ↦
        (quadratureUnitary ι)ᴴ * M.map (algebraMap ℝ ℂ) * quadratureUnitary ι :=
      (continuous_const.matrix_mul hcm).matrix_mul continuous_const
    have h0 := ((Continuous.matrix_mulVec hc_mat
      (continuous_const (y := doubledVec α_c))).tendsto 0).comp hH.tendsto_exp_smul_atTop_zero
    have h0m : (0 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ).map (algebraMap ℝ ℂ) = 0 := by ext; simp
    simpa [h0m, Function.comp_def] using h0
  exact htop.comp ((Filter.tendsto_atTop_add_const_left atBot t tendsto_neg_atBot_atTop).congr
    fun t₀ ↦ (sub_eq_add_neg t t₀).symm)
/-- Under Hurwitz stability and passivity, `s • 1 - passiveA` is invertible on `0 ≤ s.re`. -/
theorem isUnit_sub_passiveA_of_re_nonneg (P : BosonicSLH ι κ μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) {s : ℂ} (hs : 0 ≤ s.re) :
    IsUnit (s • (1 : Matrix ι ι ℂ) - passiveA P.Ωminus P.Cminus) := by
  have hsys := (isUnit_iff_isUnit_det _).mp (isUnit_sub_sysA_of_re_nonneg P hH hs)
  have hblk : s • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) - sysA P = fromBlocks
      (s • 1 - passiveA P.Ωminus P.Cminus) 0 0 (s • 1 - conjMat (passiveA P.Ωminus P.Cminus)) := by
    rw [sysA_eq_doubledUp_passiveA P hP, doubledUp_def, conjMat_zero]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hblk, det_fromBlocks_zero₂₁] at hsys
  exact (isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hsys)
/-- Imaginary-axis unitarity of $\Xi_{G^-}[\imath\omega]$ for Hurwitz-stable passive systems. -/
theorem passiveTransferMatrix_imagAxis_unitary_of_isHurwitzStable (P : BosonicSLH ι κ μ)
    (hP : P.IsPassive) (hH : P.toQuadratureSLH.IsHurwitzStable) (ω : ℝ) :
    (passiveTransferMatrix P.Ωminus P.Cminus P.S (Complex.I * (ω : ℂ)))ᴴ *
        passiveTransferMatrix P.Ωminus P.Cminus P.S (Complex.I * (ω : ℂ)) = 1 ∧
      passiveTransferMatrix P.Ωminus P.Cminus P.S (Complex.I * (ω : ℂ)) *
        (passiveTransferMatrix P.Ωminus P.Cminus P.S (Complex.I * (ω : ℂ)))ᴴ = 1 := by
  have hω := isUnit_sub_passiveA_of_re_nonneg P hP hH (s := Complex.I * (ω : ℂ)) (by simp)
  have hL := passiveTransferMatrix_imagAxis_unitary P.Ωminus P.Cminus P.S P.hΩminus P.hS_mul ω hω
  exact ⟨hL, mul_eq_one_comm.mp hL⟩
private lemma measurable_nonsing_inv {n : Type*} [Fintype n] [DecidableEq n] {α : Type*}
    [MeasurableSpace α] {F : α → Matrix n n ℂ} (hF : ∀ i j, Measurable fun x ↦ F x i j)
    (i j : n) : Measurable fun x ↦ (F x)⁻¹ i j := by
  have hdet : Measurable fun x ↦ (F x).det := by
    simp only [Matrix.det_apply]; exact Finset.measurable_sum _ fun σ _ ↦
      (Finset.measurable_prod _ fun k _ ↦ hF (σ k) k).const_smul (Equiv.Perm.sign σ)
  have hadj : ∀ a b : n, Measurable fun x ↦ (F x).adjugate a b := fun a b ↦ by
    simp only [Matrix.adjugate_apply, Matrix.det_apply]; refine Finset.measurable_sum _ fun σ _ ↦
      (Finset.measurable_prod _ fun k _ ↦ ?_).const_smul (Equiv.Perm.sign σ)
    by_cases hk : σ k = b <;> simp [Matrix.updateRow_apply, hk, hF]
  simp_rw [show ∀ x, (F x)⁻¹ i j = Ring.inverse (F x).det * (F x).adjugate i j from fun x ↦ by
    rw [Matrix.inv_def]; rfl, Ring.inverse_eq_inv']; exact hdet.inv.mul (hadj i j)
/-- Entrywise measurability of $\nu \mapsto \Xi_{G^-}[\imath(2\pi\nu)]$. -/
theorem measurable_passiveTransferMatrix (P : BosonicSLH ι κ μ) (j k : κ) :
    Measurable fun ν : ℝ ↦ passiveTransferMatrix P.Ωminus P.Cminus P.S
      (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) j k := by
  let s : ℝ → ℂ := fun ν ↦ Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)
  have hs : Measurable s := measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp (measurable_const.mul measurable_id))
  let M : ℝ → Matrix ι ι ℂ :=
    fun ν ↦ s ν • 1 + Complex.I • P.Ωminus + (1 / 2 : ℂ) • (P.Cminusᴴ * P.Cminus)
  have hM : ∀ a b : ι, Measurable fun ν ↦ M ν a b := fun a b ↦ by
    simp only [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact ((hs.mul measurable_const).add measurable_const).add measurable_const
  simp only [passiveTransferMatrix_unfold, Matrix.sub_apply, Matrix.mul_apply]
  refine measurable_const.sub (Finset.measurable_sum _ fun _ _ ↦
    (Finset.measurable_sum _ fun b _ ↦ (Finset.measurable_sum _ fun a _ ↦
      measurable_const.mul (measurable_nonsing_inv hM a b)).mul measurable_const).mul
    measurable_const)
/-- Frequency-domain unitary wave-packet scattering operator multiplying channel spectra by
$\Xi_{G^-}[\imath (2\pi\nu)]$. -/
noncomputable def passiveFreqScatter (P : BosonicSLH ι κ μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) : MultiWavePacket κ ≃ₗᵢ[ℂ] MultiWavePacket κ :=
  unitaryMatrixPiLpEquiv
    (fun ν : ℝ ↦ passiveTransferMatrix P.Ωminus P.Cminus P.S
      (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ))) (measurable_passiveTransferMatrix P)
    (fun ν ↦ (passiveTransferMatrix_imagAxis_unitary_of_isHurwitzStable P hP hH
      (2 * Real.pi * ν)).1)
    (fun ν ↦ (passiveTransferMatrix_imagAxis_unitary_of_isHurwitzStable P hP hH
      (2 * Real.pi * ν)).2)
/-- Almost-everywhere pointwise action of `passiveFreqScatter`. -/
theorem coeFn_passiveFreqScatter (P : BosonicSLH ι κ μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) (ξ : MultiWavePacket κ) (j : κ) :
    (passiveFreqScatter P hP hH ξ).ofLp j =ᵐ[volume] fun ν : ℝ ↦
      (passiveTransferMatrix P.Ωminus P.Cminus P.S
        (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) *ᵥ fun k ↦ ξ.ofLp k ν) j :=
  coeFn_matrixMulPiLp _ (measurable_passiveTransferMatrix P)
    (fun ν ↦ (passiveTransferMatrix_imagAxis_unitary_of_isHurwitzStable P hP hH
      (2 * Real.pi * ν)).1) ξ j
/-- Time-domain steady-state passive scattering unitary on `MultiWavePacket κ`. -/
noncomputable def passiveScatterUnitary (P : BosonicSLH ι κ μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) : MultiWavePacket κ ≃ₗᵢ[ℂ] MultiWavePacket κ :=
  ((multiFourierUnitary κ).trans (passiveFreqScatter P hP hH)).trans (multiFourierUnitary κ).symm
@[simp, grind =] theorem multiFourierUnitary_passiveScatterUnitary (P : BosonicSLH ι κ μ)
    (hP : P.IsPassive) (hH : P.toQuadratureSLH.IsHurwitzStable) (ξ : MultiWavePacket κ) :
    multiFourierUnitary κ (passiveScatterUnitary P hP hH ξ) =
      passiveFreqScatter P hP hH (multiFourierUnitary κ ξ) := by simp [passiveScatterUnitary]
/-- Second-quantized steady-state Fock-space scattering unitary $\Gamma(U_{G^-})$. -/
noncomputable def passiveFockScatter (P : BosonicSLH ι κ μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) : FieldFock κ ≃ₗᵢ[ℂ] FieldFock κ :=
  SymmetricFock.secondQuantUnitary (passiveScatterUnitary P hP hH)
/-- Single-photon steady-state scattering of any $m$-channel superposition $|1_\xi\rangle$. -/
theorem passiveFockScatter_singlePhotonState (P : BosonicSLH ι κ μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) (ξ : MultiWavePacket κ) :
    passiveFockScatter P hP hH (singlePhotonState ξ) =
      singlePhotonState (passiveScatterUnitary P hP hH ξ) ∧
    ∀ j : κ, (multiFourierUnitary κ (passiveScatterUnitary P hP hH ξ)).ofLp j =ᵐ[volume]
      fun ν : ℝ ↦ (passiveTransferMatrix P.Ωminus P.Cminus P.S
        (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) *ᵥ
          fun k ↦ (multiFourierUnitary κ ξ).ofLp k ν) j := by
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [passiveFockScatter, singlePhotonState, secondQuantUnitary_createOp, singlePhotonState]
    exact congrArg (createOp _) (Subtype.ext (secondQuantUnitary_vacuum _))
  · rw [multiFourierUnitary_passiveScatterUnitary]; exact coeFn_passiveFreqScatter P hP hH _ j
end HurwitzScattering

section MultiChannelProduct
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- Sector-level iterated bosonic creation state of a finite list of wave packets. -/
noncomputable def symSectorCreateList : (L : List H) → SymSector H L.length
  | [] => symPow 0 (0 : H) | f :: L => createSector L.length f (symSectorCreateList L)
/-- Fock-space iterated creation state $a^\ast(f_1)\cdots a^\ast(f_r)|\Phi_0\rangle$. -/
noncomputable def fockCreateList (L : List H) : SymFock H :=
  sectorIncl L.length (symSectorCreateList L)
theorem fockCreateList_mem_numberOpSqrt_domain (L : List H) :
    fockCreateList L ∈ (numberOpSqrt (H := H)).domain :=
  sectorIncl_mem_numberOpSqrt_domain L.length (symSectorCreateList L)
theorem fockCreateList_cons (f : H) (L : List H) : fockCreateList (f :: L) =
    createOp f (⟨fockCreateList L, fockCreateList_mem_numberOpSqrt_domain L⟩ :
      (numberOpSqrt (H := H)).domain) := (createOp_sectorIncl L.length f _).symm
theorem fockCreateList_perm {L₁ L₂ : List H} (hp : L₁.Perm L₂) :
    fockCreateList L₁ = fockCreateList L₂ := by
  induction hp with
  | nil => rfl
  | cons x _ ih => rw [fockCreateList_cons, fockCreateList_cons]; exact congrArg _ (Subtype.ext ih)
  | swap x y L =>
    exact congrArg (sectorIncl (L.length + 2))
      (DFunLike.congr_fun (createSector_comm L.length y x) (symSectorCreateList L))
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- Permutation-invariant product creation state $\prod_{a \in s} a^\ast(v_a)|\Phi_0\rangle$. -/
noncomputable def fockCreateFinset {α : Type*} (s : Finset α) (v : α → H) : SymFock H :=
  fockCreateList (s.toList.map v)
theorem fockCreateList_eq_fockCreateFinset {α : Type*} (s : Finset α) (v : α → H) (L : List α)
    (hL : Multiset.ofList L = s.1) : fockCreateList (L.map v) = fockCreateFinset s v :=
  fockCreateList_perm ((Multiset.coe_eq_coe.mp (hL.trans (Finset.coe_toList s).symm)).map v)
theorem secondQuantUnitary_fockCreateList [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) :
    ∀ L : List H, secondQuantUnitary U (fockCreateList L) = fockCreateList (L.map U)
  | [] => secondQuantUnitary_vacuum U
  | f :: L => by
    rw [fockCreateList_cons, secondQuantUnitary_createOp]
    exact (congrArg (createOp (U f)) (Subtype.ext (secondQuantUnitary_fockCreateList U L))).trans
      (fockCreateList_cons (U f) (L.map U)).symm
/-- Unitary second quantization intertwines `fockCreateFinset`. -/
theorem secondQuantUnitary_fockCreateFinset [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) {α : Type*}
    (s : Finset α) (v : α → H) :
    secondQuantUnitary U (fockCreateFinset s v) = fockCreateFinset s (fun a ↦ U (v a)) :=
  (secondQuantUnitary_fockCreateList U (s.toList.map v)).trans (by rw [List.map_map]; rfl)
private lemma annihilSector_symSectorCreateList_eq_zero (f : H) :
    ∀ (g : H) (L : List H), (∀ u ∈ g :: L, ⟪f, u⟫_ℂ = 0) →
      annihilSector L.length f (symSectorCreateList (g :: L)) = 0
  | g, [], horth => by
    change annihilSector 0 f (createSector 0 g (symPow 0 0)) = 0
    rw [annihilSector_createSector_zero, horth g List.mem_cons_self, zero_smul]
  | g, h :: L, horth => by
    have hccr := annihilSector_createSector_succ L.length f g (symSectorCreateList (h :: L))
    rw [annihilSector_symSectorCreateList_eq_zero f h L (fun u hu ↦ horth u
      (List.mem_cons_of_mem g hu)), map_zero, sub_zero, horth g List.mem_cons_self, zero_smul]
      at hccr; exact hccr
private lemma norm_symSectorCreateList :
    ∀ {L : List H}, L.Pairwise (fun a b ↦ ⟪a, b⟫_ℂ = 0) →
      ‖symSectorCreateList L‖ = (L.map norm).prod
  | [], _ => by simp [symSectorCreateList]
  | [f], _ => by simp [symSectorCreateList, createSector_zero_symPow_zero]
  | f :: g :: L, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨horth_f, hpw_tail⟩
    have hccr := annihilSector_createSector_succ L.length f f (symSectorCreateList (g :: L))
    rw [annihilSector_symSectorCreateList_eq_zero f g L horth_f, map_zero, sub_zero] at hccr
    have hinn : ⟪symSectorCreateList (f :: g :: L), symSectorCreateList (f :: g :: L)⟫_ℂ =
        ⟪f, f⟫_ℂ * ⟪symSectorCreateList (g :: L), symSectorCreateList (g :: L)⟫_ℂ := by
      change ⟪createSector (L.length + 1) f (symSectorCreateList (g :: L)),
        createSector (L.length + 1) f (symSectorCreateList (g :: L))⟫_ℂ = _
      rw [inner_createSector_left, hccr, inner_smul_right]
    have hre := congrArg Complex.re hinn
    simp only [inner_self_eq_ofReal_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hih := norm_symSectorCreateList hpw_tail
    have hprod_nn : 0 ≤ ((g :: L).map norm).prod :=
      List.prod_nonneg fun r hr ↦ by rcases List.mem_map.mp hr with ⟨u, _, rfl⟩; exact norm_nonneg u
    rw [List.map_cons, List.prod_cons, ← hih]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (hih ▸ hprod_nn))).mp
      (hre.trans (mul_pow _ _ _).symm)
/-- Product-of-norms identity for pairwise orthogonal creation modes in `SymFock H`. -/
theorem norm_fockCreateFinset_of_pairwise_orthogonal {α : Type*} (s : Finset α) (v : α → H)
    (horth : Set.Pairwise (s : Set α) fun a b ↦ ⟪v a, v b⟫_ℂ = 0) :
    ‖fockCreateFinset s v‖ = ∏ a ∈ s, ‖v a‖ := by
  rw [fockCreateFinset, fockCreateList, norm_sectorIncl, norm_symSectorCreateList, List.map_map]
  · change (Multiset.map (fun a ↦ ‖v a‖) (Multiset.ofList s.toList)).prod = _
    rw [Finset.coe_toList]; rfl
  · rw [List.pairwise_map]; exact s.nodup_toList.imp_of_mem fun {a b} ha hb hab ↦
      horth (Finset.mem_toList.mp ha) (Finset.mem_toList.mp hb) hab
end MultiChannelProduct

section Theorem71AndHOM
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
/-- Multi-channel $m$-photon product state $|\Psi_\mu\rangle$ with one photon per channel. -/
noncomputable def multiChannelSinglePhotonProduct (μ_p : κ → WavePacket) : FieldFock κ :=
  fockCreateFinset Finset.univ fun k ↦ channelWavePacket k (μ_p k)
@[simp, grind =] theorem norm_multiChannelSinglePhotonProduct (μ_p : κ → WavePacket) :
    ‖multiChannelSinglePhotonProduct μ_p‖ = ∏ k : κ, ‖μ_p k‖ := by
  rw [multiChannelSinglePhotonProduct, norm_fockCreateFinset_of_pairwise_orthogonal]
  · exact Finset.prod_congr rfl fun k _ ↦ norm_channelWavePacket k (μ_p k)
  · intro j _ k _ hjk; simp [hjk]
/-- General steady-state output of a Hurwitz-stable passive system driven by $|\Psi_\mu\rangle$. -/
theorem passiveFockScatter_multiChannelSinglePhotonProduct (P : BosonicSLH ι κ μ)
    (hP : P.IsPassive) (hH : P.toQuadratureSLH.IsHurwitzStable) (μ_p : κ → WavePacket) :
    passiveFockScatter P hP hH (multiChannelSinglePhotonProduct μ_p) =
      fockCreateFinset Finset.univ
        (fun k ↦ passiveScatterUnitary P hP hH (channelWavePacket k (μ_p k))) :=
  secondQuantUnitary_fockCreateFinset (passiveScatterUnitary P hP hH) Finset.univ _
/-- Factorized product output when $\Xi_{G^-}[\imath\omega]$ is diagonal at all frequencies. -/
theorem passiveFockScatter_multiChannelProduct_of_isDiag (P : BosonicSLH ι κ μ) (hP : P.IsPassive)
    (hH : P.toQuadratureSLH.IsHurwitzStable) (hdiag : ∀ ω : ℝ,
      Matrix.IsDiag (passiveTransferMatrix P.Ωminus P.Cminus P.S (Complex.I * (ω : ℂ))))
    (μ_p : κ → WavePacket) : passiveFockScatter P hP hH (multiChannelSinglePhotonProduct μ_p) =
      multiChannelSinglePhotonProduct
        (fun k ↦ (passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp k) := by
  rw [passiveFockScatter_multiChannelSinglePhotonProduct, multiChannelSinglePhotonProduct]
  congr 1; funext k; apply (multiFourierUnitary κ).injective
  rw [multiFourierUnitary_passiveScatterUnitary]; ext j; by_cases hjk : j = k
  · subst hjk
    have h3 : Lp.fourierTransformₗᵢ ℝ ℂ ((passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp j)
        = (passiveFreqScatter P hP hH (multiFourierUnitary κ (WithLp.toLp 2 μ_p))).ofLp j := by
      rw [← multiFourierUnitary_passiveScatterUnitary]; rfl
    rw [show (multiFourierUnitary κ (channelWavePacket j
        ((passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp j))).ofLp j =
        (passiveFreqScatter P hP hH (multiFourierUnitary κ (WithLp.toLp 2 μ_p))).ofLp j by
      simpa [channelWavePacket] using h3]
    filter_upwards [coeFn_passiveFreqScatter P hP hH
        (multiFourierUnitary κ (channelWavePacket j (μ_p j))) j,
      coeFn_passiveFreqScatter P hP hH (multiFourierUnitary κ (WithLp.toLp 2 μ_p)) j] with ν h1 h2
    rw [h1, h2, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_eq_single j,
      Finset.sum_eq_single j]
    · simp [channelWavePacket]
    · intro l _ hlj; rw [hdiag (2 * Real.pi * ν) (Ne.symm hlj), zero_mul]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
    · intro l _ hlj; simp [channelWavePacket, Ne.symm hlj]
    · exact fun hj ↦ False.elim (hj (Finset.mem_univ j))
  · rw [show (multiFourierUnitary κ (channelWavePacket k
        ((passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp k))).ofLp j = 0 by
      simp [channelWavePacket, hjk]]
    filter_upwards [coeFn_passiveFreqScatter P hP hH
        (multiFourierUnitary κ (channelWavePacket k (μ_p k))) j,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ν h1 h0
    rw [h1, h0, Pi.zero_apply, Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hlk : l = k
    · subst hlk; rw [hdiag (2 * Real.pi * ν) hjk, zero_mul]
    · simp [channelWavePacket, hlk]
/-- Single-channel ($m = 1$, `Subsingleton κ`) specialization of passive product scattering. -/
theorem passiveFockScatter_multiChannelProduct_of_subsingleton [Subsingleton κ]
    (P : BosonicSLH ι κ μ) (hP : P.IsPassive) (hH : P.toQuadratureSLH.IsHurwitzStable)
    (μ_p : κ → WavePacket) : passiveFockScatter P hP hH (multiChannelSinglePhotonProduct μ_p) =
      multiChannelSinglePhotonProduct
        (fun k ↦ (passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp k) :=
  passiveFockScatter_multiChannelProduct_of_isDiag P hP hH
    (fun _ i j hij ↦ False.elim (hij (Subsingleton.elim i j))) μ_p
end Theorem71AndHOM

/-- Two-channel 50:50 beamsplitter Hong–Ou–Mandel counterexample on `Fin 2`. -/
theorem exists_passive_hurwitz_multiChannelProduct_ne :
    ∃ (P : BosonicSLH (Fin 2) (Fin 2) (Fin 1)) (hP : P.IsPassive)
      (hH : P.toQuadratureSLH.IsHurwitzStable) (μ_p : Fin 2 → WavePacket),
      (∀ k : Fin 2, ‖μ_p k‖ = 1) ∧ ‖multiChannelSinglePhotonProduct μ_p‖ = 1 ∧
      ‖passiveFockScatter P hP hH (multiChannelSinglePhotonProduct μ_p)‖ = 1 ∧
      multiChannelSinglePhotonProduct
        (fun k ↦ (passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp k) = 0 ∧
      passiveFockScatter P hP hH (multiChannelSinglePhotonProduct μ_p) ≠
        multiChannelSinglePhotonProduct
          (fun k ↦ (passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp k) := by
  let s2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hs2_sq : s2 * s2 = 1 / 2 := by
    dsimp [s2]; rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
  let S_bs : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -s2 else s2
  have hS_mul : S_bs * S_bsᴴ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [S_bs, Matrix.mul_apply, conjTranspose_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte, star_neg,
      show star s2 = s2 by simp [s2], mul_neg, neg_mul, neg_neg, hs2_sq] <;> norm_num
  let P : BosonicSLH (Fin 2) (Fin 2) (Fin 1) :=
    ⟨0, 0, 1, 0, S_bs, 0, isHermitian_zero, transpose_zero, hS_mul, mul_eq_one_comm.mp hS_mul⟩
  have hP : P.IsPassive := ⟨rfl, rfl⟩
  have hA_real : realSysA P.toQuadratureSLH = -(1 / 2 : ℝ) • 1 := by
    apply map_ofReal_eq; rw [map_ofReal_realSysA_toQuadratureSLH, quadA_unfold,
      sysA_eq_doubledUp_passiveA P hP, show doubledUp (passiveA P.Ωminus P.Cminus) 0 =
        -(1 / 2 : ℂ) • 1 by ext (i | i) (j | j) <;> by_cases h : i = j <;>
          simp [passiveA_unfold, P, doubledUp_def, h]]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      quadratureUnitary_mul_conjTranspose]; ext i j; by_cases hij : i = j <;> simp [hij]
  have hH : P.toQuadratureSLH.IsHurwitzStable := (QuadratureSLH.isHurwitzStable_iff _).mpr
    (hA_real ▸ isHurwitzStable_neg_smul_one (by norm_num))
  let μ_p : Fin 2 → WavePacket := fun _ ↦ binIndicator 0 1
  have hμ_norm : ∀ k : Fin 2, ‖μ_p k‖ = 1 := fun _ ↦ norm_binIndicator_zero_one
  have hprod_norm : ‖multiChannelSinglePhotonProduct μ_p‖ = 1 := by simp [hμ_norm]
  have hout_norm : ‖passiveFockScatter P hP hH (multiChannelSinglePhotonProduct μ_p)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map, hprod_norm]
  have hν1_zero : (passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp 1 = 0 := by
    apply (Lp.fourierTransformₗᵢ ℝ ℂ).injective; rw [map_zero, show Lp.fourierTransformₗᵢ ℝ ℂ
      ((passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp 1) = (passiveFreqScatter P hP hH
        (multiFourierUnitary (Fin 2) (WithLp.toLp 2 μ_p))).ofLp 1 by
      rw [← multiFourierUnitary_passiveScatterUnitary]; rfl]
    apply Lp.ext; filter_upwards [coeFn_passiveFreqScatter P hP hH
      (multiFourierUnitary (Fin 2) (WithLp.toLp 2 μ_p)) 1,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with ν h1 h0
    let z : ℂ := Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ) + (1 / 2 : ℂ)
    have hz : z ≠ 0 := fun hz0 ↦ by have hre := congrArg Complex.re hz0; simp [z] at hre
    have hM : (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        Complex.I • P.Ωminus + (1 / 2 : ℂ) • (P.Cminusᴴ * P.Cminus) = z • 1 := by
      ext a b; by_cases hab : a = b <;> simp [P, z, hab]
    have hTF : passiveTransferMatrix P.Ωminus P.Cminus P.S
        (Complex.I * ((2 * Real.pi * ν : ℝ) : ℂ)) = ((1 - z⁻¹) : ℂ) • S_bs := by
      rw [passiveTransferMatrix_unfold, hM, show (z • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = z⁻¹ • 1
        from inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hz, one_smul])]
      ext a b; simp [P, sub_mul]
    rw [h1, h0, Pi.zero_apply, hTF]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, S_bs, μ_p]
  have hfact_zero : multiChannelSinglePhotonProduct
      (fun k ↦ (passiveScatterUnitary P hP hH (WithLp.toLp 2 μ_p)).ofLp k) = 0 := by
    rw [← norm_eq_zero, norm_multiChannelSinglePhotonProduct, Fin.prod_univ_two, hν1_zero,
      norm_zero, mul_zero]
  refine ⟨P, hP, hH, μ_p, hμ_norm, hprod_norm, hout_norm, hfact_zero, fun heq ↦ ?_⟩
  rw [heq, hfact_zero, norm_zero] at hout_norm; norm_num at hout_norm
end Papers.arxiv_2205_04080
