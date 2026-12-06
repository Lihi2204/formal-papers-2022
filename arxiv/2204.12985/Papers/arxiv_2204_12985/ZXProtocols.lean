module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12985.ZXDualRail

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Optical Quantum Computing Protocols in `QPath` (Section 5, Part 2)

This module formalizes the middle part of Section 5 of de Felice–Coecke (*Quantum Linear Optics
via String Diagrams*, `arXiv:2204.12985`, `main.tex`, lines
696–748): single-qubit universality in dual-rail encoding, Example 5.1 (two versions of the
Hong–Ou–Mandel effect), fusion measurements, 4-photon Bell-state circuits, polarizing beam
splitters, and the Zhang (2008) Bell-state generator. The $Z$-copy spider, 5-ancilla GHZ state,
and the complete strong monoidal functor `zxToQPath : ZX ⥤ QPath` live in `ZXTranslation`.

## Main definitions

* `Papers.arxiv_2204_12985.dualRailFusion`, `qPairBranch`, `qBellRoute`, `qBellCircuit`,
  `dualRailBellPlus`, `dualRailBellMinus`, `dualRailBellPlusBS`: fusion measurements and 4-photon
  Bell-state circuits verified via branching and Hong–Ou–Mandel cancellation (`main.tex:706-733`).
* `Papers.arxiv_2204_12985.loSwap`, `loPBS`, `qPBS`, `zhang2008BellProtocol`: polarizing beam
  splitters in $\mathbf{LO}$/$\mathbf{QPath}$ and the Zhang (2008) Bell-state protocol
  (`main.tex:735-748`).

## Main results

* `Papers.arxiv_2204_12985.dualRail_singleQubit_universal_lo`, `loBS_eq_phases_loBSH`:
  single-qubit universality in dual-rail encoding (`main.tex:696-698`).
* `Papers.arxiv_2204_12985.dualRail_hom_bs`, `dualRail_hom_bsH`: Example 5.1, Hong–Ou–Mandel
  cancellation for $\mathsf{BS}$ and $\mathsf{BS}_H$ (`main.tex:700-704`).
* `Papers.arxiv_2204_12985.dualRailFusion_sound`, `qpathBosonicInterp_qBellCircuit`,
  `dualRailBellPlus_eval`, `dualRailBellMinus_eval`, `dualRailBellPlus_bs_eval`.
* `Papers.arxiv_2204_12985.loSwap_matrix`, `qPBS_fusion_sound`, `qPBS_transpose_sound`,
  `zhang2008BellProtocol_eval`.

## References

- Giovanni de Felice, Bob Coecke, *Quantum Linear Optics via String Diagrams*, QPL 2022,
  arXiv:2204.12985, DOI:10.4204/EPTCS.394.6.
- Qiang Zhang et al., *Demonstration of a linear-optical Bell-state generator*, Phys. Rev. A 77,
  062316 (2008).
- Daniel E. Browne, Terry Rudolph, *Resource-efficient linear optical quantum computation*,
  Phys. Rev. Lett. 95, 010501 (2005).
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct Matrix

namespace Papers.arxiv_2204_12985

public section

/-! ### 3b. Single-Qubit Universality and Example 5.1 (HOM) (`main.tex:696-704`) -/

private lemma bosonicFockMap_unit_fin2 (V : Matrix (Fin 2) (Fin 2) ℂ) (a : Fin 2) :
    bosonicFockMap V (Finsupp.single (fun i : Fin 2 ↦ if i = a then 1 else 0) 1) =
      V a 1 • Finsupp.single ![0, 1] 1 + V a 0 • Finsupp.single ![1, 0] 1 := by
  let sa : Fin 2 → ℕ := fun i ↦ if i = a then 1 else 0
  have hsa : ∑ i : Fin 2, sa i = 1 := by fin_cases a <;> simp [sa]
  have hamp : ∀ (n : ℕ) (hn : ∑ i : Fin 2, sa i = n) (b : Fin 2)
      (hcond : ∑ j : Fin 2, (fun i : Fin 2 ↦ if i = b then 1 else 0) j = n),
      n = 1 → bosonicAmplitude V ⟨sa, hn⟩ ⟨fun i ↦ if i = b then 1 else 0, hcond⟩ = V a b := by
    rintro n hn b hcond rfl
    rw [bosonicFock_amplitude_eq_permanent]
    have hXa : occOf (fun _ : Fin 1 ↦ a) = ⟨sa, hn⟩ := by
      apply Subtype.ext; funext i
      fin_cases i <;> fin_cases a <;> simp [occOf_val, sa]
    have hYb : occOf (fun _ : Fin 1 ↦ b) = ⟨fun i ↦ if i = b then 1 else 0, hcond⟩ := by
      apply Subtype.ext; funext i
      fin_cases i <;> fin_cases b <;> simp [occOf_val]
    rw [← permanent_submatrix_eq_submatrixOcc V ⟨sa, hn⟩ ⟨_, hcond⟩
      (fun _ : Fin 1 ↦ a) hXa (fun _ : Fin 1 ↦ b) hYb]
    have hperm : (V.submatrix (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)).permanent = V a b := by
      simp [Matrix.permanent]
    have hfa : occFactorial sa = 1 := by
      fin_cases a <;> simp [occFactorial_eq, Fin.prod_univ_two, sa]
    have hfb : occFactorial (fun i : Fin 2 ↦ if i = b then 1 else 0) = 1 := by
      fin_cases b <;> simp [occFactorial_eq, Fin.prod_univ_two]
    rw [hperm, hfa, hfb]; simp
  ext t
  change bosonicFockMap V (Finsupp.single sa 1) t = _
  rw [bosonicFockMap_single_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
  by_cases ht : ∑ j : Fin 2, t j = 1
  · have hcond : ∑ j : Fin 2, t j = ∑ i : Fin 2, sa i := ht.trans hsa.symm
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have ht_cases : t = ![0, 1] ∨ t = ![1, 0] := by
      rw [Fin.sum_univ_two] at ht
      have h01 : (t 0 = 0 ∧ t 1 = 1) ∨ (t 0 = 1 ∧ t 1 = 0) := by omega
      rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · left; funext i; fin_cases i <;> assumption
      · right; funext i; fin_cases i <;> assumption
    rcases ht_cases with rfl | rfl
    · have hne : (![1, 0] : Fin 2 → ℕ) ≠ ![0, 1] := fun h ↦ by
        have := congrFun h 0; simp at this
      have heq : (![0, 1] : Fin 2 → ℕ) = fun i ↦ if i = 1 then 1 else 0 := by
        funext i; fin_cases i <;> simp
      simp only [↓reduceIte, hne, mul_one, mul_zero, add_zero]
      have h' := hamp (∑ i : Fin 2, sa i) rfl 1 (by rw [← heq]; exact hcond) hsa
      convert h' using 2; exact Subtype.ext heq
    · have hne : (![0, 1] : Fin 2 → ℕ) ≠ ![1, 0] := fun h ↦ by
        have := congrFun h 0; simp at this
      have heq : (![1, 0] : Fin 2 → ℕ) = fun i ↦ if i = 0 then 1 else 0 := by
        funext i; fin_cases i <;> simp
      simp only [↓reduceIte, hne, mul_one, mul_zero, zero_add]
      have h' := hamp (∑ i : Fin 2, sa i) rfl 0 (by rw [← heq]; exact hcond) hsa
      convert h' using 2; exact Subtype.ext heq
  · have hcond : ¬(∑ j : Fin 2, t j = ∑ i : Fin 2, sa i) := by rw [hsa]; exact ht
    have hne1 : (![0, 1] : Fin 2 → ℕ) ≠ t := fun h ↦ ht (by rw [← h]; simp [Fin.sum_univ_two])
    have hne2 : (![1, 0] : Fin 2 → ℕ) ≠ t := fun h ↦ ht (by rw [← h]; simp [Fin.sum_univ_two])
    rw [dite_eq_right_of_eq_false (eq_false hcond)]; simp [hne1, hne2]

/-- **Single-qubit universality in dual-rail encoding (`main.tex:696-698`)**: for every $2 \times 2$
unitary matrix $U \in U(2)$ acting on the polarization basis $(\ket{H}, \ket{V})$, there exists a
linear-optical circuit $c : 2 \to 2$ in $\mathbf{LO}$ (generated by $\mathsf{BS}$ and phase
shifters) whose bosonic Fock action restricts on the dual-rail subspace to $U$. -/
theorem dualRail_singleQubit_universal_lo (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ c : loModes 2 ⟶ loModes 2,
      bosonicFockMap (loMatrix c) (dualRailEmbedFock ketH) =
        U 0 0 • dualRailEmbedFock ketH + U 0 1 • dualRailEmbedFock ketV ∧
      bosonicFockMap (loMatrix c) (dualRailEmbedFock ketV) =
        U 1 0 • dualRailEmbedFock ketH + U 1 1 • dualRailEmbedFock ketV := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  have hS_unitary : S ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two]
  have hV_unitary : S * U * S ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hS_unitary hU) hS_unitary
  obtain ⟨c, hc⟩ := lo_universal 2 ⟨S * U * S, hV_unitary⟩
  have h01 : (![0, 1] : Fin 2 → ℕ) = fun i : Fin 2 ↦ if i = 1 then 1 else 0 := by
    funext i; fin_cases i <;> simp
  have h10 : (![1, 0] : Fin 2 → ℕ) = fun i : Fin 2 ↦ if i = 0 then 1 else 0 := by
    funext i; fin_cases i <;> simp
  have hS11 : (S * U * S) 1 1 = U 0 0 := by
    simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hS10 : (S * U * S) 1 0 = U 0 1 := by
    simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hS01 : (S * U * S) 0 1 = U 1 0 := by
    simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hS00 : (S * U * S) 0 0 = U 1 1 := by
    simp only [S, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  refine ⟨c, ?_, ?_⟩
  · rw [hc, dualRailEmbedFock_ketH, dualRailEmbedFock_ketV, h01]
    rw [bosonicFockMap_unit_fin2 (S * U * S) 1, ← h01, hS11, hS10]
  · rw [hc, dualRailEmbedFock_ketH, dualRailEmbedFock_ketV, h10]
    rw [bosonicFockMap_unit_fin2 (S * U * S) 0, ← h10, hS01, hS00]

/-- Single-qubit $\mathsf{BS}$ expressed in terms of $\mathsf{BS}_H$ and phase shifters
(`main.tex:696-698`), demonstrating equivalence of the generating sets $\{\text{phases},
\mathsf{BS}\}$ and $\{\text{phases}, \mathsf{BS}_H\}$. -/
theorem loBS_eq_phases_loBSH :
    (classicalInterp.map ((𝟙 loMode ⊗ₘ phaseGateMod (Real.pi / 2)) ≫ loBSH ≫
        (phaseGateMod (-(Real.pi / 2)) ⊗ₘ 𝟙 loMode))).toMatrix = bsMatrix := by
  have hm1 : ((classicalInterp.map (𝟙 loMode ⊗ₘ phaseGateMod (Real.pi / 2))).toMatrix :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![1, 0], ![0, Complex.I]] := by
    rw [classicalInterp_tensorHom, CategoryTheory.Functor.map_id, matPlus_tensorHom_toMatrix,
      matPlus_id_toMatrix, classicalInterp_map_phaseGateMod]
    change (blockDiag (1 : Matrix (Fin 1) (Fin 1) ℂ) (phaseMatrix (Real.pi / 2)) :
      Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [blockDiag_diag2, phaseMatrix_apply, exp_I_pi_div_two]
    simp only [Matrix.one_apply_eq]
  have hm3 : ((classicalInterp.map (phaseGateMod (-(Real.pi / 2)) ⊗ₘ 𝟙 loMode)).toMatrix :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.of ![![-Complex.I, 0], ![0, 1]] := by
    rw [classicalInterp_tensorHom, CategoryTheory.Functor.map_id, matPlus_tensorHom_toMatrix,
      matPlus_id_toMatrix, classicalInterp_map_phaseGateMod]
    change (blockDiag (phaseMatrix (-(Real.pi / 2))) (1 : Matrix (Fin 1) (Fin 1) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [blockDiag_diag2, phaseMatrix_apply, exp_I_neg_pi_div_two]
    simp only [Matrix.one_apply_eq]
  rw [classicalInterp_lo_prod2, hm1, hm3, loBSH_matrix]
  change (Matrix.of ![![1, 0], ![0, Complex.I]] *
      (Matrix.of ![![-(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹],
                   ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]] *
        Matrix.of ![![-Complex.I, 0], ![0, 1]]) : Matrix (Fin 2) (Fin 2) ℂ) = bsMatrix
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, bsMatrix_apply,
      Fin.reduceEq, ↓reduceIte] <;>
    ring_nf
  simp [Complex.I_sq]

/-- **Example 5.1 (HOM, version 1, `main.tex:700-704`)**: Hong–Ou–Mandel cancellation for the
50:50 beam splitter `pathBS` inside `QPath`. -/
theorem dualRail_hom_bs :
    (λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qKet 1) ≫ pathToQPath.map pathBS ≫
        (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom = 0 :=
  qpath_hom_zero

/-- **Example 5.1 (HOM, version 2, `main.tex:700-704`)**: Hong–Ou–Mandel cancellation for the
Hadamard beam splitter `dualRailBSH` inside `QPath`. -/
theorem dualRail_hom_bsH :
    (λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qKet 1) ≫ dualRailBSH ≫
        (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom = 0 := by
  change (λ_ (𝟙_ QPath)).inv ≫ (qKet 1 ⊗ₘ qKet 1) ≫
      twoModeBipartite (-(Real.sqrt 2 : ℂ)⁻¹) (Real.sqrt 2 : ℂ)⁻¹
        (Real.sqrt 2 : ℂ)⁻¹ (Real.sqrt 2 : ℂ)⁻¹ ≫
      (qBra 1 ⊗ₘ qBra 1) ≫ (λ_ (𝟙_ QPath)).hom = 0
  rw [qpath_two_mode_matrix_eval]
  have hzero : (-(Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ +
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by ring
  rw [hzero, zero_smul]

/-! ### 4. Fusion Measurements and Bell States (`main.tex:706-733`) -/

/-- **Fusion measurement in `QPath` (`main.tex:708-719`)**: keeps the outer modes and post-selects
exactly one photon in the two middle modes via `qMu ≫ qBra 1`. -/
noncomputable def dualRailFusion : dualRailQubit ⊗ dualRailQubit ⟶ dualRailQubit :=
  (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).hom ≫
    (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).inv) ≫
    (qpathMode ◁ (dualRailBraPlus ▷ qpathMode)) ≫
    (qpathMode ◁ (λ_ qpathMode).hom)

/-- Explicit generator factorization of `dualRailFusion`. -/
theorem dualRailFusion_eq :
    dualRailFusion =
      (α_ qpathMode qpathMode (qpathMode ⊗ qpathMode)).hom ≫
        (qpathMode ◁ (α_ qpathMode qpathMode qpathMode).inv) ≫
        (qpathMode ◁ (dualRailBraPlus ▷ qpathMode)) ≫
        (qpathMode ◁ (λ_ qpathMode).hom) := by
  unfold dualRailFusion; rfl

/-- Typed `ModuleCat` image of `dualRailFusion`. -/
@[expose] noncomputable def bFusionHom : BQubit ⊗ BQubit ⟶ BQubit :=
  qpathBosonicInterp.map dualRailFusion

/-- Action of `bFusionHom` on four-mode Fock basis tensors. -/
theorem bFusionHom_apply (a b c d : ℕ) :
    bFusionHom ((bKet a ⊗ₜ[ℂ] bKet b) ⊗ₜ[ℂ] (bKet c ⊗ₜ[ℂ] bKet d)) =
      (if b + c = 1 then (1 : ℂ) else 0) • (bKet a ⊗ₜ[ℂ] bKet d) := by
  have hm : bFusionHom =
      (α_ BMode BMode (BMode ⊗ BMode)).hom ≫
        (𝟙 BMode ⊗ₘ (α_ BMode BMode BMode).inv) ≫
        (𝟙 BMode ⊗ₘ (bBraPlusHom ⊗ₘ 𝟙 BMode)) ≫
        (𝟙 BMode ⊗ₘ (λ_ BMode).hom) := by
    unfold bFusionHom dualRailFusion
    simp only [← id_tensorHom, ← tensorHom_id, Functor.map_comp,
      qpathBosonicInterp_map_associator_hom, qpathBosonicInterp_map_associator_inv,
      qpathBosonicInterp_map_tensorHom, qpathBosonicInterp_map_leftUnitor_hom,
      CategoryTheory.Functor.map_id]; rfl
  rw [hm, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply]
  have h1 : (α_ BMode BMode (BMode ⊗ BMode)).hom
      ((bKet a ⊗ₜ[ℂ] bKet b) ⊗ₜ[ℂ] (bKet c ⊗ₜ[ℂ] bKet d)) =
      bKet a ⊗ₜ[ℂ] (bKet b ⊗ₜ[ℂ] (bKet c ⊗ₜ[ℂ] bKet d)) :=
    ModuleCat.MonoidalCategory.associator_hom_apply _ _ _
  have h2 : (𝟙 BMode ⊗ₘ (α_ BMode BMode BMode).inv)
      (bKet a ⊗ₜ[ℂ] (bKet b ⊗ₜ[ℂ] (bKet c ⊗ₜ[ℂ] bKet d))) =
      bKet a ⊗ₜ[ℂ] ((bKet b ⊗ₜ[ℂ] bKet c) ⊗ₜ[ℂ] bKet d) := by
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      ModuleCat.MonoidalCategory.associator_inv_apply]
  have h3 : (𝟙 BMode ⊗ₘ (bBraPlusHom ⊗ₘ 𝟙 BMode))
      (bKet a ⊗ₜ[ℂ] ((bKet b ⊗ₜ[ℂ] bKet c) ⊗ₜ[ℂ] bKet d)) =
      bKet a ⊗ₜ[ℂ] ((if b + c = 1 then (1 : ℂ) else 0) ⊗ₜ[ℂ] bKet d) := by
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailBraPlus_eval, ConcreteCategory.id_apply]
  have h4 : (𝟙 BMode ⊗ₘ (λ_ BMode).hom)
      (bKet a ⊗ₜ[ℂ] ((if b + c = 1 then (1 : ℂ) else 0) ⊗ₜ[ℂ] bKet d)) =
      (if b + c = 1 then (1 : ℂ) else 0) • (bKet a ⊗ₜ[ℂ] bKet d) := by
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, TensorProduct.tmul_smul]
  rw [h1, h2, h3, h4]

/-- **Soundness of `dualRailFusion` (`main.tex:709-719`)**: sends $\ket{H,H} \mapsto \ket{H}$,
$\ket{V,V} \mapsto \ket{V}$, and $\ket{H,V}, \ket{V,H} \mapsto 0$. -/
theorem dualRailFusion_sound :
    (dualRailEmbed ⊗ₘ dualRailEmbed) ≫ qpathBosonicInterp.map dualRailFusion =
      qubitFusion ≫ dualRailEmbed := by
  change (dualRailEmbed ⊗ₘ dualRailEmbed) ≫ bFusionHom = qubitFusion ≫ dualRailEmbed
  refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketH, dualRailKetHVec_eq, bFusionHom_apply, qubitFusion_ketH_ketH,
      dualRailEmbed_ketH, dualRailKetHVec_eq]; simp
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketH, dualRailEmbed_ketV, dualRailKetHVec_eq, dualRailKetVVec_eq,
      bFusionHom_apply, qubitFusion_ketH_ketV, map_zero]; simp
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketH, dualRailEmbed_ketV, dualRailKetHVec_eq, dualRailKetVVec_eq,
      bFusionHom_apply, qubitFusion_ketV_ketH, map_zero]; simp
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      dualRailEmbed_ketV, dualRailKetVVec_eq, bFusionHom_apply, qubitFusion_ketV_ketV,
      dualRailEmbed_ketV, dualRailKetVVec_eq]; simp

/-- Typed `ModuleCat` image of `dualRailKetPlus`. -/
noncomputable def bKetPlusHom : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit :=
  qpathBosonicInterp.map dualRailKetPlus

private lemma bKetPlusHom_one :
    bKetPlusHom (1 : ℂ) = dualRailKetHVec + dualRailKetVVec := by
  have h : bKetPlusHom = bKet1Hom ≫ bDeltaHom := by
    change qpathBosonicInterp.map (qKet 1 ≫ qDelta) = bKet1Hom ≫ bDeltaHom
    rw [Functor.map_comp]; rfl
  rw [h, ModuleCat.comp_apply, bKet1Hom_apply, bDeltaHom_one, dualRailKetHVec_eq,
    dualRailKetVVec_eq]

/-- Two-photon branching gadget `(V₁ ⊗ V₂) ⊗ D`: two single photons each branch via `qDelta`
into one output wire and one ancilla wire, and the two ancilla wires merge via `qMu`. -/
noncomputable def qPairBranch : 𝟙_ QPath ⟶ (qpathMode ⊗ qpathMode) ⊗ qpathMode :=
  (λ_ (𝟙_ QPath)).inv ≫ (dualRailKetPlus ⊗ₘ dualRailKetPlus) ≫ qMiddleSwap ≫
    (𝟙 (qpathMode ⊗ qpathMode) ⊗ₘ qMu)

/-- Explicit generator factorization of `qPairBranch`. -/
theorem qPairBranch_eq :
    qPairBranch =
      (λ_ (𝟙_ QPath)).inv ≫ (dualRailKetPlus ⊗ₘ dualRailKetPlus) ≫ qMiddleSwap ≫
        (𝟙 (qpathMode ⊗ qpathMode) ⊗ₘ qMu) := by
  unfold qPairBranch; rfl

/-- Typed `ModuleCat` image of `qPairBranch`. -/
noncomputable def bPairBranchHom : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BMode :=
  qpathBosonicInterp.map qPairBranch

private lemma bPairBranchHom_one :
    bPairBranchHom (1 : ℂ) =
      (Real.sqrt 2 : ℂ) • ((bKet 0 ⊗ₜ[ℂ] bKet 0) ⊗ₜ[ℂ] bKet 2) +
      (bKet 0 ⊗ₜ[ℂ] bKet 1) ⊗ₜ[ℂ] bKet 1 +
      (bKet 1 ⊗ₜ[ℂ] bKet 0) ⊗ₜ[ℂ] bKet 1 +
      (bKet 1 ⊗ₜ[ℂ] bKet 1) ⊗ₜ[ℂ] bKet 0 := by
  have hm : bPairBranchHom =
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv ≫ (bKetPlusHom ⊗ₘ bKetPlusHom) ≫ bMiddleSwapHom ≫
        (𝟙 BQubit ⊗ₘ bMuHom) := by
    unfold bPairBranchHom qPairBranch bKetPlusHom
    simp only [Functor.map_comp, qpathBosonicInterp_map_leftUnitor_inv,
      qpathBosonicInterp_map_tensorHom, CategoryTheory.Functor.map_id]; rfl
  have hmu : ∀ a b c d : ℕ,
      (𝟙 BQubit ⊗ₘ bMuHom) ((bKet a ⊗ₜ[ℂ] bKet b) ⊗ₜ[ℂ] (bKet c ⊗ₜ[ℂ] bKet d)) =
        (Real.sqrt ((c + d).choose c : ℝ) : ℂ) •
          ((bKet a ⊗ₜ[ℂ] bKet b) ⊗ₜ[ℂ] bKet (c + d)) := by
    intro a b c d
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply, bMuHom_apply,
      TensorProduct.tmul_smul]
  rw [hm, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, bKetPlusHom_one]
  rw [dualRailKetHVec_eq, dualRailKetVVec_eq]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, bMiddleSwapHom_apply, hmu]
  simp only [add_zero, zero_add, Nat.choose_self, Nat.choose_zero_right, Nat.choose_one_right,
    show (1 : ℕ) + 1 = 2 from rfl, Nat.cast_ofNat, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, one_smul]
  abel

/-- Wire permutation `((V₁ ⊗ V₂) ⊗ D₁) ⊗ ((H₁ ⊗ H₂) ⊗ D₂) ⟶ ((V₁ ⊗ H₁) ⊗ (V₂ ⊗ H₂)) ⊗
(D₁ ⊗ D₂)` routing the four output rails into two dual-rail qubits and the two ancilla rails into
the HOM interferometer. -/
noncomputable def qBellRoute :
    ((qpathMode ⊗ qpathMode) ⊗ qpathMode) ⊗ ((qpathMode ⊗ qpathMode) ⊗ qpathMode) ⟶
      (dualRailQubit ⊗ dualRailQubit) ⊗ (qpathMode ⊗ qpathMode) :=
  let P := qpathMode ⊗ qpathMode
  (α_ P qpathMode (P ⊗ qpathMode)).hom ≫
    (P ◁ (α_ qpathMode P qpathMode).inv) ≫
    (P ◁ (((α_ qpathMode qpathMode qpathMode).inv ≫ (qSigma ▷ qpathMode) ≫
      (α_ qpathMode qpathMode qpathMode).hom ≫ (qpathMode ◁ qSigma) ≫
      (α_ qpathMode qpathMode qpathMode).inv) ▷ qpathMode)) ≫
    (P ◁ (α_ P qpathMode qpathMode).hom) ≫
    (α_ P P (qpathMode ⊗ qpathMode)).inv ≫
    (qMiddleSwap ▷ (qpathMode ⊗ qpathMode))

/-- Explicit factorization of `qBellRoute`. -/
theorem qBellRoute_eq :
    let P := qpathMode ⊗ qpathMode
    qBellRoute =
      (α_ P qpathMode (P ⊗ qpathMode)).hom ≫
        (P ◁ (α_ qpathMode P qpathMode).inv) ≫
        (P ◁ (((α_ qpathMode qpathMode qpathMode).inv ≫ (qSigma ▷ qpathMode) ≫
          (α_ qpathMode qpathMode qpathMode).hom ≫ (qpathMode ◁ qSigma) ≫
          (α_ qpathMode qpathMode qpathMode).inv) ▷ qpathMode)) ≫
        (P ◁ (α_ P qpathMode qpathMode).hom) ≫
        (α_ P P (qpathMode ⊗ qpathMode)).inv ≫
        (qMiddleSwap ▷ (qpathMode ⊗ qpathMode)) := by
  unfold qBellRoute; rfl

/-- Typed `ModuleCat` image of `qBellRoute`. -/
noncomputable def bBellRouteHom :
    (BQubit ⊗ BMode) ⊗ (BQubit ⊗ BMode) ⟶ (BQubit ⊗ BQubit) ⊗ BQubit :=
  qpathBosonicInterp.map qBellRoute

private lemma bBellRouteHom_apply (v₁ v₂ d₁ h₁ h₂ d₂ : ℕ) :
    bBellRouteHom
        (((bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] bKet d₁) ⊗ₜ[ℂ]
         ((bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] bKet d₂)) =
      ((bKet v₁ ⊗ₜ[ℂ] bKet h₁) ⊗ₜ[ℂ] (bKet v₂ ⊗ₜ[ℂ] bKet h₂)) ⊗ₜ[ℂ]
        (bKet d₁ ⊗ₜ[ℂ] bKet d₂) := by
  let swap12 : BMode ⊗ BQubit ⟶ BQubit ⊗ BMode :=
    (α_ BMode BMode BMode).inv ≫ (bSigmaHom ⊗ₘ 𝟙 BMode) ≫
      (α_ BMode BMode BMode).hom ≫ (𝟙 BMode ⊗ₘ bSigmaHom) ≫
      (α_ BMode BMode BMode).inv
  have hsw : swap12 (bKet d₁ ⊗ₜ[ℂ] (bKet h₁ ⊗ₜ[ℂ] bKet h₂)) =
      (bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] bKet d₁ := by
    dsimp only [swap12]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply]
    have s1 : (α_ BMode BMode BMode).inv (bKet d₁ ⊗ₜ[ℂ] (bKet h₁ ⊗ₜ[ℂ] bKet h₂)) =
        (bKet d₁ ⊗ₜ[ℂ] bKet h₁) ⊗ₜ[ℂ] bKet h₂ :=
      ModuleCat.MonoidalCategory.associator_inv_apply _ _ _
    have s2 : (bSigmaHom ⊗ₘ 𝟙 BMode) ((bKet d₁ ⊗ₜ[ℂ] bKet h₁) ⊗ₜ[ℂ] bKet h₂) =
        (bKet h₁ ⊗ₜ[ℂ] bKet d₁) ⊗ₜ[ℂ] bKet h₂ := by
      rw [ModuleCat.MonoidalCategory.tensorHom_tmul, bSigmaHom_apply, ConcreteCategory.id_apply]
    have s3 : (α_ BMode BMode BMode).hom ((bKet h₁ ⊗ₜ[ℂ] bKet d₁) ⊗ₜ[ℂ] bKet h₂) =
        bKet h₁ ⊗ₜ[ℂ] (bKet d₁ ⊗ₜ[ℂ] bKet h₂) :=
      ModuleCat.MonoidalCategory.associator_hom_apply _ _ _
    have s4 : (𝟙 BMode ⊗ₘ bSigmaHom) (bKet h₁ ⊗ₜ[ℂ] (bKet d₁ ⊗ₜ[ℂ] bKet h₂)) =
        bKet h₁ ⊗ₜ[ℂ] (bKet h₂ ⊗ₜ[ℂ] bKet d₁) := by
      rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply, bSigmaHom_apply]
    have s5 : (α_ BMode BMode BMode).inv (bKet h₁ ⊗ₜ[ℂ] (bKet h₂ ⊗ₜ[ℂ] bKet d₁)) =
        (bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] bKet d₁ :=
      ModuleCat.MonoidalCategory.associator_inv_apply _ _ _
    rw [s1, s2, s3, s4, s5]
  have hm : bBellRouteHom =
      (α_ BQubit BMode (BQubit ⊗ BMode)).hom ≫
        (𝟙 BQubit ⊗ₘ (α_ BMode BQubit BMode).inv) ≫
        (𝟙 BQubit ⊗ₘ (swap12 ⊗ₘ 𝟙 BMode)) ≫
        (𝟙 BQubit ⊗ₘ (α_ BQubit BMode BMode).hom) ≫
        (α_ BQubit BQubit BQubit).inv ≫
        (bMiddleSwapHom ⊗ₘ 𝟙 BQubit) := by
    dsimp only [swap12]
    unfold bBellRouteHom qBellRoute
    simp only [← id_tensorHom, ← tensorHom_id, Functor.map_comp,
      qpathBosonicInterp_map_associator_hom, qpathBosonicInterp_map_associator_inv,
      qpathBosonicInterp_map_tensorHom, CategoryTheory.Functor.map_id]; rfl
  rw [hm, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply]
  have r1 : (α_ BQubit BMode (BQubit ⊗ BMode)).hom
      (((bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] bKet d₁) ⊗ₜ[ℂ] ((bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] bKet d₂)) =
      (bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] (bKet d₁ ⊗ₜ[ℂ] ((bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] bKet d₂)) :=
    ModuleCat.MonoidalCategory.associator_hom_apply _ _ _
  have r2 : (𝟙 BQubit ⊗ₘ (α_ BMode BQubit BMode).inv)
      ((bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] (bKet d₁ ⊗ₜ[ℂ] ((bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] bKet d₂))) =
      (bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] ((bKet d₁ ⊗ₜ[ℂ] (bKet h₁ ⊗ₜ[ℂ] bKet h₂)) ⊗ₜ[ℂ] bKet d₂) := by
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      ModuleCat.MonoidalCategory.associator_inv_apply]
  have r3 : (𝟙 BQubit ⊗ₘ (swap12 ⊗ₘ 𝟙 BMode))
      ((bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] ((bKet d₁ ⊗ₜ[ℂ] (bKet h₁ ⊗ₜ[ℂ] bKet h₂)) ⊗ₜ[ℂ] bKet d₂)) =
      (bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] (((bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] bKet d₁) ⊗ₜ[ℂ] bKet d₂) := by
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, hsw, ConcreteCategory.id_apply]
  have r4 : (𝟙 BQubit ⊗ₘ (α_ BQubit BMode BMode).hom)
      ((bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] (((bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] bKet d₁) ⊗ₜ[ℂ] bKet d₂)) =
      (bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] ((bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] (bKet d₁ ⊗ₜ[ℂ] bKet d₂)) := by
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply]
  have r5 : (α_ BQubit BQubit BQubit).inv
      ((bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] ((bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] (bKet d₁ ⊗ₜ[ℂ] bKet d₂))) =
      ((bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] (bKet h₁ ⊗ₜ[ℂ] bKet h₂)) ⊗ₜ[ℂ] (bKet d₁ ⊗ₜ[ℂ] bKet d₂) :=
    ModuleCat.MonoidalCategory.associator_inv_apply _ _ _
  have r6 : (bMiddleSwapHom ⊗ₘ 𝟙 BQubit)
      (((bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] (bKet h₁ ⊗ₜ[ℂ] bKet h₂)) ⊗ₜ[ℂ] (bKet d₁ ⊗ₜ[ℂ] bKet d₂)) =
      ((bKet v₁ ⊗ₜ[ℂ] bKet h₁) ⊗ₜ[ℂ] (bKet v₂ ⊗ₜ[ℂ] bKet h₂)) ⊗ₜ[ℂ] (bKet d₁ ⊗ₜ[ℂ] bKet d₂) := by
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, bMiddleSwapHom_apply, ConcreteCategory.id_apply]
  rw [r1, r2, r3, r4, r5, r6]

/-- **Parametric 4-photon Bell-state circuit in `QPath` (`main.tex:721-733`)**: two `qPairBranch`
pairs (4 input single photons) routed into two output dual-rail qubits and a 2-mode HOM
interferometer `qTwoModeHOM a b c d` (2 post-selected detectors $\bra{1,1}$). -/
noncomputable def qBellCircuit (a b c d : ℂ) : 𝟙_ QPath ⟶ dualRailQubit ⊗ dualRailQubit :=
  (λ_ (𝟙_ QPath)).inv ≫ (qPairBranch ⊗ₘ qPairBranch) ≫ qBellRoute ≫
    (𝟙 (dualRailQubit ⊗ dualRailQubit) ⊗ₘ qTwoModeHOM a b c d) ≫
    (ρ_ (dualRailQubit ⊗ dualRailQubit)).hom

/-- Explicit generator factorization of `qBellCircuit`. -/
theorem qBellCircuit_eq (a b c d : ℂ) :
    qBellCircuit a b c d =
      (λ_ (𝟙_ QPath)).inv ≫ (qPairBranch ⊗ₘ qPairBranch) ≫ qBellRoute ≫
        (𝟙 (dualRailQubit ⊗ dualRailQubit) ⊗ₘ qTwoModeHOM a b c d) ≫
        (ρ_ (dualRailQubit ⊗ dualRailQubit)).hom := by
  unfold qBellCircuit; rfl

/-- Typed `ModuleCat` image of `qBellCircuit a b c d`. -/
noncomputable def bBellCircuitHom (a b c d : ℂ) : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit :=
  qpathBosonicInterp.map (qBellCircuit a b c d)

/-- **Branching + HOM evaluation of `qBellCircuit` (`main.tex:725-732`)**: whenever the
interferometer satisfies the Hong–Ou–Mandel condition $ad + bc = 0$, all four $\ket{1,1}$ ancilla
branches cancel identically and `qBellCircuit a b c d` evaluates to
$(2ac)\ket{H,H} + (2bd)\ket{V,V}$. -/
theorem qpathBosonicInterp_qBellCircuit (a b c d : ℂ) (hHOM : a * d + b * c = 0) :
    (qpathBosonicInterp.map (qBellCircuit a b c d) : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit)
        (1 : ℂ) =
      (2 * a * c) • (dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec) +
      (2 * b * d) • (dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec) := by
  change bBellCircuitHom a b c d (1 : ℂ) = _
  let T : ModuleCat.{0} ℂ := BQubit ⊗ BQubit
  have hm : bBellCircuitHom a b c d =
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv ≫ (bPairBranchHom ⊗ₘ bPairBranchHom) ≫ bBellRouteHom ≫
        (𝟙 T ⊗ₘ bTwoModeHOM a b c d) ≫ (ρ_ T).hom := by
    dsimp only [T]
    unfold bBellCircuitHom qBellCircuit bPairBranchHom bBellRouteHom
    simp only [Functor.map_comp, qpathBosonicInterp_map_leftUnitor_inv,
      qpathBosonicInterp_map_tensorHom, CategoryTheory.Functor.map_id,
      qpathBosonicInterp_map_rightUnitor_hom]; rfl
  rw [hm, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, bPairBranchHom_one]
  have hstep : ∀ v₁ v₂ d₁ h₁ h₂ d₂ : ℕ,
      (ρ_ T).hom
        ((𝟙 T ⊗ₘ bTwoModeHOM a b c d)
          (bBellRouteHom
            (((bKet v₁ ⊗ₜ[ℂ] bKet v₂) ⊗ₜ[ℂ] bKet d₁) ⊗ₜ[ℂ]
             ((bKet h₁ ⊗ₜ[ℂ] bKet h₂) ⊗ₜ[ℂ] bKet d₂)))) =
        (if d₁ = 2 ∧ d₂ = 0 then (Real.sqrt 2 : ℂ) * a * c
         else if d₁ = 0 ∧ d₂ = 2 then (Real.sqrt 2 : ℂ) * b * d
         else if d₁ = 1 ∧ d₂ = 1 then a * d + b * c
         else 0) •
          ((bKet v₁ ⊗ₜ[ℂ] bKet h₁) ⊗ₜ[ℂ] (bKet v₂ ⊗ₜ[ℂ] bKet h₂)) := by
    intro v₁ v₂ d₁ h₁ h₂ d₂
    rw [bBellRouteHom_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      bTwoModeHOM_apply, ModuleCat.MonoidalCategory.rightUnitor_hom_apply]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, map_add, map_smul, hstep, hHOM]
  have hsq : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * a * c) = 2 * a * c := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * a * c)
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * a * c := by ring
      _ = 2 * a * c := by rw [h2]
  have hsq2 : (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * b * d) = 2 * b * d := by
    have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    calc (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * b * d)
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) * b * d := by ring
      _ = 2 * b * d := by rw [h2]
  simp [smul_smul, hsq, hsq2, dualRailKetHVec_eq, dualRailKetVVec_eq]
  abel

/-- **Dual-rail Bell state $\ket{\Phi^+} = \ket{H,H} + \ket{V,V}$ in `QPath` (`main.tex:723-728`)**:
4-photon circuit using the unitary $Y$-basis beam splitter weights
$\frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ i & -i \end{pmatrix}$. -/
noncomputable def dualRailBellPlus : 𝟙_ QPath ⟶ dualRailQubit ⊗ dualRailQubit :=
  qBellCircuit (Real.sqrt 2 : ℂ)⁻¹ ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)
    (Real.sqrt 2 : ℂ)⁻¹ (-(Real.sqrt 2 : ℂ)⁻¹ * Complex.I)

/-- Explicit generator factorization of `dualRailBellPlus`. -/
theorem dualRailBellPlus_eq :
    dualRailBellPlus =
      qBellCircuit (Real.sqrt 2 : ℂ)⁻¹ ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)
        (Real.sqrt 2 : ℂ)⁻¹ (-(Real.sqrt 2 : ℂ)⁻¹ * Complex.I) := by
  unfold dualRailBellPlus; rfl

/-- **Dual-rail Bell state $\ket{\Phi^-} = \ket{H,H} - \ket{V,V}$ in `QPath` (`main.tex:729-732`)**:
4-photon circuit using the blue-edge ($-1$) Hadamard beam splitter weights
$\frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. -/
noncomputable def dualRailBellMinus : 𝟙_ QPath ⟶ dualRailQubit ⊗ dualRailQubit :=
  qBellCircuit (Real.sqrt 2 : ℂ)⁻¹ (Real.sqrt 2 : ℂ)⁻¹
    (Real.sqrt 2 : ℂ)⁻¹ (-(Real.sqrt 2 : ℂ)⁻¹)

/-- Alternative 4-photon Bell state representation using the symmetric 50:50 beam splitter `pathBS`,
illustrating `main.tex:733` (producing $i(\ket{H,H} + \ket{V,V})$). -/
noncomputable def dualRailBellPlusBS : 𝟙_ QPath ⟶ dualRailQubit ⊗ dualRailQubit :=
  qBellCircuit ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) (Real.sqrt 2 : ℂ)⁻¹
    (Real.sqrt 2 : ℂ)⁻¹ ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I)

private lemma two_mul_inv_sqrt_two_sq :
    (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  field_simp [hne]; rw [sq]; exact h2.symm

/-- Exact evaluation of `dualRailBellPlus`: $\ket{H,H} + \ket{V,V}$. -/
theorem dualRailBellPlus_eval :
    (qpathBosonicInterp.map dualRailBellPlus : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit) (1 : ℂ) =
      dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec + dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec := by
  unfold dualRailBellPlus
  rw [qpathBosonicInterp_qBellCircuit]
  · have h1 : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := two_mul_inv_sqrt_two_sq
    have h2 : (2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) *
        (-(Real.sqrt 2 : ℂ)⁻¹ * Complex.I) = 1 := by
      calc _ = -((2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * Complex.I ^ 2 := by ring
        _ = 1 := by rw [h1, Complex.I_sq]; ring
    rw [h1, h2, one_smul, one_smul]
  · ring

/-- Exact evaluation of `dualRailBellMinus`: $\ket{H,H} - \ket{V,V}$. -/
theorem dualRailBellMinus_eval :
    (qpathBosonicInterp.map dualRailBellMinus : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit) (1 : ℂ) =
      dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec - dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec := by
  unfold dualRailBellMinus
  rw [qpathBosonicInterp_qBellCircuit]
  · have h1 : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := two_mul_inv_sqrt_two_sq
    have h2 : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * -(Real.sqrt 2 : ℂ)⁻¹ = -1 := by
      calc _ = -((2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) := by ring
        _ = -1 := by rw [h1]
    rw [h1, h2, one_smul, neg_one_smul, sub_eq_add_neg]
  · ring

/-- Exact evaluation of `dualRailBellPlusBS`: $i(\ket{H,H} + \ket{V,V})$. -/
theorem dualRailBellPlus_bs_eval :
    (qpathBosonicInterp.map dualRailBellPlusBS : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit)
        (1 : ℂ) =
      Complex.I • (dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec +
        dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec) := by
  unfold dualRailBellPlusBS
  rw [qpathBosonicInterp_qBellCircuit]
  · have h1 : (2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) * (Real.sqrt 2 : ℂ)⁻¹ = Complex.I := by
      calc _ = ((2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * Complex.I := by ring
        _ = Complex.I := by rw [two_mul_inv_sqrt_two_sq, one_mul]
    have h2 : (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) = Complex.I := by
      calc _ = ((2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * Complex.I := by ring
        _ = Complex.I := by rw [two_mul_inv_sqrt_two_sq, one_mul]
    rw [h1, h2, smul_add]
  · ring_nf; rw [Complex.I_sq]; ring

/-! ### 5. Polarising Beam Splitters & Zhang (2008) Bell-State Protocol (`main.tex:735-748`) -/

/-- Exact 2-mode swap circuit in $\mathbf{LO}$:
$(R_{-\pi/2} \otimes R_{-\pi/2}) \mathbin{;} \mathsf{BS} \mathbin{;} \mathsf{BS}$. -/
noncomputable def loSwap : loMode ⊗ loMode ⟶ loMode ⊗ loMode :=
  (phaseGateMod (-(Real.pi / 2)) ⊗ₘ phaseGateMod (-(Real.pi / 2))) ≫ bsGate ≫ bsGate

/-- Classical matrix of `loSwap` in `MatPlus` is the exact $2 \times 2$ swap matrix. -/
theorem loSwap_matrix : (classicalInterp.map loSwap).toMatrix = swapMatrix := by
  have hm1 : ((classicalInterp.map
      (phaseGateMod (-(Real.pi / 2)) ⊗ₘ phaseGateMod (-(Real.pi / 2)))).toMatrix :
      Matrix (Fin 2) (Fin 2) ℂ) = (-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [classicalInterp_tensorHom, matPlus_tensorHom_toMatrix, classicalInterp_map_phaseGateMod]
    change (blockDiag (phaseMatrix (-(Real.pi / 2))) (phaseMatrix (-(Real.pi / 2))) :
      Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [blockDiag_diag2, phaseMatrix_apply, exp_I_neg_pi_div_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  unfold loSwap
  rw [classicalInterp_lo_prod2, hm1, classicalInterp_map_bsGate]
  change ((-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (bsMatrix * bsMatrix) = swapMatrix
  rw [bsMatrix_sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
  have hI : (-Complex.I) * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [hI, one_smul]

/-- **Polarising beam splitter (PBS) in $\mathbf{LO}$ (`main.tex:739-741`)**: transmits horizontal
polarization ($H$, modes 1 and 3) and reflects/swaps vertical polarization ($V$, modes 0 and 2). -/
noncomputable def loPBS :
    (loMode ⊗ loMode) ⊗ (loMode ⊗ loMode) ⟶ (loMode ⊗ loMode) ⊗ (loMode ⊗ loMode) :=
  let midSwap : (loMode ⊗ loMode) ⊗ (loMode ⊗ loMode) ⟶ (loMode ⊗ loMode) ⊗ (loMode ⊗ loMode) :=
    (α_ loMode loMode (loMode ⊗ loMode)).hom ≫
      (loMode ◁ (α_ loMode loMode loMode).inv) ≫
      (loMode ◁ (loSwap ▷ loMode)) ≫
      (loMode ◁ (α_ loMode loMode loMode).hom) ≫
      (α_ loMode loMode (loMode ⊗ loMode)).inv
  (loSwap ⊗ₘ 𝟙 (loMode ⊗ loMode)) ≫ midSwap ≫ (loSwap ⊗ₘ 𝟙 (loMode ⊗ loMode))

/-- **Polarising beam splitter (PBS) in `QPath` (`main.tex:739-744`)**: swaps the $V$-modes
(modes 0 and 2) of two dual-rail qubits while fixing their $H$-modes (modes 1 and 3). -/
noncomputable def qPBS : dualRailQubit ⊗ dualRailQubit ⟶ dualRailQubit ⊗ dualRailQubit :=
  (qSigma ⊗ₘ 𝟙 dualRailQubit) ≫ qMiddleSwap ≫ (qSigma ⊗ₘ 𝟙 dualRailQubit)

/-- Typed `ModuleCat` image of `qPBS`. -/
@[expose] noncomputable def bPBSHom : BQubit ⊗ BQubit ⟶ BQubit ⊗ BQubit :=
  qpathBosonicInterp.map qPBS

/-- Action of `bPBSHom` on four-mode Fock basis tensors: swaps the first and third modes. -/
theorem bPBSHom_apply (a b c d : ℕ) :
    bPBSHom ((bKet a ⊗ₜ[ℂ] bKet b) ⊗ₜ[ℂ] (bKet c ⊗ₜ[ℂ] bKet d)) =
      (bKet c ⊗ₜ[ℂ] bKet b) ⊗ₜ[ℂ] (bKet a ⊗ₜ[ℂ] bKet d) := by
  have hm : bPBSHom = (bSigmaHom ⊗ₘ 𝟙 BQubit) ≫ bMiddleSwapHom ≫ (bSigmaHom ⊗ₘ 𝟙 BQubit) := by
    unfold bPBSHom qPBS
    simp only [Functor.map_comp, qpathBosonicInterp_map_tensorHom,
      CategoryTheory.Functor.map_id]; rfl
  rw [hm, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, bSigmaHom_apply, ConcreteCategory.id_apply,
    bMiddleSwapHom_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, bSigmaHom_apply,
    ConcreteCategory.id_apply]

/-- **PBS post-selected fusion (`main.tex:742-744`)**: applying `qPBS` followed by an $X$-basis
effect `dualRailBraPlus` on the second output qubit implements the fusion measurement `qubitFusion`
on dual-rail qubits. -/
theorem qPBS_fusion_sound :
    (dualRailEmbed ⊗ₘ dualRailEmbed) ≫
        qpathBosonicInterp.map (qPBS ≫ (𝟙 dualRailQubit ⊗ₘ dualRailBraPlus) ≫
          (ρ_ dualRailQubit).hom) =
      qubitFusion ≫ dualRailEmbed := by
  let T : ModuleCat.{0} ℂ := BQubit ⊗ BQubit
  let bPBSFusion : T ⟶ BQubit :=
    bPBSHom ≫ (𝟙 BQubit ⊗ₘ bBraPlusHom) ≫ (ρ_ BQubit).hom
  have hm : (qpathBosonicInterp.map (qPBS ≫ (𝟙 dualRailQubit ⊗ₘ dualRailBraPlus) ≫
      (ρ_ dualRailQubit).hom) : T ⟶ BQubit) = bPBSFusion := by
    dsimp only [bPBSFusion]; unfold bPBSHom
    simp only [Functor.map_comp, qpathBosonicInterp_map_tensorHom,
      CategoryTheory.Functor.map_id, qpathBosonicInterp_map_rightUnitor_hom]; rfl
  refine (congrArg (fun f : T ⟶ BQubit ↦ (dualRailEmbed ⊗ₘ dualRailEmbed) ≫ f) hm).trans ?_
  refine qubit_tensor_hom_ext ?_ ?_ ?_ ?_
  · dsimp only [bPBSFusion]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketH, dualRailKetHVec_eq,
      bPBSHom_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      dualRailBraPlus_eval, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
      qubitFusion_ketH_ketH, dualRailEmbed_ketH]
    simp [dualRailKetHVec_eq]
  · dsimp only [bPBSFusion]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketH, dualRailEmbed_ketV,
      dualRailKetHVec_eq, dualRailKetVVec_eq, bPBSHom_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul,
      ConcreteCategory.id_apply, dualRailBraPlus_eval,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, qubitFusion_ketH_ketV, map_zero]
    simp
  · dsimp only [bPBSFusion]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketH, dualRailEmbed_ketV,
      dualRailKetHVec_eq, dualRailKetVVec_eq, bPBSHom_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul,
      ConcreteCategory.id_apply, dualRailBraPlus_eval,
      ModuleCat.MonoidalCategory.rightUnitor_hom_apply, qubitFusion_ketV_ketH, map_zero]
    simp
  · dsimp only [bPBSFusion]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailEmbed_ketV, dualRailKetVVec_eq,
      bPBSHom_apply, ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
      dualRailBraPlus_eval, ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
      qubitFusion_ketV_ketV, dualRailEmbed_ketV]
    simp [dualRailKetVVec_eq]

/-- **PBS post-selected transpose of fusion (`main.tex:742-744`)**: preparing an ancillary
`dualRailKetPlus` photon, applying `qPBS`, and projecting onto the 2-qubit dual-rail subspace
implements the $Z$-copy map `qubitZCopy`. -/
theorem qPBS_transpose_sound :
    dualRailEmbed ≫
        qpathBosonicInterp.map ((ρ_ dualRailQubit).inv ≫
          (𝟙 dualRailQubit ⊗ₘ dualRailKetPlus) ≫ qPBS) ≫
        (dualRailProj ⊗ₘ dualRailProj) =
      qubitZCopy := by
  let T : ModuleCat.{0} ℂ := BQubit ⊗ BQubit
  let bPBSTransp : BQubit ⟶ T :=
    (ρ_ BQubit).inv ≫ (𝟙 BQubit ⊗ₘ bKetPlusHom) ≫ bPBSHom
  have hm : (qpathBosonicInterp.map ((ρ_ dualRailQubit).inv ≫
      (𝟙 dualRailQubit ⊗ₘ dualRailKetPlus) ≫ qPBS) : BQubit ⟶ T) = bPBSTransp := by
    dsimp only [bPBSTransp]; unfold bKetPlusHom bPBSHom
    simp only [Functor.map_comp, qpathBosonicInterp_map_rightUnitor_inv,
      qpathBosonicInterp_map_tensorHom, CategoryTheory.Functor.map_id]; rfl
  refine (congrArg (fun f : BQubit ⟶ T ↦
    dualRailEmbed ≫ f ≫ (dualRailProj ⊗ₘ dualRailProj)) hm).trans ?_
  refine qubit_hom_ext ?_ ?_
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, dualRailEmbed_ketH, qubitZCopy_ketH]
    dsimp only [bPBSTransp]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply, bKetPlusHom_one,
      TensorProduct.tmul_add, map_add, map_add]
    rw [dualRailKetHVec_eq, dualRailKetVVec_eq]
    rw [bPBSHom_apply, bPBSHom_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailProj_apply_basis,
      dualRailProj_apply_basis, dualRailProj_apply_basis]
    simp
  · rw [ModuleCat.comp_apply, ModuleCat.comp_apply, dualRailEmbed_ketV, qubitZCopy_ketV]
    dsimp only [bPBSTransp]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply, bKetPlusHom_one,
      TensorProduct.tmul_add, map_add, map_add]
    rw [dualRailKetHVec_eq, dualRailKetVVec_eq]
    rw [bPBSHom_apply, bPBSHom_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailProj_apply_basis,
      dualRailProj_apply_basis, dualRailProj_apply_basis]
    simp

/-- **Zhang et al. (2008) linear-optical Bell-state generator (`main.tex:745-748`)**: four single
photons in $\ket{+}$, two outer PBSs, two Hadamard rotations $\mathsf{BS}_H$ on the middle rails,
one central PBS, and two $X$-basis measurements $\bra{+}$. -/
noncomputable def zhang2008BellProtocol : 𝟙_ QPath ⟶ dualRailQubit ⊗ dualRailQubit :=
  let pairPrep : 𝟙_ QPath ⟶ dualRailQubit ⊗ dualRailQubit :=
    (λ_ (𝟙_ QPath)).inv ≫ (dualRailKetPlus ⊗ₘ dualRailKetPlus) ≫ qPBS
  let midMeas : dualRailQubit ⊗ dualRailQubit ⟶ 𝟙_ QPath :=
    (dualRailBSH ⊗ₘ dualRailBSH) ≫ qPBS ≫ (dualRailBraPlus ⊗ₘ dualRailBraPlus) ≫
      (λ_ (𝟙_ QPath)).hom
  (λ_ (𝟙_ QPath)).inv ≫ (pairPrep ⊗ₘ pairPrep) ≫
    (α_ dualRailQubit dualRailQubit (dualRailQubit ⊗ dualRailQubit)).hom ≫
    (dualRailQubit ◁ (α_ dualRailQubit dualRailQubit dualRailQubit).inv) ≫
    (dualRailQubit ◁ (midMeas ▷ dualRailQubit)) ≫
    (dualRailQubit ◁ (λ_ dualRailQubit).hom)

/-- **Verification of the Zhang (2008) protocol (`main.tex:745-748`)**: the 4-photon PBS + ZX
diagram evaluates to the exact dual-rail Bell state $\ket{H,H} + \ket{V,V}$, matching
`dualRailBellPlus`. -/
theorem zhang2008BellProtocol_eval :
    (qpathBosonicInterp.map zhang2008BellProtocol :
        𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit) (1 : ℂ) =
      (qpathBosonicInterp.map dualRailBellPlus :
        𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit) (1 : ℂ) := by
  rw [dualRailBellPlus_eval]
  let bPairPrep : 𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit :=
    (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv ≫ (bKetPlusHom ⊗ₘ bKetPlusHom) ≫ bPBSHom
  let bPhi : BQubit ⊗ BQubit ⟶ 𝟙_ (ModuleCat.{0} ℂ) :=
    bPBSHom ≫ (bBraPlusHom ⊗ₘ bBraPlusHom) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom
  let bMidMeas : BQubit ⊗ BQubit ⟶ 𝟙_ (ModuleCat.{0} ℂ) :=
    (bBSHHom ⊗ₘ bBSHHom) ≫ bPhi
  have hzhang :
      (qpathBosonicInterp.map zhang2008BellProtocol :
        𝟙_ (ModuleCat.{0} ℂ) ⟶ BQubit ⊗ BQubit) =
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).inv ≫ (bPairPrep ⊗ₘ bPairPrep) ≫
        (α_ BQubit BQubit (BQubit ⊗ BQubit)).hom ≫
        (𝟙 BQubit ⊗ₘ (α_ BQubit BQubit BQubit).inv) ≫
        (𝟙 BQubit ⊗ₘ (bMidMeas ⊗ₘ 𝟙 BQubit)) ≫
        (𝟙 BQubit ⊗ₘ (λ_ BQubit).hom) := by
    unfold zhang2008BellProtocol
    dsimp only [bPairPrep, bMidMeas, bPhi]
    unfold bKetPlusHom bPBSHom
    simp only [← id_tensorHom, ← tensorHom_id, Functor.map_comp,
      qpathBosonicInterp_map_leftUnitor_inv, qpathBosonicInterp_map_leftUnitor_hom,
      qpathBosonicInterp_map_associator_hom, qpathBosonicInterp_map_associator_inv,
      qpathBosonicInterp_map_tensorHom, CategoryTheory.Functor.map_id]; rfl
  have hprep : bPairPrep (1 : ℂ) =
      dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec +
      (bKet 1 ⊗ₜ[ℂ] bKet 1) ⊗ₜ[ℂ] (bKet 0 ⊗ₜ[ℂ] bKet 0) +
      (bKet 0 ⊗ₜ[ℂ] bKet 0) ⊗ₜ[ℂ] (bKet 1 ⊗ₜ[ℂ] bKet 1) +
      dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec := by
    dsimp only [bPairPrep]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply,
      ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, bKetPlusHom_one]
    rw [dualRailKetHVec_eq, dualRailKetVVec_eq]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, bPBSHom_apply]
    abel
  have hphi : ∀ a b c d : ℕ,
      bPhi ((bKet a ⊗ₜ[ℂ] bKet b) ⊗ₜ[ℂ] (bKet c ⊗ₜ[ℂ] bKet d)) =
        if c + b = 1 ∧ a + d = 1 then 1 else 0 := by
    intro a b c d
    dsimp only [bPhi]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, bPBSHom_apply,
      ModuleCat.MonoidalCategory.tensorHom_tmul, dualRailBraPlus_eval, dualRailBraPlus_eval,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply, smul_eq_mul]
    by_cases h1 : c + b = 1 <;> by_cases h2 : a + d = 1 <;> simp [h1, h2]
  have hH00 : bBSHHom (bKet 0 ⊗ₜ[ℂ] bKet 0) = bKet 0 ⊗ₜ[ℂ] bKet 0 := bTwoModeHom_00 _ _ _ _
  have hH01 : bBSHHom (bKet 0 ⊗ₜ[ℂ] bKet 1) =
      (Real.sqrt 2 : ℂ)⁻¹ • (bKet 1 ⊗ₜ[ℂ] bKet 0) +
      (Real.sqrt 2 : ℂ)⁻¹ • (bKet 0 ⊗ₜ[ℂ] bKet 1) := bTwoModeHom_01 _ _ _ _
  have hH10 : bBSHHom (bKet 1 ⊗ₜ[ℂ] bKet 0) =
      (-(Real.sqrt 2 : ℂ)⁻¹) • (bKet 1 ⊗ₜ[ℂ] bKet 0) +
      (Real.sqrt 2 : ℂ)⁻¹ • (bKet 0 ⊗ₜ[ℂ] bKet 1) := bTwoModeHom_10 _ _ _ _
  have hH11 : bBSHHom (bKet 1 ⊗ₜ[ℂ] bKet 1) =
      (-(Real.sqrt 2 : ℂ)⁻¹) • (bKet 2 ⊗ₜ[ℂ] bKet 0) +
      (Real.sqrt 2 : ℂ)⁻¹ • (bKet 0 ⊗ₜ[ℂ] bKet 2) := by
    change bTwoModeHom (-(Real.sqrt 2 : ℂ)⁻¹) (Real.sqrt 2 : ℂ)⁻¹
      (Real.sqrt 2 : ℂ)⁻¹ (Real.sqrt 2 : ℂ)⁻¹ (bKet 1 ⊗ₜ[ℂ] bKet 1) = _
    rw [bTwoModeHom_11]
    have hzero : (-(Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by ring
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    have hmul : (Real.sqrt 2 : ℂ) * (-(Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ =
        -(Real.sqrt 2 : ℂ)⁻¹ := by field_simp [hne]
    have hmul2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ =
        (Real.sqrt 2 : ℂ)⁻¹ := by field_simp [hne]
    rw [hzero, zero_smul, add_zero, hmul, hmul2]
  have hmid : ∀ x y : BQubit, bMidMeas (x ⊗ₜ[ℂ] y) = bPhi (bBSHHom x ⊗ₜ[ℂ] bBSHHom y) := by
    intro x y
    dsimp only [bMidMeas]
    rw [ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul]
  have hm_01_01 : bMidMeas (dualRailKetHVec ⊗ₜ[ℂ] dualRailKetHVec) = 1 := by
    rw [hmid]; rw [dualRailKetHVec_eq]; rw [hH01]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_add, map_smul, hphi, smul_eq_mul]
    have hinv : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
      calc _ = (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by ring
        _ = 1 := two_mul_inv_sqrt_two_sq
    simpa using hinv
  have hm_10_10 : bMidMeas (dualRailKetVVec ⊗ₜ[ℂ] dualRailKetVVec) = 1 := by
    rw [hmid]; rw [dualRailKetVVec_eq]; rw [hH10]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_add, map_smul, hphi, smul_eq_mul]
    have hinv : (-(Real.sqrt 2 : ℂ)⁻¹) * (-(Real.sqrt 2 : ℂ)⁻¹) +
        (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
      calc _ = (2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ := by ring
        _ = 1 := two_mul_inv_sqrt_two_sq
    simpa using hinv
  have hm_01_10 : bMidMeas (dualRailKetHVec ⊗ₜ[ℂ] dualRailKetVVec) = 0 := by
    rw [hmid]; rw [dualRailKetHVec_eq, dualRailKetVVec_eq]; rw [hH01, hH10]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_add, map_smul, hphi, smul_eq_mul]
    norm_num
  have hm_10_01 : bMidMeas (dualRailKetVVec ⊗ₜ[ℂ] dualRailKetHVec) = 0 := by
    rw [hmid]; rw [dualRailKetHVec_eq, dualRailKetVVec_eq]; rw [hH01, hH10]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_add, map_smul, hphi, smul_eq_mul]
    norm_num
  have hm_00_L : ∀ y ∈ ([dualRailKetHVec, dualRailKetVVec,
      bKet 0 ⊗ₜ[ℂ] bKet 0, bKet 1 ⊗ₜ[ℂ] bKet 1] : List BQubit),
      bMidMeas ((bKet 0 ⊗ₜ[ℂ] bKet 0) ⊗ₜ[ℂ] y) = 0 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hmid]; rw [dualRailKetHVec_eq]; rw [hH00, hH01]
      simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul, hphi,
        smul_eq_mul]; norm_num
    · rcases List.mem_cons.mp hy with rfl | hy
      · rw [hmid]; rw [dualRailKetVVec_eq]; rw [hH00, hH10]
        simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul, hphi,
          smul_eq_mul]; norm_num
      · rcases List.mem_cons.mp hy with rfl | hy
        · rw [hmid, hH00]; simp [hphi]
        · rcases List.mem_singleton.mp hy with rfl
          rw [hmid, hH00, hH11]
          simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul, map_add, map_smul, hphi,
            smul_eq_mul]; norm_num
  have hm_11_L : ∀ y ∈ ([dualRailKetHVec, dualRailKetVVec,
      bKet 0 ⊗ₜ[ℂ] bKet 0, bKet 1 ⊗ₜ[ℂ] bKet 1] : List BQubit),
      bMidMeas ((bKet 1 ⊗ₜ[ℂ] bKet 1) ⊗ₜ[ℂ] y) = 0 := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [hmid]; rw [dualRailKetHVec_eq]; rw [hH11, hH01]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_add, map_smul, hphi, smul_eq_mul]; norm_num
    · rcases List.mem_cons.mp hy with rfl | hy
      · rw [hmid]; rw [dualRailKetVVec_eq]; rw [hH11, hH10]
        simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul, map_add, map_smul, hphi, smul_eq_mul]; norm_num
      · rcases List.mem_cons.mp hy with rfl | hy
        · rw [hmid, hH11, hH00]
          simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul, hphi,
            smul_eq_mul]; norm_num
        · rcases List.mem_singleton.mp hy with rfl
          rw [hmid, hH11]
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
            TensorProduct.tmul_smul, map_add, map_smul, hphi, smul_eq_mul]; norm_num
  have hm_00_R : ∀ x ∈ ([dualRailKetHVec, dualRailKetVVec] : List BQubit),
      bMidMeas (x ⊗ₜ[ℂ] (bKet 0 ⊗ₜ[ℂ] bKet 0)) = 0 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hmid]; rw [dualRailKetHVec_eq]; rw [hH01, hH00]
      simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul, hphi,
        smul_eq_mul]; norm_num
    · rcases List.mem_singleton.mp hx with rfl
      rw [hmid]; rw [dualRailKetVVec_eq]; rw [hH10, hH00]
      simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', map_add, map_smul, hphi,
        smul_eq_mul]; norm_num
  have hm_11_R : ∀ x ∈ ([dualRailKetHVec, dualRailKetVVec] : List BQubit),
      bMidMeas (x ⊗ₜ[ℂ] (bKet 1 ⊗ₜ[ℂ] bKet 1)) = 0 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hmid]; rw [dualRailKetHVec_eq]; rw [hH01, hH11]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_add, map_smul, hphi, smul_eq_mul]; norm_num
    · rcases List.mem_singleton.mp hx with rfl
      rw [hmid]; rw [dualRailKetVVec_eq]; rw [hH10, hH11]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, map_add, map_smul, hphi, smul_eq_mul]; norm_num
  have hwrap : ∀ q₁ q₂ q₃ q₄ : BQubit,
      (𝟙 BQubit ⊗ₘ (λ_ BQubit).hom)
        ((𝟙 BQubit ⊗ₘ (bMidMeas ⊗ₘ 𝟙 BQubit))
          ((𝟙 BQubit ⊗ₘ (α_ BQubit BQubit BQubit).inv)
            ((α_ BQubit BQubit (BQubit ⊗ BQubit)).hom
              ((q₁ ⊗ₜ[ℂ] q₂) ⊗ₜ[ℂ] (q₃ ⊗ₜ[ℂ] q₄))))) =
      bMidMeas (q₂ ⊗ₜ[ℂ] q₃) • (q₁ ⊗ₜ[ℂ] q₄) := by
    intro q₁ q₂ q₃ q₄
    have w1 : (α_ BQubit BQubit (BQubit ⊗ BQubit)).hom
        ((q₁ ⊗ₜ[ℂ] q₂) ⊗ₜ[ℂ] (q₃ ⊗ₜ[ℂ] q₄)) = q₁ ⊗ₜ[ℂ] (q₂ ⊗ₜ[ℂ] (q₃ ⊗ₜ[ℂ] q₄)) :=
      ModuleCat.MonoidalCategory.associator_hom_apply _ _ _
    have w2 : (𝟙 BQubit ⊗ₘ (α_ BQubit BQubit BQubit).inv)
        (q₁ ⊗ₜ[ℂ] (q₂ ⊗ₜ[ℂ] (q₃ ⊗ₜ[ℂ] q₄))) = q₁ ⊗ₜ[ℂ] ((q₂ ⊗ₜ[ℂ] q₃) ⊗ₜ[ℂ] q₄) := by
      rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
        ModuleCat.MonoidalCategory.associator_inv_apply]
    have w3 : (𝟙 BQubit ⊗ₘ (bMidMeas ⊗ₘ 𝟙 BQubit)) (q₁ ⊗ₜ[ℂ] ((q₂ ⊗ₜ[ℂ] q₃) ⊗ₜ[ℂ] q₄)) =
        q₁ ⊗ₜ[ℂ] (bMidMeas (q₂ ⊗ₜ[ℂ] q₃) ⊗ₜ[ℂ] q₄) := by
      rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
        ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply]
    have w4 : (𝟙 BQubit ⊗ₘ (λ_ BQubit).hom) (q₁ ⊗ₜ[ℂ] (bMidMeas (q₂ ⊗ₜ[ℂ] q₃) ⊗ₜ[ℂ] q₄)) =
        bMidMeas (q₂ ⊗ₜ[ℂ] q₃) • (q₁ ⊗ₜ[ℂ] q₄) := by
      rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ConcreteCategory.id_apply,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply, TensorProduct.tmul_smul]
    rw [w1, w2, w3, w4]
  refine (congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ (BQubit ⊗ BQubit : ModuleCat.{0} ℂ) ↦
    f (1 : ℂ)) hzhang).trans ?_
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, hprep]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hwrap,
    hm_01_01, hm_10_10, hm_01_10, hm_10_01]
  have z1 := hm_00_L dualRailKetHVec (by simp)
  have z2 := hm_00_L (bKet 1 ⊗ₜ[ℂ] bKet 1) (by simp)
  have z3 := hm_00_L (bKet 0 ⊗ₜ[ℂ] bKet 0) (by simp)
  have z4 := hm_00_L dualRailKetVVec (by simp)
  have z5 := hm_11_L dualRailKetHVec (by simp)
  have z6 := hm_11_L (bKet 1 ⊗ₜ[ℂ] bKet 1) (by simp)
  have z7 := hm_11_L (bKet 0 ⊗ₜ[ℂ] bKet 0) (by simp)
  have z8 := hm_11_L dualRailKetVVec (by simp)
  have z9 := hm_00_R dualRailKetHVec (by simp)
  have z10 := hm_00_R dualRailKetVVec (by simp)
  have z11 := hm_11_R dualRailKetHVec (by simp)
  have z12 := hm_11_R dualRailKetVVec (by simp)
  rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12]
  simp

end

end Papers.arxiv_2204_12985
