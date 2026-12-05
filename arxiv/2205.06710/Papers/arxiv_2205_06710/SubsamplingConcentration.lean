module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Bellavia, Eugenio Fabrizi,
   Benedetta Morini, "Linesearch Newton-CG methods for convex optimization with noise",
   arXiv:2205.06710, https://arxiv.org/abs/2205.06710. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06710.FiniteSum
public import Papers.arxiv_2205_06710.LocalConvergence
public import PaperLib.Probability.Concentration.MatrixBernstein.Classic
public import PaperLib.Probability.Concentration.MatrixBernstein.VectorDilation

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Subsampling Concentration Bounds for Finite-Sum Newton-CG (`arXiv:2205.06710`, Section 5)

Formalizes the probabilistic subsampling accuracy guarantees in Section 5 of
Bellavia, Fabrizi, and Morini (`arXiv:2205.06710`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on the finite-sum estimators and sample-size bounds in
`FiniteSum` and the local convergence conditions in `LocalConvergence`:

1. **Operator-Bernstein subsampling concentration** (`main.tex` lines 920–925, eqs. (38)–(39)):
   `subsampledGrad_withoutReplacement_prob_ge` via Jordan–Wielandt vector dilation
   (`EuclideanSpace.hermitDilation`) and `Matrix.matrix_bernstein_withoutReplacement_lambdaMax`,
   and `subsampledHess_withoutReplacement_prob_ge` via
   `Matrix.matrix_bernstein_powersetCard_norm`.
2. **Algorithm 5.1 & Lemma 4.6 bridges**:
   `subsampledGrad_withoutReplacement_isTrueGradientStep_prob_ge` and
   `finiteSum_subsampledGrad_isTrueGradientStep_prob_ge` (connecting eq. (38) and Step 2.2 to
   `IsTrueGradientStep`), and `subsampledHess_withoutReplacement_toEuclideanCLM_prob_ge`
   (connecting eq. (39) to Lemma 4.6's continuous-linear-map operator-norm bound via
   `Matrix.l2_opNorm_toEuclideanCLM`).
3. **Non-vacuity witnesses**: `subsamplingConcentration_witness_fin_two` on `Fin 2` and
   `finiteSum_subsampling_bridges_witness` on `Fin 44`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder NNReal
  ProbabilityTheory

namespace Papers.arxiv_2205_06710

section SubsamplingConcentration

private lemma probReal_lambdaMax_powersetCard_le
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m N : ℕ} (hmN : m ≤ N)
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {I : Ω → Finset (Fin N)}
    (hI : ProbabilityTheory.HasLaw I (ProbabilityTheory.uniformOn
      ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) μ)
    {M : ℝ} (hM : 0 ≤ M) (X : Fin N → Matrix d d ℝ)
    (hX_symm : ∀ i : Fin N, (X i).IsSymm) (hX_sum : ∑ i : Fin N, X i = 0)
    (hX_bdd : ∀ i : Fin N, ‖X i‖ ≤ M)
    {V : Matrix d d ℝ} (hV_le : ((m : ℝ) / N) • ∑ i : Fin N, (X i) ^ 2 ≤ V)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (∑ i ∈ I ω, X i).lambdaMax} ≤
      (Fintype.card d : ℝ) * Real.exp (-(t ^ 2 / 2) / (‖V‖ + M * t / 3)) := by
  classical
  let P_m : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard m
  let E : Set (Finset (Fin N)) := {s | t ≤ (∑ i ∈ s, X i).lambdaMax}
  have hE_meas : MeasurableSet E := E.toFinite.measurableSet
  have hlaw : μ.real {ω | t ≤ (∑ i ∈ I ω, X i).lambdaMax} =
      (ProbabilityTheory.uniformOn (P_m : Set (Finset (Fin N)))).real E := by
    change μ.real (I ⁻¹' E) = _
    rw [Measure.real_def, Measure.real_def,
      ← Measure.map_apply_of_aemeasurable hI.aemeasurable hE_meas, hI.map_eq]
  have hcard_eval : (ProbabilityTheory.uniformOn (P_m : Set (Finset (Fin N)))).real E =
      ((P_m.filter (fun s ↦ s ∈ E)).card : ℝ) / (P_m.card : ℝ) := by
    simpa only [Measure.map_id, id_eq] using
      Finset.measureReal_map_uniformOn_finset_apply P_m id hE_meas
  let α := {s : Finset (Fin N) // s.card = m}
  let _ : MeasurableSpace α := ⊤
  let μ_sub : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count
  have hid_sub : ProbabilityTheory.IsUniformFintype (id : α → α) μ_sub :=
    ProbabilityTheory.isUniformFintype_iff.mpr ⟨fun _ ↦ trivial, fun u ↦ by simp [μ_sub]⟩
  have hsub_eval : μ_sub.real {u : α | u.1 ∈ E} =
      ((Finset.univ.filter (fun u : α ↦ u.1 ∈ E)).card : ℝ) / (Fintype.card α : ℝ) := by
    simpa using hid_sub.measureReal_preimage_finset (Finset.univ.filter fun u : α ↦ u.1 ∈ E)
  have hcard_total : P_m.card = Fintype.card α := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun s hs ↦ (⟨s, Finset.mem_powersetCard_univ.mp hs⟩ : α))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.1, Finset.mem_powersetCard_univ.mpr u.2, rfl⟩)
  have hcard_filt : (P_m.filter (fun s ↦ s ∈ E)).card =
      (Finset.univ.filter (fun u : α ↦ u.1 ∈ E)).card :=
    Finset.card_bij
      (fun s hs ↦ (⟨s, Finset.mem_powersetCard_univ.mp (Finset.mem_filter.mp hs).1⟩ : α))
      (fun _ hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u hu ↦ ⟨u.1, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard_univ.mpr u.2, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
  let _ : MeasurableSpace (Equiv.Perm (Fin N)) := ⊤
  let μ₀ : Measure (Equiv.Perm (Fin N)) :=
    (Fintype.card (Equiv.Perm (Fin N)) : ℝ≥0∞)⁻¹ • Measure.count
  have hπ₀ : ProbabilityTheory.IsUniformFintype
      (id : Equiv.Perm (Fin N) → Equiv.Perm (Fin N)) μ₀ :=
    ProbabilityTheory.isUniformFintype_iff.mpr ⟨fun _ ↦ trivial, fun p ↦ by simp [μ₀]⟩
  have hI₀ := Matrix.isUniformFintype_perm_image_subtype hmN hπ₀
  have hperm_eq : μ_sub.real {u : α | u.1 ∈ E} =
      μ₀.real {p : Equiv.Perm (Fin N) | t ≤
        (∑ i : Fin m, X (p (Fin.castLEEmb hmN i))).lambdaMax} := by
    have h1 := hid_sub.measureReal_preimage {u : α | u.1 ∈ E}
    have h2 := hI₀.measureReal_preimage {u : α | u.1 ∈ E}
    have hsum_eq (p : Equiv.Perm (Fin N)) :
        ∑ i ∈ Finset.univ.image (fun i : Fin m ↦ p (Fin.castLE hmN i)), X i =
          ∑ i : Fin m, X (p (Fin.castLEEmb hmN i)) := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hmN (p.injective hab))]
      rfl
    change μ_sub.real ((id : α → α) ⁻¹' {u : α | u.1 ∈ E}) = _
    rw [h1, ← h2]
    congr 1
    ext p
    change t ≤ (∑ i ∈ Finset.univ.image (fun i : Fin m ↦ p (Fin.castLE hmN i)), X i).lambdaMax ↔
      t ≤ (∑ i : Fin m, X (p (Fin.castLEEmb hmN i))).lambdaMax
    rw [hsum_eq p]
  rw [hlaw, hcard_eval, hcard_total, hcard_filt, ← hsub_eval, hperm_eq]
  exact Matrix.matrix_bernstein_withoutReplacement_lambdaMax (Fin.castLEEmb hmN) hπ₀ hM X
    hX_symm hX_sum hX_bdd hV_le ht

private lemma uniformOn_powersetCard_prob_eq_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m N : ℕ} (hmN : m ≤ N)
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {I : Ω → Finset (Fin N)}
    (hI : ProbabilityTheory.HasLaw I (ProbabilityTheory.uniformOn
      ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    (good : Finset (Fin N) → Prop)
    (hall : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, good s) :
    P.real {ω | good (I ω)} = 1 := by
  classical
  let P_m : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard m
  let E : Set (Finset (Fin N)) := {s | good s}
  have hE_meas : MeasurableSet E := E.toFinite.measurableSet
  have heval : P.real {ω | good (I ω)} = ((P_m.filter good).card : ℝ) / (P_m.card : ℝ) := by
    have hpre : I ⁻¹' E = {ω | good (I ω)} := rfl
    have hmap : P (I ⁻¹' E) = ProbabilityTheory.uniformOn (P_m : Set (Finset (Fin N))) E := by
      rw [← Measure.map_apply_of_aemeasurable hI.aemeasurable hE_meas, hI.map_eq]
    have h1 := Finset.measureReal_map_uniformOn_finset_apply P_m id hE_meas
    simp only [Measure.map_id, id_eq, Measure.real_def] at h1
    have hfilt_eq : P_m.filter (fun i ↦ i ∈ E) = P_m.filter good := by
      ext i; simp [E]
    rw [hfilt_eq] at h1
    rw [Measure.real_def, ← hpre, hmap]
    exact h1
  have hfilt : P_m.filter good = P_m := Finset.filter_true_of_mem hall
  have hP_pos : (0 : ℝ) < P_m.card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hmN)))
  rw [heval, hfilt, div_self hP_pos.ne']

private lemma uniformOn_powersetCard_prob_ge_of_compl
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m N : ℕ} (hmN : m ≤ N)
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {I : Ω → Finset (Fin N)}
    (hI : ProbabilityTheory.HasLaw I (ProbabilityTheory.uniformOn
      ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    (good bad : Finset (Fin N) → Prop)
    (himpl : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, ¬ good s → bad s)
    {δ : ℝ} (hbad : P.real {ω | bad (I ω)} ≤ δ) :
    1 - δ ≤ P.real {ω | good (I ω)} := by
  classical
  let P_m : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard m
  have hP_pos : (0 : ℝ) < P_m.card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hmN)))
  have heval (Q : Finset (Fin N) → Prop) :
      P.real {ω | Q (I ω)} = ((P_m.filter Q).card : ℝ) / (P_m.card : ℝ) := by
    let E : Set (Finset (Fin N)) := {s | Q s}
    have hE_meas : MeasurableSet E := E.toFinite.measurableSet
    have hpre : I ⁻¹' E = {ω | Q (I ω)} := rfl
    have hmap : P (I ⁻¹' E) = ProbabilityTheory.uniformOn (P_m : Set (Finset (Fin N))) E := by
      rw [← Measure.map_apply_of_aemeasurable hI.aemeasurable hE_meas, hI.map_eq]
    have h1 := Finset.measureReal_map_uniformOn_finset_apply P_m id hE_meas
    simp only [Measure.map_id, id_eq, Measure.real_def] at h1
    have hfilt_eq : P_m.filter (fun i ↦ i ∈ E) = P_m.filter Q := by
      ext i; simp [E]
    rw [hfilt_eq] at h1
    rw [Measure.real_def, ← hpre, hmap]
    exact h1
  have hsub : P_m.filter (fun s ↦ ¬ good s) ⊆ P_m.filter bad := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, himpl s hs.1 hs.2⟩
  have hcompl_le : ((P_m.filter (fun s ↦ ¬ good s)).card : ℝ) / (P_m.card : ℝ) ≤ δ := by
    refine le_trans ?_ (heval bad ▸ hbad)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hP_pos.le
  have hsplit : (P_m.filter good).card + (P_m.filter (fun s ↦ ¬ good s)).card = P_m.card :=
    Finset.card_filter_add_card_filter_not good
  have hsum_one : ((P_m.filter good).card : ℝ) / (P_m.card : ℝ) +
      ((P_m.filter (fun s ↦ ¬ good s)).card : ℝ) / (P_m.card : ℝ) = 1 := by
    rw [← add_div, ← Nat.cast_add, hsplit, div_self hP_pos.ne']
  rw [heval good]
  linarith

private lemma uniformOn_powersetCard_prob_mono
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {m N : ℕ} (hmN : m ≤ N)
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {I : Ω → Finset (Fin N)}
    (hI : ProbabilityTheory.HasLaw I (ProbabilityTheory.uniformOn
      ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    (Q₁ Q₂ : Finset (Fin N) → Prop)
    (himpl : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard m, Q₁ s → Q₂ s) :
    P.real {ω | Q₁ (I ω)} ≤ P.real {ω | Q₂ (I ω)} := by
  classical
  let P_m : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard m
  have hP_pos : (0 : ℝ) < P_m.card := Nat.cast_pos.mpr
    (Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr (by simpa using hmN)))
  have heval (Q : Finset (Fin N) → Prop) :
      P.real {ω | Q (I ω)} = ((P_m.filter Q).card : ℝ) / (P_m.card : ℝ) := by
    let E : Set (Finset (Fin N)) := {s | Q s}
    have hE_meas : MeasurableSet E := E.toFinite.measurableSet
    have hpre : I ⁻¹' E = {ω | Q (I ω)} := rfl
    have hmap : P (I ⁻¹' E) = ProbabilityTheory.uniformOn (P_m : Set (Finset (Fin N))) E := by
      rw [← Measure.map_apply_of_aemeasurable hI.aemeasurable hE_meas, hI.map_eq]
    have h1 := Finset.measureReal_map_uniformOn_finset_apply P_m id hE_meas
    simp only [Measure.map_id, id_eq, Measure.real_def] at h1
    have hfilt_eq : P_m.filter (fun i ↦ i ∈ E) = P_m.filter Q := by
      ext i; simp [E]
    rw [hfilt_eq] at h1
    rw [Measure.real_def, ← hpre, hmap]
    exact h1
  have hsub : P_m.filter Q₁ ⊆ P_m.filter Q₂ := by
    intro s hs
    rw [Finset.mem_filter] at hs ⊢
    exact ⟨hs.1, himpl s hs.1 hs.2⟩
  rw [heval Q₁, heval Q₂]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hP_pos.le

private lemma norm_toEuclideanLin_clm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ = ‖A‖ := by
  have h : A.toEuclideanLin.toContinuousLinearMap = Matrix.toEuclideanCLM (𝕜 := ℝ) A := by
    ext v
    simp [Matrix.toEuclideanCLM_apply]
  rw [h, Matrix.l2_opNorm_toEuclideanCLM]

private lemma bernstein_exponent_le_neg_log {m_r κ γ L vnorm : ℝ}
    (hm : 0 < m_r) (hκ : 0 < κ) (hγ : 0 < γ) (hL : 0 ≤ L)
    (hv0 : 0 ≤ vnorm) (hv : vnorm ≤ m_r * κ ^ 2)
    (hbound : (4 * κ / γ) * (κ / γ + 1 / 3) * L ≤ m_r) :
    -((m_r * γ) ^ 2 / 2) / (vnorm + (2 * κ) * (m_r * γ) / 3) ≤ -L := by
  have hden1 : 0 < vnorm + (2 * κ) * (m_r * γ) / 3 := by positivity
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ hden1]
  have hden2 : vnorm + (2 * κ) * (m_r * γ) / 3 ≤ 2 * m_r * κ ^ 2 + (2 * κ) * (m_r * γ) / 3 := by
    nlinarith [sq_pos_of_pos hκ]
  have hid : L * (2 * m_r * κ ^ 2 + (2 * κ) * (m_r * γ) / 3) =
      (m_r * γ ^ 2 / 2) * ((4 * κ / γ) * (κ / γ + 1 / 3) * L) := by
    field_simp [hγ.ne']
    ring
  calc L * (vnorm + (2 * κ) * (m_r * γ) / 3)
      ≤ L * (2 * m_r * κ ^ 2 + (2 * κ) * (m_r * γ) / 3) :=
        mul_le_mul_of_nonneg_left hden2 hL
    _ = (m_r * γ ^ 2 / 2) * ((4 * κ / γ) * (κ / γ + 1 / 3) * L) := hid
    _ ≤ (m_r * γ ^ 2 / 2) * m_r :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (m_r * γ) ^ 2 / 2 := by ring

private lemma sum_hermitDilation {d : Type*} {ι : Type*}
    (s : Finset ι) (v : ι → EuclideanSpace ℝ d) :
    ∑ i ∈ s, EuclideanSpace.hermitDilation (v i) =
      EuclideanSpace.hermitDilation (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [EuclideanSpace.hermitDilation_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EuclideanSpace.hermitDilation_add]

private lemma sum_norm_sub_mean_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (hN : 0 < N) (z : Fin N → E) :
    ∑ i : Fin N, ‖z i - (1 / (N : ℝ)) • ∑ j : Fin N, z j‖ ^ 2 ≤ ∑ i : Fin N, ‖z i‖ ^ 2 := by
  set zbar : E := (1 / (N : ℝ)) • ∑ j : Fin N, z j
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_z : ∑ i : Fin N, z i = (N : ℝ) • zbar := by
    simp [zbar, smul_smul, mul_inv_cancel₀ hN_ne]
  have h_expand : ∑ i : Fin N, ‖z i - zbar‖ ^ 2 =
      (∑ i : Fin N, ‖z i‖ ^ 2) - 2 * ∑ i : Fin N, ⟪z i, zbar⟫_ℝ + ∑ _i : Fin N, ‖zbar‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [h_expand, ← sum_inner, hsum_z, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnn : 0 ≤ (N : ℝ) * ‖zbar‖ ^ 2 := by positivity
  linarith

private lemma sum_matrix_sub_mean_sq_le {n N : ℕ} (hN : 0 < N)
    (A : Fin N → Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i : Fin N, (A i).IsSymm) :
    ∑ i : Fin N, (A i - (1 / (N : ℝ)) • ∑ j : Fin N, A j) ^ 2 ≤ ∑ i : Fin N, (A i) ^ 2 := by
  set Abar : Matrix (Fin n) (Fin n) ℝ := (1 / (N : ℝ)) • ∑ j : Fin N, A j
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_A : ∑ i : Fin N, A i = (N : ℝ) • Abar := by
    simp [Abar, smul_smul, mul_inv_cancel₀ hN_ne]
  have hsq_id : ∑ i : Fin N, (A i - Abar) ^ 2 =
      (∑ i : Fin N, (A i) ^ 2) - (N : ℝ) • (Abar ^ 2) := by
    have hterm (i : Fin N) : (A i - Abar) ^ 2 =
        (A i) ^ 2 - A i * Abar - Abar * A i + Abar ^ 2 := by
      simp only [sq, sub_mul, mul_sub]
      abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hsum_A, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul ℝ, smul_mul_assoc, mul_smul_comm, ← sq]
    abel
  have hAbar_symm : Abar.IsSymm := by
    have hsum_symm : (∑ j : Fin N, A j).IsSymm := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction with
      | empty => simp [Matrix.IsSymm]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hA a).add ih
    exact hsum_symm.smul _
  have hpsd : ((N : ℝ) • (Abar ^ 2)).PosSemidef := by
    have hsq_psd : (Abar ^ 2).PosSemidef := by
      have h : (Abarᴴ * Abar).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Abar
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hAbar_symm.eq, ← sq] at h
    exact hsq_psd.smul (Nat.cast_nonneg N)
  rw [hsq_id, Matrix.le_iff, sub_sub_cancel]
  exact hpsd

private lemma matrix_sq_le_norm_sq_smul_one {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {κ : ℝ} (hκ : ‖A‖ ≤ κ) :
    A ^ 2 ≤ κ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hsq_psd : (A ^ 2).PosSemidef := by
    have h : (Aᴴ * A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq, ← sq] at h
  have hsq_symm : (A ^ 2).IsSymm := Matrix.isHermitian_iff_isSymm.mp hsq_psd.isHermitian
  rw [← hsq_symm.lambdaMax_le_iff_le_smul_one, hsq_psd.lambdaMax_eq_norm]
  exact (norm_pow_le' A (by omega)).trans (pow_le_pow_left₀ (norm_nonneg A) hκ 2)

private lemma subsampledGrad_tail_prob_le
    {N m n : ℕ} (hmN : m ≤ N) (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {N_g : Ω → Finset (Fin N)}
    (hNg : ProbabilityTheory.HasLaw N_g
      (ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    {grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {κ_fg γ_g δ_g : ℝ}
    (hκ : 0 < κ_fg) (hγ : 0 < γ_g) (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hbound : ∀ i : Fin N, ‖grad_i i x‖ ≤ κ_fg)
    (hB : (4 * κ_fg / γ_g) * (κ_fg / γ_g + 1 / 3) * Real.log ((n + 1 : ℝ) / δ_g) ≤ (m : ℝ)) :
    P.real {ω | (m : ℝ) * γ_g ≤
      (∑ i ∈ N_g ω, EuclideanSpace.hermitDilation (grad_i i x -
        finiteSumGrad N grad_i x)).lambdaMax} ≤
      δ_g := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set L : ℝ := Real.log ((n + 1 : ℝ) / δ_g)
  have hL_pos : 0 < L := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ0]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < (4 * κ_fg / γ_g) * (κ_fg / γ_g + 1 / 3) * L) hB
  let g_bar : EuclideanSpace ℝ (Fin n) := finiteSumGrad N grad_i x
  have hg_bar_norm : ‖g_bar‖ ≤ κ_fg := by
    simpa [g_bar, fullBatch_subsampledGrad_eq] using
      norm_subsampledGrad_le (N_g := Finset.univ) hκ.le fun i _ ↦ hbound i
  let v : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ grad_i i x - g_bar
  have hv_sum : ∑ i : Fin N, v i = 0 := by
    simp only [v, g_bar, finiteSumGrad_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
      mul_inv_cancel₀ hN_ne, one_smul, sub_self]
  have hv_bdd (i : Fin N) : ‖v i‖ ≤ 2 * κ_fg := by
    calc ‖v i‖ ≤ ‖grad_i i x‖ + ‖g_bar‖ := norm_sub_le _ _
      _ ≤ κ_fg + κ_fg := add_le_add (hbound i) hg_bar_norm
      _ = 2 * κ_fg := by ring
  let X : Fin N → Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
    fun i ↦ EuclideanSpace.hermitDilation (v i)
  have hX_symm (i : Fin N) : (X i).IsSymm := EuclideanSpace.isSymm_hermitDilation (v i)
  have hX_sum : ∑ i : Fin N, X i = 0 := by
    simp only [X]
    rw [sum_hermitDilation Finset.univ v, hv_sum, EuclideanSpace.hermitDilation_zero]
  have hX_bdd (i : Fin N) : ‖X i‖ ≤ 2 * κ_fg := by
    rw [EuclideanSpace.norm_hermitDilation]
    exact hv_bdd i
  let w : Fin N → ℝ := fun _ ↦ (m : ℝ) / (N : ℝ)
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin N)), 0 ≤ w i := fun _ _ ↦ by positivity
  let V : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℝ :=
    ((m : ℝ) / (N : ℝ)) • ∑ i : Fin N, (X i) ^ 2
  have hV_norm : ‖V‖ ≤ (m : ℝ) * κ_fg ^ 2 := by
    have hV_eq : V = ∑ i ∈ (Finset.univ : Finset (Fin N)),
        w i • (EuclideanSpace.hermitDilation (v i)) ^ 2 := by
      simp [V, X, w, Finset.smul_sum]
    rw [hV_eq, EuclideanSpace.norm_sum_smul_hermitDilation_sq Finset.univ hw_nn v]
    simp only [w, ← Finset.mul_sum]
    calc ((m : ℝ) / (N : ℝ)) * ∑ i : Fin N, ‖v i‖ ^ 2
        ≤ ((m : ℝ) / (N : ℝ)) * ∑ i : Fin N, ‖grad_i i x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_norm_sub_mean_sq_le hN fun i ↦ grad_i i x) (by positivity)
      _ ≤ ((m : ℝ) / (N : ℝ)) * ∑ _i : Fin N, κ_fg ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hbound i) 2)
            (by positivity)
      _ = (m : ℝ) * κ_fg ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_ne]
  have htail := probReal_lambdaMax_powersetCard_le (d := Fin n ⊕ Fin 1) hmN hNg
    (by positivity : 0 ≤ 2 * κ_fg) X hX_symm hX_sum hX_bdd (V := V) le_rfl
    (t := (m : ℝ) * γ_g) (by positivity)
  have hexp := bernstein_exponent_le_neg_log hm_pos_r hκ hγ hL_pos.le (norm_nonneg V) hV_norm hB
  calc P.real {ω | (m : ℝ) * γ_g ≤ (∑ i ∈ N_g ω, X i).lambdaMax}
      ≤ (Fintype.card (Fin n ⊕ Fin 1) : ℝ) *
          Real.exp (-(((m : ℝ) * γ_g) ^ 2 / 2) / (‖V‖ + (2 * κ_fg) * ((m : ℝ) * γ_g) / 3)) :=
        htail
    _ ≤ (n + 1 : ℝ) * Real.exp (-L) := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = δ_g := by
        simp only [L, Real.exp_neg, Real.exp_log (by positivity : 0 < (n + 1 : ℝ) / δ_g)]
        field_simp [hδ0.ne']

private lemma subsampledHess_tail_prob_le
    {N m n : ℕ} (hmN : m ≤ N) (hN : 0 < N) (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {N_H : Ω → Finset (Fin N)}
    (hNH : ProbabilityTheory.HasLaw N_H
      (ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    {hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {κ_fH C η δ_H : ℝ}
    (hκ : 0 < κ_fH) (hC : 0 < C) (hη : 0 < η) (hδ0 : 0 < δ_H) (hδ1 : δ_H < 1)
    (hsymm : ∀ i : Fin N, (hess_i i x).IsSymm)
    (hbound : ∀ i : Fin N, ‖hess_i i x‖ ≤ κ_fH)
    (hB : (4 * κ_fH / (C * η)) * (κ_fH / (C * η) + 1 / 3) * Real.log ((2 * n : ℝ) / δ_H) ≤
      (m : ℝ)) :
    P.real {ω | (m : ℝ) * (C * η) ≤ ‖∑ i ∈ N_H ω, (hess_i i x - finiteSumHess N hess_i x)‖} ≤
      δ_H := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hCη : 0 < C * η := mul_pos hC hη
  set L : ℝ := Real.log ((2 * n : ℝ) / δ_H)
  have hL_pos : 0 < L := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ0]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have hm_pos_r : (0 : ℝ) < (m : ℝ) :=
    lt_of_lt_of_le (by positivity : 0 < (4 * κ_fH / (C * η)) * (κ_fH / (C * η) + 1 / 3) * L) hB
  let H_bar : Matrix (Fin n) (Fin n) ℝ := finiteSumHess N hess_i x
  have hH_bar_symm : H_bar.IsSymm := by
    have hsum_symm : (∑ i : Fin N, hess_i i x).IsSymm := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction with
      | empty => simp [Matrix.IsSymm]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (hsymm a).add ih
    exact hsum_symm.smul _
  have hH_bar_norm : ‖H_bar‖ ≤ κ_fH := by
    rw [show H_bar = (1 / (N : ℝ)) • ∑ i : Fin N, hess_i i x from rfl,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hsum : ‖∑ i : Fin N, hess_i i x‖ ≤ (N : ℝ) * κ_fH := calc
      ‖∑ i : Fin N, hess_i i x‖ ≤ ∑ i : Fin N, ‖hess_i i x‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, κ_fH := Finset.sum_le_sum fun i _ ↦ hbound i
      _ = (N : ℝ) * κ_fH := by simp
    calc 1 / (N : ℝ) * ‖∑ i : Fin N, hess_i i x‖
        ≤ 1 / (N : ℝ) * ((N : ℝ) * κ_fH) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = κ_fH := by field_simp [hN_ne]
  let X : Fin N → Matrix (Fin n) (Fin n) ℝ := fun i ↦ hess_i i x - H_bar
  have hX_symm (i : Fin N) : (X i).IsSymm := (hsymm i).sub hH_bar_symm
  have hX_sum : ∑ i : Fin N, X i = 0 := by
    simp only [X, H_bar, finiteSumHess_apply, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div,
      mul_inv_cancel₀ hN_ne, one_smul, sub_self]
  have hX_bdd (i : Fin N) : ‖X i‖ ≤ 2 * κ_fH := by
    calc ‖X i‖ ≤ ‖hess_i i x‖ + ‖H_bar‖ := norm_sub_le _ _
      _ ≤ κ_fH + κ_fH := add_le_add (hbound i) hH_bar_norm
      _ = 2 * κ_fH := by ring
  let V : Matrix (Fin n) (Fin n) ℝ := ((m : ℝ) * κ_fH ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hV_le : ((m : ℝ) / (N : ℝ)) • ∑ i : Fin N, (X i) ^ 2 ≤ V := by
    have hsum_le : ∑ i : Fin N, (X i) ^ 2 ≤
        ((N : ℝ) * κ_fH ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := calc
      ∑ i : Fin N, (X i) ^ 2 ≤ ∑ i : Fin N, (hess_i i x) ^ 2 :=
        sum_matrix_sub_mean_sq_le hN (fun i ↦ hess_i i x) hsymm
      _ ≤ ∑ _i : Fin N, κ_fH ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) :=
        Finset.sum_le_sum fun i _ ↦ matrix_sq_le_norm_sq_smul_one (hsymm i) (hbound i)
      _ = ((N : ℝ) * κ_fH ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
          smul_smul]
    calc ((m : ℝ) / (N : ℝ)) • ∑ i : Fin N, (X i) ^ 2
        ≤ ((m : ℝ) / (N : ℝ)) • (((N : ℝ) * κ_fH ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) :=
          smul_le_smul_of_nonneg_left hsum_le (by positivity)
      _ = V := by
          simp only [V, smul_smul]
          congr 1
          field_simp [hN_ne]
  have hV_norm : ‖V‖ = (m : ℝ) * κ_fH ^ 2 := by
    rw [show V = ((m : ℝ) * κ_fH ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl,
      norm_smul, Real.norm_of_nonneg (by positivity), ← Matrix.diagonal_one,
      Matrix.l2_opNorm_diagonal]
    simp
  have htail := Matrix.matrix_bernstein_powersetCard_norm (d := Fin n) hmN hNH
    (by positivity : 0 ≤ 2 * κ_fH) X hX_symm hX_sum hX_bdd hV_le
    (t := (m : ℝ) * (C * η)) (by positivity)
  have hexp := bernstein_exponent_le_neg_log hm_pos_r hκ hCη hL_pos.le (norm_nonneg V) hV_norm.le hB
  calc P.real {ω | (m : ℝ) * (C * η) ≤ ‖∑ i ∈ N_H ω, X i‖}
      ≤ 2 * (Fintype.card (Fin n) : ℝ) *
          Real.exp (-(((m : ℝ) * (C * η)) ^ 2 / 2) /
            (‖V‖ + (2 * κ_fH) * ((m : ℝ) * (C * η)) / 3)) := htail
    _ ≤ (2 * (n : ℝ)) * Real.exp (-L) := by
        rw [Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ = δ_H := by
        simp only [L, Real.exp_neg, Real.exp_log (by positivity : 0 < (2 * n : ℝ) / δ_H)]
        field_simp [hδ0.ne']

/-- **Operator-Bernstein without-replacement gradient concentration** (`main.tex` line 923,
eq. (38) `\label{ngk}`): if `N_g` is drawn uniformly without replacement of size `m` from
`{1, ..., N}` and `m ≥ gradSampleSizeBound N n κ_fg γ_g δ_g`, then
`‖subsampledGrad N grad_i N_g x - finiteSumGrad N grad_i x‖ ≤ γ_g` holds with probability at
least `1 - δ_g`. -/
theorem subsampledGrad_withoutReplacement_prob_ge
    (N m n : ℕ) (hmN : m ≤ N) (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {N_g : Ω → Finset (Fin N)}
    (hNg : ProbabilityTheory.HasLaw N_g
      (ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    {grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {κ_fg γ_g δ_g : ℝ}
    (hκ : 0 ≤ κ_fg) (hγ : 0 < γ_g) (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hbound : ∀ i : Fin N, ‖grad_i i x‖ ≤ κ_fg)
    (hsample : gradSampleSizeBound N n κ_fg γ_g δ_g ≤ (m : ℝ)) :
    1 - δ_g ≤
      P.real {ω | ‖subsampledGrad N grad_i (N_g ω) x - finiteSumGrad N grad_i x‖ ≤ γ_g} := by
  rcases hmN.lt_or_eq with hm_lt_N | hm_eq_N
  · rcases hκ.eq_or_lt with rfl | hκ_pos
    · have hzero : ∀ i : Fin N, grad_i i x = 0 := fun i ↦ norm_le_zero_iff.mp (hbound i)
      have huniv_ev : {ω | ‖subsampledGrad N grad_i (N_g ω) x - finiteSumGrad N grad_i x‖ ≤ γ_g} =
          Set.univ := by
        ext ω
        simp [subsampledGrad_apply, finiteSumGrad_apply, hzero, hγ.le]
      rw [huniv_ev, probReal_univ]
      linarith
    · have hL_pos : 0 < Real.log ((n + 1 : ℝ) / δ_g) := by
        refine Real.log_pos ?_
        rw [one_lt_div hδ0]
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      have hB : (4 * κ_fg / γ_g) * (κ_fg / γ_g + 1 / 3) * Real.log ((n + 1 : ℝ) / δ_g) ≤
          (m : ℝ) := by
        have hlt : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hm_lt_N
        rcases le_or_gt (N : ℝ)
            ((4 * κ_fg / γ_g) * (κ_fg / γ_g + 1 / 3) * Real.log ((n + 1 : ℝ) / δ_g)) with
          hNB | hBN
        · rw [gradSampleSizeBound_def, min_eq_left hNB] at hsample
          linarith
        · rwa [gradSampleSizeBound_def, min_eq_right hBN.le] at hsample
      have hm_pos_r : (0 : ℝ) < (m : ℝ) :=
        lt_of_lt_of_le (by positivity) hB
      have hprob_bad := subsampledGrad_tail_prob_le hmN hN hNg hκ_pos hγ hδ0 hδ1 hbound hB
      refine uniformOn_powersetCard_prob_ge_of_compl hmN hNg
        (fun s ↦ ‖subsampledGrad N grad_i s x - finiteSumGrad N grad_i x‖ ≤ γ_g)
        (fun s ↦ (m : ℝ) * γ_g ≤
          (∑ i ∈ s, EuclideanSpace.hermitDilation (grad_i i x -
            finiteSumGrad N grad_i x)).lambdaMax)
        (fun s hs hnot ↦ ?_) hprob_bad
      have hcard_s : s.card = m := (Finset.mem_powersetCard.mp hs).2
      have hdiff_eq : subsampledGrad N grad_i s x - finiteSumGrad N grad_i x =
          (1 / (m : ℝ)) • ∑ i ∈ s, (grad_i i x - finiteSumGrad N grad_i x) := by
        rw [subsampledGrad_apply, hcard_s, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
          hcard_s, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hm_pos_r.ne',
          one_smul]
      have hlam_eq :
          (∑ i ∈ s, EuclideanSpace.hermitDilation (grad_i i x -
            finiteSumGrad N grad_i x)).lambdaMax =
            ‖∑ i ∈ s, (grad_i i x - finiteSumGrad N grad_i x)‖ := by
        rw [sum_hermitDilation s (fun i ↦ grad_i i x - finiteSumGrad N grad_i x),
          EuclideanSpace.lambdaMax_hermitDilation]
      rw [not_le, hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        one_div, inv_mul_eq_div, lt_div_iff₀' hm_pos_r] at hnot
      rw [hlam_eq]
      exact hnot.le
  · have hprob1 :
        P.real {ω | ‖subsampledGrad N grad_i (N_g ω) x - finiteSumGrad N grad_i x‖ ≤ γ_g} = 1 := by
      refine uniformOn_powersetCard_prob_eq_one hmN hNg
        (fun s ↦ ‖subsampledGrad N grad_i s x - finiteSumGrad N grad_i x‖ ≤ γ_g) fun s hs ↦ ?_
      have huniv : s = Finset.univ :=
        Finset.eq_univ_of_card s (by simpa [hm_eq_N] using (Finset.mem_powersetCard.mp hs).2)
      rw [huniv, fullBatch_subsampledGrad_eq, sub_self, norm_zero]
      exact hγ.le
    linarith

/-- **Operator-Bernstein without-replacement Hessian concentration** (`main.tex` line 924,
eq. (39) `\label{nhk}`): if `N_H` is drawn uniformly without replacement of size `m` from
`{1, ..., N}` with `n > 0` and `m ≥ hessSampleSizeBound N n κ_fH C η δ_H`, then
`‖subsampledHess N hess_i N_H x - finiteSumHess N hess_i x‖ ≤ C * η` holds with probability at
least `1 - δ_H`. -/
theorem subsampledHess_withoutReplacement_prob_ge
    (N m n : ℕ) (hmN : m ≤ N) (hN : 0 < N) (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {N_H : Ω → Finset (Fin N)}
    (hNH : ProbabilityTheory.HasLaw N_H
      (ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    {hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {κ_fH C η δ_H : ℝ}
    (hκ : 0 ≤ κ_fH) (hC : 0 < C) (hη : 0 < η) (hδ0 : 0 < δ_H) (hδ1 : δ_H < 1)
    (hsymm : ∀ i : Fin N, (hess_i i x).IsSymm)
    (hbound : ∀ i : Fin N, ‖hess_i i x‖ ≤ κ_fH)
    (hsample : hessSampleSizeBound N n κ_fH C η δ_H ≤ (m : ℝ)) :
    1 - δ_H ≤
      P.real {ω | ‖subsampledHess N hess_i (N_H ω) x - finiteSumHess N hess_i x‖ ≤ C * η} := by
  have hCη : 0 < C * η := mul_pos hC hη
  rcases hmN.lt_or_eq with hm_lt_N | hm_eq_N
  · rcases hκ.eq_or_lt with rfl | hκ_pos
    · have hzero : ∀ i : Fin N, hess_i i x = 0 := fun i ↦ norm_le_zero_iff.mp (hbound i)
      have huniv_ev : {ω | ‖subsampledHess N hess_i (N_H ω) x - finiteSumHess N hess_i x‖ ≤ C * η} =
          Set.univ := by
        ext ω
        simp [subsampledHess_apply, finiteSumHess_apply, hzero, hCη.le]
      rw [huniv_ev, probReal_univ]
      linarith
    · have hL_pos : 0 < Real.log ((2 * n : ℝ) / δ_H) := by
        refine Real.log_pos ?_
        rw [one_lt_div hδ0]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        linarith
      have hB : (4 * κ_fH / (C * η)) * (κ_fH / (C * η) + 1 / 3) * Real.log ((2 * n : ℝ) / δ_H) ≤
          (m : ℝ) := by
        have hlt : (m : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hm_lt_N
        rcases le_or_gt (N : ℝ)
            ((4 * κ_fH / (C * η)) * (κ_fH / (C * η) + 1 / 3) * Real.log ((2 * n : ℝ) / δ_H)) with
          hNB | hBN
        · rw [hessSampleSizeBound_def, min_eq_left hNB] at hsample
          linarith
        · rwa [hessSampleSizeBound_def, min_eq_right hBN.le] at hsample
      have hm_pos_r : (0 : ℝ) < (m : ℝ) :=
        lt_of_lt_of_le (by positivity) hB
      have hprob_bad := subsampledHess_tail_prob_le hmN hN hn hNH hκ_pos hC hη hδ0 hδ1
        hsymm hbound hB
      refine uniformOn_powersetCard_prob_ge_of_compl hmN hNH
        (fun s ↦ ‖subsampledHess N hess_i s x - finiteSumHess N hess_i x‖ ≤ C * η)
        (fun s ↦ (m : ℝ) * (C * η) ≤ ‖∑ i ∈ s, (hess_i i x - finiteSumHess N hess_i x)‖)
        (fun s hs hnot ↦ ?_) hprob_bad
      have hcard_s : s.card = m := (Finset.mem_powersetCard.mp hs).2
      have hdiff_eq : subsampledHess N hess_i s x - finiteSumHess N hess_i x =
          (1 / (m : ℝ)) • ∑ i ∈ s, (hess_i i x - finiteSumHess N hess_i x) := by
        rw [subsampledHess_apply, hcard_s, Finset.sum_sub_distrib, smul_sub, Finset.sum_const,
          hcard_s, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ hm_pos_r.ne',
          one_smul]
      rw [not_le, hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        one_div, inv_mul_eq_div, lt_div_iff₀' hm_pos_r] at hnot
      exact hnot.le
  · have hprob1 :
        P.real {ω | ‖subsampledHess N hess_i (N_H ω) x - finiteSumHess N hess_i x‖ ≤ C * η} =
          1 := by
      refine uniformOn_powersetCard_prob_eq_one hmN hNH
        (fun s ↦ ‖subsampledHess N hess_i s x - finiteSumHess N hess_i x‖ ≤ C * η) fun s hs ↦ ?_
      have huniv : s = Finset.univ :=
        Finset.eq_univ_of_card s (by simpa [hm_eq_N] using (Finset.mem_powersetCard.mp hs).2)
      rw [huniv, fullBatch_subsampledHess_eq, sub_self, norm_zero]
      exact hCη.le
    linarith

/-- **Gradient accuracy bridge** (eq. (38) `\label{ngk}` + Algorithm 5.1 Step 2.2):
if `N_g` is drawn uniformly without replacement of size `m` from `{1, ..., N}` with
`m ≥ gradSampleSizeBound N n κ_fg γ_g δ_g`, and the inner-loop stopping condition
`γ_g ≤ t * η * ‖subsampledGrad N grad_i s x‖` holds whenever
`‖subsampledGrad N grad_i s x - finiteSumGrad N grad_i x‖ ≤ γ_g` for `s` of cardinality `m`,
then `IsTrueGradientStep (finiteSumGrad N grad_i) x (subsampledGrad N grad_i (N_g ω) x) t η`
holds with probability at least `1 - δ_g`. -/
theorem subsampledGrad_withoutReplacement_isTrueGradientStep_prob_ge
    (N m n : ℕ) (hmN : m ≤ N) (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {N_g : Ω → Finset (Fin N)}
    (hNg : ProbabilityTheory.HasLaw N_g
      (ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    {grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {κ_fg γ_g t η δ_g : ℝ}
    (hκ : 0 ≤ κ_fg) (hγ : 0 < γ_g) (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hbound : ∀ i : Fin N, ‖grad_i i x‖ ≤ κ_fg)
    (hsample : gradSampleSizeBound N n κ_fg γ_g δ_g ≤ (m : ℝ))
    (hstop : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      ‖subsampledGrad N grad_i s x - finiteSumGrad N grad_i x‖ ≤ γ_g →
      γ_g ≤ t * η * ‖subsampledGrad N grad_i s x‖) :
    1 - δ_g ≤
      P.real {ω | IsTrueGradientStep (finiteSumGrad N grad_i) x
        (subsampledGrad N grad_i (N_g ω) x) t η} := by
  refine (subsampledGrad_withoutReplacement_prob_ge N m n hmN hN hNg hκ hγ hδ0 hδ1
    hbound hsample).trans ?_
  refine uniformOn_powersetCard_prob_mono hmN hNg
    (fun s ↦ ‖subsampledGrad N grad_i s x - finiteSumGrad N grad_i x‖ ≤ γ_g)
    (fun s ↦ IsTrueGradientStep (finiteSumGrad N grad_i) x (subsampledGrad N grad_i s x) t η)
    fun s hs hconc ↦ ?_
  exact isTrueGradientStep_def.mpr (hconc.trans (hstop s hs hconc))

/-- Under **Assumption 2.2** on the component functions `f_i`, the finite-sum objective
`finiteSumObjective N f_i` is smooth and strongly convex with gradient `finiteSumGrad N grad_i`,
and its gradient accuracy event
`IsTrueGradientStep (gradient (finiteSumObjective N f_i)) x (subsampledGrad N grad_i (N_g ω) x) t η`
holds with probability at least `1 - δ_g`. -/
theorem finiteSum_subsampledGrad_isTrueGradientStep_prob_ge
    (N m n : ℕ) (hmN : m ≤ N) (hN : 0 < N)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {N_g : Ω → Finset (Fin N)}
    (hNg : ProbabilityTheory.HasLaw N_g
      (ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    {f_i : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {grad_i : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {lam1 lamN : ℝ}
    (hf : ∀ i : Fin N, SmoothStronglyConvexObjective (f_i i) (grad_i i) (hess_i i) lam1 lamN)
    {x : EuclideanSpace ℝ (Fin n)} {κ_fg γ_g t η δ_g : ℝ}
    (hκ : 0 ≤ κ_fg) (hγ : 0 < γ_g) (hδ0 : 0 < δ_g) (hδ1 : δ_g < 1)
    (hbound : ∀ i : Fin N, ‖grad_i i x‖ ≤ κ_fg)
    (hsample : gradSampleSizeBound N n κ_fg γ_g δ_g ≤ (m : ℝ))
    (hstop : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard m,
      ‖subsampledGrad N grad_i s x - finiteSumGrad N grad_i x‖ ≤ γ_g →
      γ_g ≤ t * η * ‖subsampledGrad N grad_i s x‖) :
    SmoothStronglyConvexObjective
      (finiteSumObjective N f_i) (finiteSumGrad N grad_i) (finiteSumHess N hess_i) lam1 lamN ∧
    1 - δ_g ≤
      P.real {ω | IsTrueGradientStep (gradient (finiteSumObjective N f_i)) x
        (subsampledGrad N grad_i (N_g ω) x) t η} := by
  have hf_sum := finiteSumObjective_smoothStronglyConvex hN hf
  refine ⟨hf_sum, ?_⟩
  rw [hf_sum.gradient_eq]
  exact subsampledGrad_withoutReplacement_isTrueGradientStep_prob_ge
    N m n hmN hN hNg hκ hγ hδ0 hδ1 hbound hsample hstop

/-- **Operator-norm bridge to Lemma 4.6** (`\label{convloc2}`, eq. (39) `\label{nhk}`):
under the hypotheses of `subsampledHess_withoutReplacement_prob_ge`, the continuous linear map
operator-norm bound `‖(H_k - hess x).toEuclideanLin.toContinuousLinearMap‖ ≤ C * η` holds with
probability at least `1 - δ_H`. -/
theorem subsampledHess_withoutReplacement_toEuclideanCLM_prob_ge
    (N m n : ℕ) (hmN : m ≤ N) (hN : 0 < N) (hn : 0 < n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace (Finset (Fin N))] [MeasurableSingletonClass (Finset (Fin N))]
    {N_H : Ω → Finset (Fin N)}
    (hNH : ProbabilityTheory.HasLaw N_H
      (ProbabilityTheory.uniformOn
        ((Finset.univ : Finset (Fin N)).powersetCard m : Set (Finset (Fin N)))) P)
    {hess_i : Fin N → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {κ_fH C η δ_H : ℝ}
    (hκ : 0 ≤ κ_fH) (hC : 0 < C) (hη : 0 < η) (hδ0 : 0 < δ_H) (hδ1 : δ_H < 1)
    (hsymm : ∀ i : Fin N, (hess_i i x).IsSymm)
    (hbound : ∀ i : Fin N, ‖hess_i i x‖ ≤ κ_fH)
    (hsample : hessSampleSizeBound N n κ_fH C η δ_H ≤ (m : ℝ)) :
    1 - δ_H ≤
      P.real {ω | ‖(subsampledHess N hess_i (N_H ω) x -
        finiteSumHess N hess_i x).toEuclideanLin.toContinuousLinearMap‖ ≤ C * η} := by
  have hset :
      {ω | ‖(subsampledHess N hess_i (N_H ω) x -
        finiteSumHess N hess_i x).toEuclideanLin.toContinuousLinearMap‖ ≤ C * η} =
      {ω | ‖subsampledHess N hess_i (N_H ω) x - finiteSumHess N hess_i x‖ ≤ C * η} := by
    ext ω
    simp only [Set.mem_ofPred_eq, norm_toEuclideanLin_clm]
  rw [hset]
  exact subsampledHess_withoutReplacement_prob_ge N m n hmN hN hn hNH hκ hC hη hδ0 hδ1
    hsymm hbound hsample

/-- Non-vacuity witness on `Fin 2` (`N = 2`, proper subsample size `m = 1 < 2`, `n = 2`)
jointly inhabiting the hypotheses and high-probability conclusions of
`subsampledGrad_withoutReplacement_prob_ge` and `subsampledHess_withoutReplacement_prob_ge`. -/
theorem subsamplingConcentration_witness_fin_two :
    ∃ (P : Measure (Finset (Fin 2)))
      (grad_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hess_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure P ∧
      ProbabilityTheory.HasLaw (id : Finset (Fin 2) → Finset (Fin 2))
        (ProbabilityTheory.uniformOn
          ((Finset.univ : Finset (Fin 2)).powersetCard 1 : Set (Finset (Fin 2)))) P ∧
      grad_i 0 x ≠ grad_i 1 x ∧
      (∀ i : Fin 2, ‖grad_i i x‖ ≤ 1) ∧
      (∀ i : Fin 2, (hess_i i x).IsSymm) ∧
      (∀ i : Fin 2, ‖hess_i i x‖ ≤ 1) ∧
      gradSampleSizeBound 2 2 1 6 (1 / 2) ≤ (1 : ℝ) ∧
      hessSampleSizeBound 2 2 1 1 6 (1 / 2) ≤ (1 : ℝ) ∧
      1 - (1 / 2 : ℝ) ≤
        P.real {ω | ‖subsampledGrad 2 grad_i ω x - finiteSumGrad 2 grad_i x‖ ≤ 6} ∧
      1 - (1 / 2 : ℝ) ≤
        P.real {ω | ‖subsampledHess 2 hess_i ω x - finiteSumHess 2 hess_i x‖ ≤ 1 * 6} := by
  let S₁ : Finset (Finset (Fin 2)) := (Finset.univ : Finset (Fin 2)).powersetCard 1
  let P : Measure (Finset (Fin 2)) := ProbabilityTheory.uniformOn (S₁ : Set (Finset (Fin 2)))
  have hS₁_ne : (S₁ : Set (Finset (Fin 2))).Nonempty := by
    exact_mod_cast Finset.powersetCard_nonempty.mpr
      (by decide : 1 ≤ (Finset.univ : Finset (Fin 2)).card)
  have hP_prob : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn S₁.finite_toSet hS₁_ne
  have hlaw : ProbabilityTheory.HasLaw (id : Finset (Fin 2) → Finset (Fin 2)) P P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let grad_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i _ ↦
    if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![-1, 0]
  let hess_i : Fin 2 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i _ ↦
    if i = 0 then Matrix.diagonal ![1, 0] else Matrix.diagonal ![0, 1]
  let x : EuclideanSpace ℝ (Fin 2) := 0
  have hgrad_ne : grad_i 0 x ≠ grad_i 1 x := by
    intro h
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp only [grad_i, ↓reduceIte, one_ne_zero, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hgrad_bdd : ∀ i : Fin 2, ‖grad_i i x‖ ≤ 1 := by
    intro i
    fin_cases i
    · have hnorm : ‖(WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two]
      simp [grad_i, hnorm]
    · have hnorm : ‖(WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two]
      simp [grad_i, hnorm]
  have hhess_symm : ∀ i : Fin 2, (hess_i i x).IsSymm := by
    intro i
    fin_cases i <;> simp [hess_i, Matrix.isSymm_diagonal]
  have hhess_bdd : ∀ i : Fin 2, ‖hess_i i x‖ ≤ 1 := by
    intro i
    fin_cases i
    · change ‖Matrix.diagonal (![1, 0] : Fin 2 → ℝ)‖ ≤ 1
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      fin_cases j <;> simp
    · change ‖Matrix.diagonal (![0, 1] : Fin 2 → ℝ)‖ ≤ 1
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
      intro j
      fin_cases j <;> simp
  have hexp3 : (8 : ℝ) < Real.exp 3 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h2 (by norm_num) (by decide)
      _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hlog6 : Real.log ((2 + 1 : ℝ) / (1 / 2)) ≤ 3 := by
    have hlt : Real.log ((2 + 1 : ℝ) / (1 / 2)) < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith
    exact hlt.le
  have hlog8 : Real.log ((2 * 2 : ℝ) / (1 / 2)) ≤ 3 := by
    have hlt : Real.log ((2 * 2 : ℝ) / (1 / 2)) < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith
    exact hlt.le
  have hsample_g : gradSampleSizeBound 2 2 1 6 (1 / 2) ≤ (1 : ℝ) := by
    refine (min_le_right _ _).trans ?_
    calc (4 * (1 : ℝ) / 6) * (1 / 6 + 1 / 3) * Real.log ((2 + 1 : ℝ) / (1 / 2))
        ≤ (4 * (1 : ℝ) / 6) * (1 / 6 + 1 / 3) * 3 :=
          mul_le_mul_of_nonneg_left hlog6 (by norm_num)
      _ = 1 := by norm_num
  have hsample_H : hessSampleSizeBound 2 2 1 1 6 (1 / 2) ≤ (1 : ℝ) := by
    refine (min_le_right _ _).trans ?_
    calc (4 * (1 : ℝ) / (1 * 6)) * (1 / (1 * 6) + 1 / 3) * Real.log ((2 * 2 : ℝ) / (1 / 2))
        ≤ (4 * (1 : ℝ) / (1 * 6)) * (1 / (1 * 6) + 1 / 3) * 3 :=
          mul_le_mul_of_nonneg_left hlog8 (by norm_num)
      _ = 1 := by norm_num
  have hprob_g := subsampledGrad_withoutReplacement_prob_ge 2 1 2 (by decide) (by decide)
    hlaw (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 6)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hgrad_bdd (by simpa using hsample_g)
  have hprob_H :=
    subsampledHess_withoutReplacement_prob_ge 2 1 2 (by decide) (by decide) (by decide)
    hlaw (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 6)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    hhess_symm hhess_bdd (by simpa using hsample_H)
  exact ⟨P, grad_i, hess_i, x, hP_prob, hlaw, hgrad_ne, hgrad_bdd, hhess_symm, hhess_bdd,
    hsample_g, hsample_H, hprob_g, hprob_H⟩

private lemma diagonal_fin_two_loewner_le {a b : ℝ}
    (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    HasLoewnerBounds (Matrix.diagonal (![a, b] : Fin 2 → ℝ)) 1 3 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  refine hasLoewnerBounds_def.mpr ⟨Matrix.isSymm_diagonal _, ?_, ?_⟩
  · have hsub : H - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal ![a - 1, b - 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    rw [hsub]
    exact Matrix.PosSemidef.diagonal
      (Fin.forall_fin_two.mpr ⟨sub_nonneg.mpr ha1, sub_nonneg.mpr hb1⟩)
  · have hsub : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - H =
        Matrix.diagonal ![3 - a, 3 - b] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    rw [hsub]
    exact Matrix.PosSemidef.diagonal
      (Fin.forall_fin_two.mpr ⟨sub_nonneg.mpr ha3, sub_nonneg.mpr hb3⟩)

private lemma quad_linear_smoothStronglyConvex {a b c d : ℝ}
    (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) :
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    SmoothStronglyConvexObjective
      (fun x ↦ (1 / 2) * (a * p0 x ^ 2 + b * p1 x ^ 2) + c * p0 x + d * p1 x)
      (fun x ↦ WithLp.toLp 2 ![a * p0 x + c, b * p1 x + d])
      (fun _ ↦ Matrix.diagonal ![a, b]) 1 3 := by
  intro p0 p1
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  have hgrad_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2 ![a * p0 x + c, b * p1 x + d]) =
      fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) H x + WithLp.toLp 2 ![c, d] := by
    ext x i
    fin_cases i <;>
      simp [p0, p1, H, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanLin, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  refine ⟨by fun_prop, ?_, ?_, fun _ ↦ diagonal_fin_two_loewner_le ha1 ha3 hb1 hb3,
    by norm_num, by norm_num⟩
  · intro x
    rw [hasGradientAt_iff_hasFDerivAt]
    have h0 := p0.hasFDerivAt (x := x)
    have h1 := p1.hasFDerivAt (x := x)
    convert ((((h0.pow 2).const_mul a).add ((h1.pow 2).const_mul b)).const_mul (1 / 2)
      |>.add (h0.const_mul c)).add (h1.const_mul d) using 1
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply, smul_eq_mul]
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
    simp [p0, p1, Fin.sum_univ_two, dotProduct]
    ring
  · intro x
    rw [hgrad_eq]
    exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) H).hasFDerivAt (x := x)).add_const
      (WithLp.toLp 2 ![c, d])

private lemma norm_toLp_fin_two (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

/-- Concrete, non-degenerate joint non-vacuity witness on `N = 44`, proper subsample size
`m = 22 < 44`, `n = 2` jointly inhabiting `finiteSum_subsampledGrad_isTrueGradientStep_prob_ge`
and `subsampledHess_withoutReplacement_toEuclideanCLM_prob_ge`, with distinct strongly convex
components (`lam1 = 1 < lamN = 3`), nontrivial `hstop` stopping hypothesis, and strict
concentration probability `< 1`. -/
theorem finiteSum_subsampling_bridges_witness :
    ∃ (P : Measure (Finset (Fin 44)))
      (f_i : Fin 44 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_i : Fin 44 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (hess_i : Fin 44 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure P ∧
      ProbabilityTheory.HasLaw (id : Finset (Fin 44) → Finset (Fin 44))
        (ProbabilityTheory.uniformOn
          ((Finset.univ : Finset (Fin 44)).powersetCard 22 : Set (Finset (Fin 44)))) P ∧
      f_i ⟨0, by decide⟩ ≠ f_i ⟨22, by decide⟩ ∧
      (∀ i : Fin 44, SmoothStronglyConvexObjective (f_i i) (grad_i i) (hess_i i) 1 3) ∧
      (∀ i : Fin 44, ‖grad_i i 0‖ ≤ 14) ∧
      (∀ i : Fin 44, (hess_i i 0).IsSymm ∧ ‖hess_i i 0‖ ≤ 3) ∧
      gradSampleSizeBound 44 2 14 (19 / 2) (3 / 4) ≤ (22 : ℝ) ∧
      hessSampleSizeBound 44 2 3 (16 / 3) (3 / 4) (3 / 4) ≤ (22 : ℝ) ∧
      (∀ s ∈ (Finset.univ : Finset (Fin 44)).powersetCard 22,
        ‖subsampledGrad 44 grad_i s 0 - finiteSumGrad 44 grad_i 0‖ ≤ 19 / 2 →
        19 / 2 ≤ 2 * (3 / 4) * ‖subsampledGrad 44 grad_i s 0‖) ∧
      P.real {ω | ‖subsampledGrad 44 grad_i ω 0 - finiteSumGrad 44 grad_i 0‖ ≤ 19 / 2} < 1 ∧
      SmoothStronglyConvexObjective
        (finiteSumObjective 44 f_i) (finiteSumGrad 44 grad_i) (finiteSumHess 44 hess_i) 1 3 ∧
      1 - (3 / 4 : ℝ) ≤
        P.real {ω | IsTrueGradientStep (gradient (finiteSumObjective 44 f_i)) 0
          (subsampledGrad 44 grad_i ω 0) 2 (3 / 4)} ∧
      1 - (3 / 4 : ℝ) ≤
        P.real {ω | ‖(subsampledHess 44 hess_i ω 0 -
          finiteSumHess 44 hess_i 0).toEuclideanLin.toContinuousLinearMap‖ ≤
          (16 / 3) * (3 / 4)} := by
  let S₂₂ : Finset (Finset (Fin 44)) := (Finset.univ : Finset (Fin 44)).powersetCard 22
  let P : Measure (Finset (Fin 44)) := ProbabilityTheory.uniformOn (S₂₂ : Set (Finset (Fin 44)))
  have hS₂₂_card_pos : 0 < S₂₂.card :=
    Finset.card_pos.mpr (Finset.powersetCard_nonempty.mpr (by simp))
  have hS₂₂_ne : (S₂₂ : Set (Finset (Fin 44))).Nonempty := by
    exact_mod_cast Finset.powersetCard_nonempty.mpr (by simp)
  have hP_prob : IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn S₂₂.finite_toSet hS₂₂_ne
  have hlaw : ProbabilityTheory.HasLaw (id : Finset (Fin 44) → Finset (Fin 44)) P P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let f_i : Fin 44 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    if i.1 < 22 then (1 / 2) * (p0 x ^ 2 + 2 * p1 x ^ 2) + 9 * p0 x + 10 * p1 x
    else (1 / 2) * (2 * p0 x ^ 2 + 3 * p1 x ^ 2) + 9 * p0 x - 10 * p1 x
  let grad_i : Fin 44 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
    if i.1 < 22 then WithLp.toLp 2 ![p0 x + 9, 2 * p1 x + 10]
    else WithLp.toLp 2 ![2 * p0 x + 9, 3 * p1 x - 10]
  let hess_i : Fin 44 → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun i _ ↦
    if i.1 < 22 then Matrix.diagonal ![1, 2] else Matrix.diagonal ![2, 3]
  have hf_ne : f_i ⟨0, by decide⟩ ≠ f_i ⟨22, by decide⟩ := by
    intro h
    have hv := congr_fun h (WithLp.toLp 2 ![0, 1])
    simp [f_i, p0, p1] at hv
    norm_num at hv
  have hf : ∀ i : Fin 44, SmoothStronglyConvexObjective (f_i i) (grad_i i) (hess_i i) 1 3 := by
    intro i
    by_cases hi : i.1 < 22
    · have hbase := quad_linear_smoothStronglyConvex (a := 1) (b := 2) (c := 9) (d := 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      convert hbase using 1
      · ext x; simp [f_i, hi, p0, p1]
      · ext x j; fin_cases j <;> simp [grad_i, hi, p0, p1]
      · ext x; simp [hess_i, hi]
    · have hbase := quad_linear_smoothStronglyConvex (a := 2) (b := 3) (c := 9) (d := -10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      convert hbase using 1
      · ext x; simp [f_i, hi, p0, p1]; ring
      · ext x j; fin_cases j <;> simp [grad_i, hi, p0, p1, sub_eq_add_neg]
      · ext x; simp [hess_i, hi]
  have hgrad_eval (i : Fin 44) :
      grad_i i 0 = if i.1 < 22 then WithLp.toLp 2 ![9, 10] else WithLp.toLp 2 ![9, -10] := by
    by_cases hi : i.1 < 22 <;> simp [grad_i, hi, p0, p1]
  have hgrad_bdd : ∀ i : Fin 44, ‖grad_i i 0‖ ≤ 14 := by
    intro i
    rw [hgrad_eval i]
    by_cases hi : i.1 < 22
    · simp only [hi, ↓reduceIte, norm_toLp_fin_two]
      exact (Real.sqrt_le_sqrt (by norm_num : (9 : ℝ) ^ 2 + 10 ^ 2 ≤ 14 ^ 2)).trans
        (by rw [Real.sqrt_sq (by norm_num)])
    · simp only [hi, ↓reduceIte, norm_toLp_fin_two]
      exact (Real.sqrt_le_sqrt (by norm_num : (9 : ℝ) ^ 2 + (-10) ^ 2 ≤ 14 ^ 2)).trans
        (by rw [Real.sqrt_sq (by norm_num)])
  have hhess_symm_bdd : ∀ i : Fin 44, (hess_i i 0).IsSymm ∧ ‖hess_i i 0‖ ≤ 3 := by
    intro i
    by_cases hi : i.1 < 22
    · have hEq : hess_i i 0 = Matrix.diagonal (![1, 2] : Fin 2 → ℝ) := by simp [hess_i, hi]
      rw [hEq]
      refine ⟨Matrix.isSymm_diagonal _, ?_⟩
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; (fin_cases j <;> simp); norm_num
    · have hEq : hess_i i 0 = Matrix.diagonal (![2, 3] : Fin 2 → ℝ) := by simp [hess_i, hi]
      rw [hEq]
      refine ⟨Matrix.isSymm_diagonal _, ?_⟩
      rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro j; (fin_cases j <;> simp); norm_num
  have h2_lt_exp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hlog4 : Real.log ((2 + 1 : ℝ) / (3 / 4)) ≤ 2 := by
    have hlt : Real.log ((2 + 1 : ℝ) / (3 / 4)) < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h4 : (4 : ℝ) < Real.exp 2 := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ h2_lt_exp1 (by norm_num) (by decide)
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    exact hlt.le
  have hlog16_3 : Real.log ((2 * 2 : ℝ) / (3 / 4)) ≤ 3 := by
    have hlt : Real.log ((2 * 2 : ℝ) / (3 / 4)) < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h8 : (8 : ℝ) < Real.exp 3 := by
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ < (Real.exp 1) ^ 3 := pow_lt_pow_left₀ h2_lt_exp1 (by norm_num) (by decide)
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      linarith
    exact hlt.le
  have hsample_g : gradSampleSizeBound 44 2 14 (19 / 2) (3 / 4) ≤ (22 : ℝ) := by
    refine (min_le_right _ _).trans ?_
    calc (4 * (14 : ℝ) / (19 / 2)) * (14 / (19 / 2) + 1 / 3) *
          Real.log ((2 + 1 : ℝ) / (3 / 4))
        ≤ (4 * (14 : ℝ) / (19 / 2)) * (14 / (19 / 2) + 1 / 3) * 2 :=
          mul_le_mul_of_nonneg_left hlog4 (by norm_num)
      _ ≤ 22 := by norm_num
  have hsample_H : hessSampleSizeBound 44 2 3 (16 / 3) (3 / 4) (3 / 4) ≤ (22 : ℝ) := by
    refine (min_le_right _ _).trans ?_
    calc (4 * (3 : ℝ) / ((16 / 3) * (3 / 4))) * (3 / ((16 / 3) * (3 / 4)) + 1 / 3) *
          Real.log ((2 * 2 : ℝ) / (3 / 4))
        ≤ (4 * (3 : ℝ) / ((16 / 3) * (3 / 4))) * (3 / ((16 / 3) * (3 / 4)) + 1 / 3) * 3 :=
          mul_le_mul_of_nonneg_left hlog16_3 (by norm_num)
      _ ≤ 22 := by norm_num
  have hgrad0_coord : ∀ i : Fin 44, (grad_i i 0).ofLp 0 = 9 := by
    intro i
    by_cases hi : i.1 < 22 <;> simp [grad_i, hi, p0]
  have hsum_coord0 (s : Finset (Fin 44)) :
      (∑ i ∈ s, grad_i i 0).ofLp 0 = ∑ i ∈ s, (grad_i i 0).ofLp 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hstop : ∀ s ∈ S₂₂,
      ‖subsampledGrad 44 grad_i s 0 - finiteSumGrad 44 grad_i 0‖ ≤ 19 / 2 →
      19 / 2 ≤ 2 * (3 / 4) * ‖subsampledGrad 44 grad_i s 0‖ := by
    intro s hs _
    have hcard : s.card = 22 := (Finset.mem_powersetCard.mp hs).2
    have hcoord : (subsampledGrad 44 grad_i s 0).ofLp 0 = 9 := by
      rw [subsampledGrad_apply, PiLp.smul_apply, smul_eq_mul, hsum_coord0]
      simp_rw [hgrad0_coord]
      simp [hcard]
    have hge9 : (9 : ℝ) ≤ ‖subsampledGrad 44 grad_i s 0‖ := by
      have hle := PiLp.norm_apply_le (subsampledGrad 44 grad_i s 0) 0
      rw [hcoord, Real.norm_of_nonneg (by norm_num)] at hle
      exact hle
    linarith
  have hprob_lt_one :
      P.real {ω | ‖subsampledGrad 44 grad_i ω 0 - finiteSumGrad 44 grad_i 0‖ ≤ 19 / 2} < 1 := by
    let s₀ : Finset (Fin 44) := Finset.univ.filter (fun i : Fin 44 ↦ i.1 < 22)
    let s₁ : Finset (Fin 44) := Finset.univ.filter (fun i : Fin 44 ↦ ¬ i.1 < 22)
    have hs₀_card : s₀.card = 22 := by
      rw [← Finset.card_fin 22]
      refine Finset.card_bij
        (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin 22))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun x : Fin 22 ↦ x.1) h))
        (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
    have hs₁_card : s₁.card = 22 := by
      rw [← Finset.card_fin 22]
      refine Finset.card_bij
        (fun i hi ↦ (⟨i.1 - 22, by have := i.2; have := (Finset.mem_filter.mp hi).2; omega⟩ :
          Fin 22))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun a ha b hb h ↦ by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hv := congrArg (fun x : Fin 22 ↦ x.1) h
          exact Fin.ext (by dsimp at hv; omega))
        (fun j _ ↦ ⟨⟨j.1 + 22, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          Fin.ext (by dsimp; omega)⟩)
    have hs₀_mem : s₀ ∈ S₂₂ := Finset.mem_powersetCard_univ.mpr hs₀_card
    have hsum_s₀ : ∑ i ∈ s₀, grad_i i 0 = (22 : ℝ) • WithLp.toLp 2 ![9, 10] := by
      have hcongr : ∑ i ∈ s₀, grad_i i 0 = ∑ _i ∈ s₀, WithLp.toLp 2 ![9, 10] :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi' : i.1 < 22 := (Finset.mem_filter.mp hi).2
          simp only [hgrad_eval i, hi', ↓reduceIte]
      rw [hcongr, Finset.sum_const, hs₀_card, ← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    have hsum_s₁ : ∑ i ∈ s₁, grad_i i 0 = (22 : ℝ) • WithLp.toLp 2 ![9, -10] := by
      have hcongr : ∑ i ∈ s₁, grad_i i 0 = ∑ _i ∈ s₁, WithLp.toLp 2 ![9, -10] :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi' : ¬ i.1 < 22 := (Finset.mem_filter.mp hi).2
          simp only [hgrad_eval i, hi', ↓reduceIte]
      rw [hcongr, Finset.sum_const, hs₁_card, ← Nat.cast_smul_eq_nsmul ℝ]
      norm_num
    have hsub_s₀ : subsampledGrad 44 grad_i s₀ 0 = WithLp.toLp 2 ![9, 10] := by
      rw [subsampledGrad_apply, hs₀_card, hsum_s₀, smul_smul]
      norm_num
    have hfull : finiteSumGrad 44 grad_i 0 = WithLp.toLp 2 ![9, 0] := by
      rw [finiteSumGrad_apply,
        ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin 44))
          (fun i ↦ i.1 < 22) (fun i ↦ grad_i i 0)]
      change (1 / (44 : ℝ)) • (∑ i ∈ s₀, grad_i i 0 + ∑ i ∈ s₁, grad_i i 0) = _
      rw [hsum_s₀, hsum_s₁]
      apply WithLp.ofLp_injective 2
      ext j
      (fin_cases j <;> simp); norm_num
    have hs₀_fail : ¬ ‖subsampledGrad 44 grad_i s₀ 0 - finiteSumGrad 44 grad_i 0‖ ≤ 19 / 2 := by
      rw [hsub_s₀, hfull]
      have hdiff : (WithLp.toLp 2 ![9, 10] - WithLp.toLp 2 ![9, 0] :
          EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![0, 10] := by
        apply WithLp.ofLp_injective 2
        ext j
        fin_cases j <;> simp
      have hnorm10 : ‖(WithLp.toLp 2 ![0, 10] : EuclideanSpace ℝ (Fin 2))‖ = 10 := by
        rw [norm_toLp_fin_two, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)]
      rw [hdiff, hnorm10]
      linarith
    let E : Set (Finset (Fin 44)) :=
      {ω | ‖subsampledGrad 44 grad_i ω 0 - finiteSumGrad 44 grad_i 0‖ ≤ 19 / 2}
    have hE_meas : MeasurableSet E := E.toFinite.measurableSet
    have heval : P.real E = ((S₂₂.filter (fun s ↦ s ∈ E)).card : ℝ) / (S₂₂.card : ℝ) := by
      simpa only [Measure.map_id, id_eq] using
        Finset.measureReal_map_uniformOn_finset_apply S₂₂ id hE_meas
    have hssub : S₂₂.filter (fun s ↦ s ∈ E) ⊂ S₂₂ :=
      Finset.ssubset_def.mpr
        ⟨Finset.filter_subset _ _, fun hsub ↦ hs₀_fail (Finset.mem_filter.mp (hsub hs₀_mem)).2⟩
    have hcard_lt : (S₂₂.filter (fun s ↦ s ∈ E)).card < S₂₂.card :=
      Finset.card_lt_card hssub
    rw [heval, div_lt_one (Nat.cast_pos.mpr hS₂₂_card_pos)]
    exact Nat.cast_lt.mpr hcard_lt
  have hgrad_bridge := finiteSum_subsampledGrad_isTrueGradientStep_prob_ge
    44 22 2 (by decide) (by decide) hlaw hf
    (by norm_num : (0 : ℝ) ≤ 14) (by norm_num : (0 : ℝ) < 19 / 2)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    hgrad_bdd hsample_g hstop
  have hhess_bridge := subsampledHess_withoutReplacement_toEuclideanCLM_prob_ge
    44 22 2 (by decide) (by decide) (by decide) hlaw
    (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) < 16 / 3)
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    (fun i ↦ (hhess_symm_bdd i).1) (fun i ↦ (hhess_symm_bdd i).2) hsample_H
  exact ⟨P, f_i, grad_i, hess_i, hP_prob, hlaw, hf_ne, hf, hgrad_bdd, hhess_symm_bdd,
    hsample_g, hsample_H, hstop, hprob_lt_one, hgrad_bridge.1, hgrad_bridge.2, hhess_bridge⟩

end SubsamplingConcentration

end Papers.arxiv_2205_06710
