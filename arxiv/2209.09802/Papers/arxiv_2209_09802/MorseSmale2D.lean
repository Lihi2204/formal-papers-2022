module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Almaraz, Piotr Kalita, José A. Langa,
   Fernando Soler-Toscano, "Structural stability of invasion graphs for Lotka--Volterra
   systems", arXiv:2209.09802, https://arxiv.org/abs/2209.09802. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09802.MorseSmaleAndSymmetric

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.BarbalatSplit
import PaperLib.Analysis.ODE.Compartmental
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Gradient-Like Morse–Smale Property of the 2D Restricted System

Formalizes the full gradient-like Morse–Smale property (`IsGradientMorseSmaleODE`) of the
2-species restricted Lotka–Volterra system `(morseExample2DA, morseExample2DB)` from Appendix A,
Example 34 (`arXiv:2209.09802v6`, `(5)`) under standard Lean axioms.

## Main results
- `admissibleCommunities_and_equilibria_morseExample2D`: exact description of `{∅, {0}, {1},
  {0, 1}}`, their equilibrium vectors, `odeEquilibriumSet f ∩ 𝒜`, finiteness, and hyperbolicity.
- `isOpen_odeUnstableSet_zero_morseExample2D`: openness of `W^u(0)` in `Fin 2 → ℝ` and full
  ambient tangent subspace `⊤` at every point of `W^u(0)`.
- `isGradientMorseSmaleODE_morseExample2D`: full `IsGradientMorseSmaleODE` on the compact global
  attractor via an elementary barrier-and-Lyapunov classification of bounded complete trajectories.

## Source correspondence
- `ecology_v03_03_24_submit_PK.tex` (`arXiv:2209.09802v6`), Section 6 (Appendix A), Example 34,
  `(5)`.
-/

public section
namespace Papers.arxiv_2209_09802
open Filter Function Matrix MeasureTheory Metric NormedSpace Set Topology
open scoped ContDiff NNReal

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-! ### 1. Communities, Equilibria, and Hyperbolicity -/

private lemma morse2D_eq {I : Finset (Fin 2)} {u : Fin 2 → ℝ}
    (hu_nn : u ∈ nonnegCone (Fin 2)) (hu_eq : lvField morseExample2DA morseExample2DB u = 0)
    (hsupp : supportFinset u = I) :
    I ∈ admissibleCommunities morseExample2DA morseExample2DB ∧
      equilibriumOfCommunity morseExample2DA morseExample2DB I = u := by
  have hdet : (principalSubmatrix morseExample2DA I).det ≠ 0 :=
    (appendixC_vlStable_principalSubmatrix isVolterraLyapunovStable_morseExample2DA I).det_ne_zero
  have hu_ext : u = extendByZero I (subvector u I) := by
    ext i; by_cases hi : i ∈ I
    · simp [hi]
    · rw [extendByZero_apply_of_notMem _ hi]; rw [← hsupp, mem_supportFinset_iff] at hi
      exact le_antisymm (not_lt.mp hi) (hu_nn i)
  have hsys : -subvector morseExample2DB I =
      principalSubmatrix morseExample2DA I *ᵥ subvector u I := by
    ext ⟨i, hi⟩
    have h0 := (mul_eq_zero.mp (congrFun hu_eq i)).resolve_left
      (mem_supportFinset_iff.mp (hsupp.symm ▸ hi)).ne'
    have hmv : (principalSubmatrix morseExample2DA I *ᵥ subvector u I) ⟨i, hi⟩ =
        (morseExample2DA *ᵥ u) i := by
      conv_rhs => rw [hu_ext]; rw [mulVec_extendByZero_of_mem morseExample2DA I _ hi]
    rw [hmv, Pi.neg_apply, subvector_apply]; linarith
  refine ⟨mem_admissibleCommunities_iff.mpr (isAdmissibleCommunity_iff.mpr
    ⟨u, hu_nn, hu_eq, hsupp⟩), (hu_ext.trans ?_).symm⟩
  rw [equilibriumOfCommunity_def, ← Matrix.mulVec_neg, hsys, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

private lemma equilibria_morse2D_aux :
    let c := admissibleCommunities morseExample2DA morseExample2DB
    let eq := equilibriumOfCommunity morseExample2DA morseExample2DB
    (∅ ∈ c ∧ eq ∅ = ![0, 0]) ∧ ({0} ∈ c ∧ eq {0} = ![43 / 100, 0]) ∧
    ({1} ∈ c ∧ eq {1} = ![0, 28 / 100]) ∧
    (({0, 1} : Finset (Fin 2)) ∈ c ∧ eq {0, 1} = ![373 / 1579, 651 / 1579]) := by
  have chk : ∀ {I : Finset (Fin 2)} {u : Fin 2 → ℝ}, (∀ i : Fin 2, 0 ≤ u i ∧ (0 < u i ↔ i ∈ I) ∧
      u i * (morseExample2DB i + ∑ j : Fin 2, morseExample2DA i j * u j) = 0) →
      I ∈ admissibleCommunities morseExample2DA morseExample2DB ∧
        equilibriumOfCommunity morseExample2DA morseExample2DB I = u := fun h ↦
    morse2D_eq (fun i ↦ (h i).1)
      (by ext i; simpa [lvField_apply, Matrix.mulVec, dotProduct] using (h i).2.2)
      (by ext i; rw [mem_supportFinset_iff]; exact (h i).2.1)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact chk fun i ↦ by
    fin_cases i <;> norm_num [Fin.sum_univ_two, morseExample2DA_def, morseExample2DB_def]

/-- Exact characterization of the four admissible communities, equilibria, equilibrium locus in
the global attractor, and spectral hyperbolicity for `(morseExample2DA, morseExample2DB)`. -/
theorem admissibleCommunities_and_equilibria_morseExample2D :
    let hA := isVolterraLyapunovStable_morseExample2DA
    let f := lvField morseExample2DA morseExample2DB
    let 𝒜 := Subtype.val '' lvGlobalAttractor morseExample2DA morseExample2DB hA
    admissibleCommunities morseExample2DA morseExample2DB = {∅, {0}, {1}, {0, 1}} ∧
    equilibriumOfCommunity morseExample2DA morseExample2DB ∅ = ![0, 0] ∧
    equilibriumOfCommunity morseExample2DA morseExample2DB {0} = ![43 / 100, 0] ∧
    equilibriumOfCommunity morseExample2DA morseExample2DB {1} = ![0, 28 / 100] ∧
    equilibriumOfCommunity morseExample2DA morseExample2DB {0, 1} = ![373 / 1579, 651 / 1579] ∧
    odeEquilibriumSet f ∩ 𝒜 = (equilibriumOfCommunity morseExample2DA morseExample2DB) ''
      ({∅, {0}, {1}, {0, 1}} : Set (Finset (Fin 2))) ∧
    (odeEquilibriumSet f ∩ 𝒜).Finite ∧
    ∀ u ∈ odeEquilibriumSet f ∩ 𝒜, (fderiv ℝ f u).IsSpectrallyHyperbolic := by
  intro hA f 𝒜; have he := equilibria_morse2D_aux
  have hadm : admissibleCommunities morseExample2DA morseExample2DB = {∅, {0}, {1}, {0, 1}} := by
    have hall : ∀ J : Finset (Fin 2), J = ∅ ∨ J = {0} ∨ J = {1} ∨ J = {0, 1} := by decide
    ext I; rcases hall I with rfl | rfl | rfl | rfl
    exacts [iff_of_true he.1.1 (by decide), iff_of_true he.2.1.1 (by decide),
      iff_of_true he.2.2.1.1 (by decide), iff_of_true he.2.2.2.1 (by decide)]
  have heqSet : odeEquilibriumSet f ∩ 𝒜 =
      (equilibriumOfCommunity morseExample2DA morseExample2DB) ''
        ({∅, {0}, {1}, {0, 1}} : Set (Finset (Fin 2))) := by
    ext u; constructor
    · rintro ⟨hu_eq, ⟨x, _, rfl⟩⟩
      have hw := morse2D_eq x.2 (mem_odeEquilibriumSet_iff.mp hu_eq) rfl
      refine ⟨supportFinset x.1, ?_, hw.2⟩
      have hmem := hw.1; rw [hadm] at hmem; simpa using hmem
    · rintro ⟨I, hI, rfl⟩
      have hIadm : I ∈ admissibleCommunities morseExample2DA morseExample2DB := by
        rw [hadm]; simpa using hI
      have hf0 : lvField morseExample2DA morseExample2DB
          (equilibriumOfCommunity morseExample2DA morseExample2DB I) = 0 :=
        lvField_equilibriumOfCommunity_eq_zero hA morseExample2DB I
      have hnn : equilibriumOfCommunity morseExample2DA morseExample2DB I ∈ nonnegCone (Fin 2) := by
        obtain ⟨v, hv_nn, hv_eq, hv_supp⟩ :=
          isAdmissibleCommunity_iff.mp (mem_admissibleCommunities_iff.mp hIadm)
        rwa [(morse2D_eq hv_nn hv_eq hv_supp).2]
      refine ⟨mem_odeEquilibriumSet_iff.mpr hf0,
        ⟨equilibriumOfCommunity morseExample2DA morseExample2DB I, hnn⟩, ?_, rfl⟩
      refine Dynamics.Semigroup.stationarySet_subset_of_isCompactGlobalAttractor
        (lvGlobalAttractor_isCompactGlobalAttractor hA morseExample2DB) ?_
      rw [Dynamics.Semigroup.mem_stationarySet_iff]; intro t ht
      apply Subtype.ext; rw [coe_lvSemiflow_of_nonneg hA ht]
      exact ((lvSol_eq_of_hasDerivWithinAt hA hnn (δ := fun _ ↦ _) rfl fun s _ ↦
        hf0 ▸ (hasDerivAt_const s _).hasDerivWithinAt) ht).symm
  have hfin : (odeEquilibriumSet f ∩ 𝒜).Finite := by rw [heqSet]; exact (Set.toFinite _).image _
  refine ⟨hadm, he.1.2, he.2.1.2, he.2.2.1.2, he.2.2.2.2, heqSet, hfin, fun u hu ↦ ?_⟩
  rw [heqSet] at hu; obtain ⟨I, hI, rfl⟩ := hu
  have hIadm : I ∈ admissibleCommunities morseExample2DA morseExample2DB := by
    rw [hadm]; simpa using hI
  rw [fderiv_lvField, isSpectrallyHyperbolic_mulVecLin_iff,
    isSpectrallyHyperbolic_equilibrium_iff_invasionRate_ne_zero hA
      (mem_admissibleCommunities_iff.mp hIadm)]
  simp only [mem_insert_iff, mem_singleton_iff] at hI
  rcases hI with rfl | rfl | rfl | rfl <;> intro j hj <;>
    rw [invasionRate_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    simp only [he.1.2, he.2.1.2, he.2.2.1.2, he.2.2.2.2]
  all_goals fin_cases j <;>
    first | (exfalso; revert hj; decide) | norm_num [morseExample2DA_def, morseExample2DB_def]

/-! ### 2. Openness of the Unstable Set `W^u(0)` -/

private noncomputable def negField2D (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  -lvField morseExample2DA morseExample2DB x

private def quadNorm2D (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

private lemma negField2D_coords (x : Fin 2 → ℝ) :
    negField2D x 0 = -x 0 * (43 / 100 - x 0 - 47 / 100 * x 1) ∧
    negField2D x 1 = -x 1 * (28 / 100 + 56 / 100 * x 0 - x 1) := by
  constructor <;>
    (simp only [negField2D, Pi.neg_apply, lvField_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, morseExample2DA_def, morseExample2DB_def, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)

private lemma quadNorm2D_dissip_on_ball {x : Fin 2 → ℝ} (hx : quadNorm2D x < (1 / 8 : ℝ) ^ 2) :
    2 * (x 0 * negField2D x 0 + x 1 * negField2D x 1) ≤ -(16 / 100 : ℝ) * quadNorm2D x := by
  have hsq : x 0 ^ 2 + x 1 ^ 2 < (1 / 8 : ℝ) ^ 2 := hx
  have hx0l : -(1 / 8 : ℝ) ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
  have hx0u : x 0 ≤ 1 / 8 := by nlinarith [sq_nonneg (x 1)]
  have hx1l : -(1 / 8 : ℝ) ≤ x 1 := by nlinarith [sq_nonneg (x 0)]
  have hx1u : x 1 ≤ 1 / 8 := by nlinarith [sq_nonneg (x 0)]
  rw [(negField2D_coords x).1, (negField2D_coords x).2, quadNorm2D]
  have h0 : x 0 ^ 2 * (-43 / 100 + x 0 + 47 / 100 * x 1) ≤ -(8 / 100 : ℝ) * x 0 ^ 2 := by
    nlinarith [sq_nonneg (x 0)]
  have h1 : x 1 ^ 2 * (-28 / 100 - 56 / 100 * x 0 + x 1) ≤ -(8 / 100 : ℝ) * x 1 ^ 2 := by
    nlinarith [sq_nonneg (x 1)]
  linarith

private lemma exists_forward_negField2D_tendsto_zero {x₀ : Fin 2 → ℝ}
    (hx₀ : quadNorm2D x₀ ≤ (1 / 10 : ℝ) ^ 2) :
    ∃ β : ℝ → Fin 2 → ℝ, β 0 = x₀ ∧ (∀ s ∈ Ici (0 : ℝ), HasDerivAt β (negField2D (β s)) s) ∧
      Tendsto β atTop (𝓝 0) := by
  let U : Set (Fin 2 → ℝ) := {x | quadNorm2D x < (1 / 8 : ℝ) ^ 2}
  let K : Set (Fin 2 → ℝ) := {x | quadNorm2D x ≤ (1 / 10 : ℝ) ^ 2}
  have hWc : Continuous quadNorm2D :=
    ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
  have hU : IsOpen U := isOpen_lt hWc continuous_const
  have hKU : K ⊆ U := fun x hx ↦
    (show quadNorm2D x ≤ (1 / 10 : ℝ) ^ 2 from hx).trans_lt (by norm_num)
  have hK : IsCompact K :=
    isCompact_of_isClosed_isBounded (isClosed_le hWc continuous_const)
      ((isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1 / 10)).subset fun x hx ↦ by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro i; rw [Real.norm_eq_abs, abs_le]
        have hle : x 0 ^ 2 + x 1 ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := hx
        rcases fin2_cases i with rfl | rfl
        · constructor <;> nlinarith [sq_nonneg (x 1)]
        · constructor <;> nlinarith [sq_nonneg (x 0)])
  have hv_cd : ContDiffOn ℝ 1 negField2D U :=
    ((contDiff_lvField morseExample2DA morseExample2DB).neg.of_le
      (by exact_mod_cast le_top)).contDiffOn
  have htrap : ∀ (T : ℝ) (γ : ℝ → Fin 2 → ℝ), 0 < T → γ 0 = x₀ →
      (∀ t ∈ Ico 0 T, γ t ∈ U ∧ HasDerivWithinAt γ (negField2D (γ t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, γ t ∈ K := fun T γ _ hγ0 hγ ↦
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt (y := fun t ↦ quadNorm2D (γ t))
      (y' := fun s ↦ 2 * (γ s 0 * negField2D (γ s) 0 + γ s 1 * negField2D (γ s) 1))
      (fun t ht ↦ hWc.continuousAt.comp_continuousWithinAt
        (((hγ t ht).2.continuousWithinAt).mono fun s hs ↦ hs.1))
      (fun s hs ↦ by
        have hds := (hγ s hs).2.mono (Ici_subset_Ici.mpr hs.1)
        have hd0 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
          |>.comp_hasDerivWithinAt s hds).pow 2
        have hd1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
          |>.comp_hasDerivWithinAt s hds).pow 2
        exact (hd0.add hd1).congr_deriv
          (by simp only [Function.comp_def, ContinuousLinearMap.proj_apply]; ring))
      (by simpa [hγ0] using hx₀)
      (fun s hs _ ↦ (quadNorm2D_dissip_on_ball (hγ s hs).1).trans
        (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
  obtain ⟨β, hβ0, hβ_sol, _⟩ := ODE.existsUnique_globalForward_of_compactTrapping hU hv_cd
    (hKU hx₀) hK hKU htrap
  refine ⟨β, hβ0, fun s hs ↦ (hβ_sol s hs).2.2, ?_⟩
  let g : ℝ → ℝ := fun s ↦ quadNorm2D (β s) * Real.exp ((16 / 100 : ℝ) * s)
  have hg_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt g
      ((2 * (β s 0 * negField2D (β s) 0 + β s 1 * negField2D (β s) 1) +
        (16 / 100 : ℝ) * quadNorm2D (β s)) * Real.exp ((16 / 100 : ℝ) * s)) s := fun s hs ↦ by
    have hd := hasDerivAt_pi.mp (hβ_sol s hs).2.2
    have hW : HasDerivAt (fun r ↦ quadNorm2D (β r))
        (2 * (β s 0 * negField2D (β s) 0 + β s 1 * negField2D (β s) 1)) s :=
      (((hd 0).pow 2).add ((hd 1).pow 2)).congr_deriv (by ring)
    refine (hW.mul ((hasDerivAt_id' s).const_mul (16 / 100 : ℝ)).exp).congr_deriv ?_
    dsimp only [quadNorm2D]; ring
  have hg_anti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg
        (by linarith [quadNorm2D_dissip_on_ball (hβ_sol s (interior_subset hs)).1])
        (Real.exp_pos _).le)
  have hW_lim : Tendsto (fun s ↦ quadNorm2D (β s)) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun s ↦ quadNorm2D x₀ * Real.exp (-(16 / 100 : ℝ) * s))
      (Eventually.of_forall fun s ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
      (eventually_atTop.mpr ⟨0, fun s hs ↦ ?_⟩) ?_
    · have h1 : g s ≤ g 0 := hg_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
      simp only [g, hβ0, mul_zero, Real.exp_zero, mul_one] at h1
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(16 / 100 : ℝ) * s)).le
      rwa [mul_assoc, ← Real.exp_add, show (16 / 100 : ℝ) * s + -(16 / 100 : ℝ) * s = 0 by ring,
        Real.exp_zero, mul_one] at hmul
    · simpa only [Function.comp_def, id_eq, mul_zero] using tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(16 / 100 : ℝ) < 0)))
  rw [tendsto_pi_nhds]; intro i
  have hsq : Tendsto (fun s ↦ (β s i) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun s ↦ sq_nonneg _) (fun s ↦ by
      rcases fin2_cases i with rfl | rfl
      · exact le_add_of_nonneg_right (sq_nonneg (β s 1))
      · exact le_add_of_nonneg_left (sq_nonneg (β s 0))) hW_lim
  have habs : Tendsto (fun s ↦ |β s i|) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

/-- The unstable set `W^u(0)` of the origin for `(morseExample2DA, morseExample2DB)` is open in
`Fin 2 → ℝ`, hence has full ambient tangent subspace `⊤` at every point. -/
theorem isOpen_odeUnstableSet_zero_morseExample2D :
    let f := lvField morseExample2DA morseExample2DB
    IsOpen (odeUnstableSet f 0) ∧
      ∀ z ∈ odeUnstableSet f 0, tangentSubspaceAt (odeUnstableSet f 0) z = ⊤ := by
  intro f
  have hopen : IsOpen (odeUnstableSet f 0) := by
    rw [Metric.isOpen_iff]; intro z hz
    obtain ⟨γ, hγ, hγ0, hγ_lim⟩ := mem_odeUnstableSet_iff.mp hz
    have hWc : Continuous quadNorm2D :=
      ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
    have hW0 : quadNorm2D 0 = 0 := by simp [quadNorm2D]
    have hWlim : Tendsto (fun t ↦ quadNorm2D (γ t)) atBot (𝓝 0) :=
      hW0 ▸ (hWc.tendsto 0).comp hγ_lim
    obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp (hWlim.eventually (gt_mem_nhds (by norm_num :
      (0 : ℝ) < (1 / 40 : ℝ) ^ 2)))
    let T : ℝ := max (-T₀) 1
    have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hWT : quadNorm2D (γ (-T)) < (1 / 40 : ℝ) ^ 2 :=
      hT₀ (-T) (by linarith [le_max_left (-T₀) 1])
    let η₀ : ℝ → Fin 2 → ℝ := fun s ↦ γ (-s)
    have hη₀_cont : ContinuousOn η₀ (Icc 0 T) := fun s hs ↦
      (hγ (-s) (neg_nonpos.mpr hs.1)).continuousWithinAt.comp
        continuous_neg.continuousWithinAt (fun r hr ↦ neg_nonpos.mpr hr.1)
    have hη₀_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt η₀ (negField2D (η₀ s)) s := fun s hs ↦ by
      have hd := ((hγ (-s) (neg_nonpos.mpr hs.1.le)).hasDerivAt
        (Iic_mem_nhds (neg_lt_zero.mpr hs.1))).scomp s (hasDerivAt_id' s).neg
      simpa only [Function.comp_def, neg_one_smul, η₀, negField2D] using hd
    obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp
      ((isCompact_Icc.image_of_continuousOn hη₀_cont).isBounded)
    let R : ℝ := max R₀ 0
    have hη₀_bd : ∀ s ∈ Icc 0 T, ‖η₀ s‖ ≤ R := fun s hs ↦
      (hR₀ (η₀ s) ⟨s, hs, rfl⟩).trans (le_max_left _ _)
    obtain ⟨L, hL⟩ := lipschitzOnWith_lvField_closedBall morseExample2DA morseExample2DB
      (show 0 ≤ R + 1 by linarith [le_max_right R₀ 0])
    let cl : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦
      (Set.projIcc (-(R + 1)) (R + 1) (by linarith [le_max_right R₀ 0]) (x i) : ℝ)
    have hcl_mem : ∀ x, cl x ∈ closedBall (0 : Fin 2 → ℝ) (R + 1) := fun x ↦ by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith [le_max_right R₀ 0])]
      intro i; rw [Real.norm_eq_abs, abs_le]
      exact (Set.projIcc (-(R + 1)) (R + 1) (by linarith [le_max_right R₀ 0]) (x i)).2
    have hcl_eq : ∀ x ∈ closedBall (0 : Fin 2 → ℝ) (R + 1), cl x = x := fun x hx ↦ by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith [le_max_right R₀ 0])]
        at hx
      ext i; exact congrArg Subtype.val
        (Set.projIcc_of_mem _ (abs_le.mp (Real.norm_eq_abs _ ▸ hx i)))
    have hcl_lip : LipschitzWith 1 cl := LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i; rw [Pi.sub_apply, Real.norm_eq_abs]; simp only [cl, Set.coe_projIcc]
      have hmin : |min (R + 1) (x i) - min (R + 1) (y i)| ≤ |x i - y i| := by
        simp only [min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (x i - y i), neg_le_abs (x i - y i)]
      rw [max_comm (-(R + 1)), max_comm (-(R + 1))]
      exact (abs_max_sub_max_le_abs _ _ _).trans
        (hmin.trans (by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (x - y) i))
    let vc : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ negField2D (cl x)
    have hvc_lip : LipschitzWith L vc := LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 := hL.dist_le_mul (cl x) (hcl_mem x) (cl y) (hcl_mem y)
      have h2 := hcl_lip.dist_le_mul x y; rw [NNReal.coe_one, one_mul] at h2
      have hneg : dist (vc x) (vc y) = dist (f (cl x)) (f (cl y)) := by
        simpa only [vc, negField2D, f] using dist_neg_neg (f (cl x)) (f (cl y))
      rw [hneg]; exact h1.trans (mul_le_mul_of_nonneg_left h2 L.2)
    let δ : ℝ := (1 / 80 : ℝ) * Real.exp (-(L : ℝ) * T)
    refine ⟨δ, by positivity, fun w hw ↦ mem_odeUnstableSet_iff.mpr ?_⟩
    obtain ⟨η, hη_cont, hη0, hη_icc, hη_ioo, _, _⟩ :=
      ODE.existsUnique_sol_on_Icc_of_lipschitz (v := fun _ ↦ vc) hT_pos.le
        (fun _ ↦ continuousOn_const) (fun _ _ ↦ hvc_lip) w
    have hη₀_vc : ∀ s ∈ Ioo 0 T, HasDerivAt η₀ (vc (η₀ s)) s := fun s hs ↦ by
      have hmem : η₀ s ∈ closedBall (0 : Fin 2 → ℝ) (R + 1) := by
        rw [mem_closedBall_zero_iff]; linarith [hη₀_bd s (Ioo_subset_Icc_self hs)]
      simpa only [vc, hcl_eq (η₀ s) hmem] using hη₀_deriv s hs
    have hgron : ∀ s ∈ Icc 0 T, ‖η s - η₀ s‖ < 1 / 40 := fun s hs ↦ by
      have hbd := ODE.norm_sol_sub_le_of_perturbed (v₁ := fun _ ↦ vc) (v₂ := fun _ ↦ vc)
        (s := fun _ ↦ univ) (L := L) (δ := 0) hη_cont hη_ioo (fun _ _ ↦ mem_univ _) hη₀_cont
        hη₀_vc (fun _ _ ↦ mem_univ _)
        (fun _ _ u _ v _ ↦ by simpa [dist_eq_norm] using hvc_lip.dist_le_mul u v)
        (fun _ _ ↦ by simp) s hs
      rw [gronwallBound_ε0, sub_zero, hη0, show η₀ 0 = z by simp [η₀, hγ0]] at hbd
      have hwz : ‖w - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have hexp : Real.exp ((L : ℝ) * s) ≤ Real.exp ((L : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 L.2)
      have h1 : ‖w - z‖ * Real.exp ((L : ℝ) * s) < δ * Real.exp ((L : ℝ) * T) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))
          (mul_lt_mul_of_pos_right hwz (Real.exp_pos _))
      have h2 : δ * Real.exp ((L : ℝ) * T) = 1 / 80 := by
        dsimp only [δ]; rw [mul_assoc, ← Real.exp_add,
          show -(L : ℝ) * T + (L : ℝ) * T = 0 by ring, Real.exp_zero, mul_one]
      linarith
    have hη_in : ∀ s ∈ Icc 0 T, η s ∈ closedBall (0 : Fin 2 → ℝ) (R + 1) := fun s hs ↦ by
      rw [mem_closedBall_zero_iff]
      have htri : ‖η s‖ ≤ ‖η₀ s‖ + ‖η s - η₀ s‖ := by
        simpa [add_sub_cancel] using norm_add_le (η₀ s) (η s - η₀ s)
      linarith [hη₀_bd s hs, hgron s hs]
    have hηT_K : quadNorm2D (η T) ≤ (1 / 10 : ℝ) ^ 2 := by
      have hc : ∀ i : Fin 2, |η T i| < 1 / 20 := fun i ↦ by
        have h1 : |η T i - η₀ T i| < 1 / 40 :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (η T - η₀ T) i).trans_lt
            (hgron T ⟨hT_pos.le, le_rfl⟩)
        have h2 : |η₀ T i| < 1 / 40 := by
          rw [abs_lt]; have hlt : η₀ T 0 ^ 2 + η₀ T 1 ^ 2 < (1 / 40 : ℝ) ^ 2 := hWT
          rcases fin2_cases i with rfl | rfl
          · constructor <;> nlinarith [sq_nonneg (η₀ T 1)]
          · constructor <;> nlinarith [sq_nonneg (η₀ T 0)]
        have h3 := abs_add_le (η T i - η₀ T i) (η₀ T i); rw [sub_add_cancel] at h3; linarith
      have h0 := abs_lt.mp (hc 0); have h1 := abs_lt.mp (hc 1)
      dsimp only [quadNorm2D]; nlinarith
    obtain ⟨β, hβ0, hβ_sol, hβ_lim⟩ := exists_forward_negField2D_tendsto_zero hηT_K
    let ψ : ℝ → Fin 2 → ℝ := fun s ↦ if s ≤ T then η s else β (s - T)
    have hψ_le : ∀ s ≤ T, ψ s = η s := fun s hs ↦ by simp [ψ, hs]
    have hψ_ge : ∀ s ≥ T, ψ s = β (s - T) := fun s hs ↦ (eq_or_lt_of_le hs).elim
      (fun h ↦ by subst h; simp [ψ, hβ0]) (fun h ↦ by simp [ψ, not_le.mpr h])
    have hψ_deriv : ∀ s ≥ (0 : ℝ), HasDerivWithinAt ψ (negField2D (ψ s)) (Ici 0) s := fun s hs ↦ by
      rcases lt_trichotomy s T with hlt | rfl | hgt
      · rcases eq_or_lt_of_le hs with rfl | hpos
        · have hd := hη_icc 0 ⟨le_rfl, hT_pos.le⟩
          rw [show vc (η 0) = negField2D (η 0) by
            simp [vc, hcl_eq _ (hη_in 0 ⟨le_rfl, hT_pos.le⟩)]] at hd
          have hnhds : Icc 0 T ∈ 𝓝[Ici (0 : ℝ)] 0 :=
            mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hT_pos, fun r ⟨hr1, hr2⟩ ↦ ⟨hr2, hr1.le⟩⟩
          rw [hψ_le 0 hT_pos.le]
          exact (hd.congr (fun r hr ↦ hψ_le r hr.2) (hψ_le 0 hT_pos.le)).mono_of_mem_nhdsWithin
            hnhds
        · have hd := hη_ioo s ⟨hpos, hlt⟩
          rw [show vc (η s) = negField2D (η s) by
            simp [vc, hcl_eq _ (hη_in s ⟨hpos.le, hlt.le⟩)]] at hd
          rw [hψ_le s hlt.le]
          exact (hd.congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt) fun r hr ↦
            hψ_le r hr.le)).hasDerivWithinAt
      · have hdL : HasDerivWithinAt ψ (negField2D (ψ T)) (Iic T) T := by
          have hd := hη_icc T ⟨hT_pos.le, le_rfl⟩
          rw [show vc (η T) = negField2D (η T) by
            simp [vc, hcl_eq _ (hη_in T ⟨hT_pos.le, le_rfl⟩)]] at hd
          have hnhds : Icc 0 T ∈ 𝓝[Iic T] T :=
            mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, hT_pos, fun r ⟨hr1, hr2⟩ ↦ ⟨hr1.le, hr2⟩⟩
          rw [hψ_le T le_rfl]
          exact (hd.congr (fun r hr ↦ hψ_le r hr.2) (hψ_le T le_rfl)).mono_of_mem_nhdsWithin hnhds
        have hdR : HasDerivWithinAt ψ (negField2D (ψ T)) (Ici T) T := by
          have h0 : HasDerivAt β (negField2D (β (T - T))) (T - T) := by
            simpa only [sub_self] using hβ_sol 0 le_rfl
          have hd := (HasDerivAt.scomp (h := fun x : ℝ ↦ x - T) T h0
            ((hasDerivAt_id' T).sub_const T)).hasDerivWithinAt (s := Ici T)
          simp only [Function.comp_def, sub_self, one_smul, hβ0] at hd
          rw [hψ_le T le_rfl]
          exact hd.congr (fun r hr ↦ hψ_ge r hr) (by rw [hψ_ge T le_rfl, sub_self, hβ0])
        exact ((hdL.union hdR).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)).hasDerivWithinAt
      · have hd := (hβ_sol (s - T) (sub_nonneg.mpr hgt.le)).scomp s ((hasDerivAt_id' s).sub_const T)
        simp only [Function.comp_def, one_smul] at hd; rw [hψ_ge s hgt.le]
        exact (hd.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hgt) fun r hr ↦
          hψ_ge r hr.le)).hasDerivWithinAt
    have hψ_lim : Tendsto ψ atTop (𝓝 0) :=
      (hβ_lim.comp (tendsto_atTop_add_const_right _ (-T) tendsto_id)).congr'
        (eventually_atTop.mpr ⟨T, fun s hs ↦ (hψ_ge s hs).symm⟩)
    refine ⟨fun t ↦ ψ (-t), fun t ht ↦ ?_, by simp [ψ, hT_pos.le, hη0],
      hψ_lim.comp tendsto_neg_atBot_atTop⟩
    have hd := (hψ_deriv (-t) (neg_nonneg.mpr ht)).scomp t
      (hasDerivAt_id' t).neg.hasDerivWithinAt (fun s (hs : s ∈ Iic (0 : ℝ)) ↦ neg_nonneg.mpr hs)
    simpa only [Function.comp_def, neg_one_smul, negField2D, neg_neg] using hd
  exact ⟨hopen, fun z hz ↦ by
    rw [tangentSubspaceAt_def, tangentConeAt_of_mem_nhds (hopen.mem_nhds hz), Submodule.span_univ]⟩

/-! ### 3. Elementary Classification of Bounded Complete 2D Trajectories -/

private lemma gt_of_hasDerivAt_pos_at_level {w w' : ℝ → ℝ} {L : ℝ}
    (hw : ∀ s, HasDerivAt w (w' s) s) (h0 : L < w 0) (hpos : ∀ s ≥ (0 : ℝ), w s = L → 0 < w' s) :
    ∀ s ≥ (0 : ℝ), L < w s := by
  by_contra! h; obtain ⟨s₁, hs₁, hle⟩ := h
  let S : Set ℝ := {s ∈ Ici (0 : ℝ) | w s ≤ L}
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1⟩
  have hS_cl : IsClosed S := isClosed_Ici.inter
    (isClosed_le (continuous_iff_continuousAt.mpr fun s ↦ (hw s).continuousAt) continuous_const)
  let s₀ : ℝ := sInf S
  have hs₀_mem : s₀ ∈ S := hS_cl.csInf_mem ⟨s₁, hs₁, hle⟩ hS_bdd
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_mem.1 (fun h0eq ↦ by
    have := hs₀_mem.2; rw [← h0eq] at this; linarith)
  have hlt_before : ∀ s ∈ Ico 0 s₀, L < w s := fun s hs ↦ by
    by_contra! hle'; exact not_lt.mpr (csInf_le hS_bdd ⟨hs.1, hle'⟩) hs.2
  have hne : (𝓝[<] s₀).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio]; exact le_rfl
  have hge : L ≤ w s₀ := ge_of_tendsto
    ((hw s₀).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s₀)))
    (((eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hs₀_pos)).and
      self_mem_nhdsWithin).mono fun s ⟨hs1, hs2⟩ ↦ (hlt_before s ⟨hs1.le, hs2⟩).le)
  have hweq : w s₀ = L := le_antisymm hs₀_mem.2 hge
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hw s₀)).mono_left
    (nhdsWithin_mono s₀ (fun s (hs : s ∈ Iio s₀) ↦ ne_of_lt hs))
  have hev := ((hslope.eventually (lt_mem_nhds (hpos s₀ hs₀_mem.1 hweq))).and
    (eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hs₀_pos))).and self_mem_nhdsWithin
  obtain ⟨s, ⟨hs_pos, hs_gt⟩, hs_lt⟩ := hev.exists
  rw [slope_def_field, hweq, div_pos_iff] at hs_pos
  rcases hs_pos with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [hlt_before s ⟨hs_gt.le, hs_lt⟩]

private lemma le_of_bddAbove_of_deriv_ge_const {w w' : ℝ → ℝ} {L η : ℝ}
    (hw : ∀ s, HasDerivAt w (w' s) s) (hbdd : ∃ M, ∀ s ≥ (0 : ℝ), w s ≤ M) (hη : 0 < η)
    (hge : ∀ s ≥ (0 : ℝ), L ≤ w s → η ≤ w' s) : w 0 ≤ L := by
  by_contra! h0
  have hstay := gt_of_hasDerivAt_pos_at_level hw h0 fun s hs heq ↦
    lt_of_lt_of_le hη (hge s hs heq.ge)
  have hmono : MonotoneOn (fun s ↦ w s - η * s) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ ((hw s).sub ((hasDerivAt_id' s).const_mul η)).continuousAt.continuousWithinAt)
      (fun s _ ↦ ((hw s).sub ((hasDerivAt_id' s).const_mul η)).hasDerivWithinAt)
      (fun s hs ↦ by
        have h1 := hge s (interior_subset hs) (hstay s (interior_subset hs)).le
        simpa only [mul_one] using sub_nonneg.mpr h1)
  obtain ⟨M, hM⟩ := hbdd
  let S : ℝ := max ((M - w 0) / η + 1) 0
  have hS0 : 0 ≤ S := le_max_right _ _
  have h1 : w 0 - η * 0 ≤ w S - η * S := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hS0) hS0
  have h3 : M - w 0 + η ≤ η * S := by
    have := mul_le_mul_of_nonneg_left (le_max_left ((M - w 0) / η + 1) 0) hη.le
    rwa [mul_add, mul_div_cancel₀ _ hη.ne', mul_one] at this
  linarith [hM S hS0]

private lemma tendsto_zero_atBot_of_exp_decay {u du : ℝ → ℝ} {t₀ c : ℝ} (hc : 0 < c)
    (hnn : ∀ t, 0 ≤ u t) (hdu : ∀ s, HasDerivAt (fun r ↦ u (t₀ - r)) (du s) s)
    (hdec : ∀ s ≥ (0 : ℝ), du s ≤ -c * u (t₀ - s)) : Tendsto u atBot (𝓝 0) := by
  let g : ℝ → ℝ := fun s ↦ u (t₀ - s) * Real.exp (c * s)
  have hg_d : ∀ s, HasDerivAt g ((du s + c * u (t₀ - s)) * Real.exp (c * s)) s := fun s ↦
    ((hdu s).mul ((hasDerivAt_id' s).const_mul c).exp).congr_deriv (by ring)
  have hanti : AntitoneOn g (Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg_d s).hasDerivWithinAt)
    (fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg (by linarith [hdec s (interior_subset hs)])
      (Real.exp_pos _).le)
  refine squeeze_zero' (g := fun t ↦ u t₀ * Real.exp (-c * (t₀ - t))) (Eventually.of_forall hnn)
    (eventually_atBot.mpr ⟨t₀, fun t ht ↦ ?_⟩) ?_
  · have hs : 0 ≤ t₀ - t := sub_nonneg.mpr ht
    have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    simp only [g, sub_zero, mul_zero, Real.exp_zero, mul_one, sub_sub_cancel] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * (t₀ - t))).le
    rwa [mul_assoc, ← Real.exp_add, show c * (t₀ - t) + -c * (t₀ - t) = 0 by ring,
      Real.exp_zero, mul_one] at hmul
  · have hlin : Tendsto (fun t : ℝ ↦ -c * (t₀ - t)) atBot atBot := by
      have : (fun t : ℝ ↦ -c * (t₀ - t)) = fun t ↦ c * t + -c * t₀ := by ext t; ring
      rw [this]; exact tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hc)
    simpa only [Function.comp_def, mul_zero] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)

private lemma coord_derivs_2D {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsLVCompleteTrajectory morseExample2DA morseExample2DB γ) (t : ℝ) :
    HasDerivAt (fun s ↦ γ s 0) (γ t 0 * (43 / 100 - γ t 0 - 47 / 100 * γ t 1)) t ∧
    HasDerivAt (fun s ↦ γ s 1) (γ t 1 * (28 / 100 + 56 / 100 * γ t 0 - γ t 1)) t := by
  have hd := hasDerivAt_pi.mp (((isLVCompleteTrajectory_def _ _ _).mp hγ).2 t)
  refine ⟨(hd 0).congr_deriv ?_, (hd 1).congr_deriv ?_⟩ <;>
    (simp only [lvField_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      morseExample2DA_def, morseExample2DB_def, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring)

private lemma coord_derivs_sub {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsLVCompleteTrajectory morseExample2DA morseExample2DB γ) (t₀ s : ℝ) :
    HasDerivAt (fun r ↦ γ (t₀ - r) 0)
      (-(γ (t₀ - s) 0 * (43 / 100 - γ (t₀ - s) 0 - 47 / 100 * γ (t₀ - s) 1))) s ∧
    HasDerivAt (fun r ↦ γ (t₀ - r) 1)
      (-(γ (t₀ - s) 1 * (28 / 100 + 56 / 100 * γ (t₀ - s) 0 - γ (t₀ - s) 1))) s := by
  have hd := coord_derivs_2D hγ (t₀ - s)
  have hsub := (hasDerivAt_const s t₀).sub (hasDerivAt_id' s)
  exact ⟨(hd.1.scomp s hsub).congr_deriv (by simp [smul_eq_mul]),
    (hd.2.scomp s hsub).congr_deriv (by simp [smul_eq_mul])⟩

private lemma morse2D_traj_bounds {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsLVCompleteTrajectory morseExample2DA morseExample2DB γ)
    (hbdd : Bornology.IsBounded (Set.range γ)) :
    (∀ t, γ t 0 ≤ 43 / 100) ∧ (∀ t, γ t 1 ≤ 5208 / 10000) := by
  have hnn : ∀ t i, 0 ≤ γ t i := ((isLVCompleteTrajectory_def _ _ _).mp hγ).1
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hbd : ∀ t i, γ t i ≤ M := fun t i ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (γ t) i).trans (hM _ ⟨t, rfl⟩))
  have hx : ∀ t, γ t 0 ≤ 43 / 100 := fun t₀ ↦ by
    by_contra! hgt
    let L := (43 / 100 + γ t₀ 0) / 2; have hL : L = (43 / 100 + γ t₀ 0) / 2 := rfl
    have hle := le_of_bddAbove_of_deriv_ge_const (L := L) (η := L * (L - 43 / 100))
      (fun s ↦ (coord_derivs_sub hγ t₀ s).1) ⟨M, fun s _ ↦ hbd (t₀ - s) 0⟩
      (by nlinarith) (fun s _ hs ↦ by nlinarith [hnn (t₀ - s) 1])
    simp only [sub_zero] at hle; linarith
  have hy : ∀ t, γ t 1 ≤ 5208 / 10000 := fun t₀ ↦ by
    by_contra! hgt
    let L := (5208 / 10000 + γ t₀ 1) / 2; have hL : L = (5208 / 10000 + γ t₀ 1) / 2 := rfl
    have hle := le_of_bddAbove_of_deriv_ge_const (L := L) (η := L * (L - 5208 / 10000))
      (fun s ↦ (coord_derivs_sub hγ t₀ s).2) ⟨M, fun s _ ↦ hbd (t₀ - s) 1⟩
      (by nlinarith) (fun s _ hs ↦ by nlinarith [hx (t₀ - s)])
    simp only [sub_zero] at hle; linarith
  exact ⟨hx, hy⟩

private lemma morse2D_const_of_interior_lower_bounds {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsLVCompleteTrajectory morseExample2DA morseExample2DB γ)
    (hx_u : ∀ t, γ t 0 ≤ 43 / 100) (hy_u : ∀ t, γ t 1 ≤ 5208 / 10000)
    (hx_l : ∀ t, 15 / 100 < γ t 0) (hy_l : ∀ t, 20 / 100 < γ t 1) :
    ∀ t, γ t = ![373 / 1579, 651 / 1579] := by
  let ustar : Fin 2 → ℝ := ![373 / 1579, 651 / 1579]
  let h : Fin 2 → ℝ := ![1, 1]
  have hu0 : 0 < ustar 0 := by norm_num [ustar]
  have hu1 : 0 < ustar 1 := by norm_num [ustar]
  let V : ℝ → ℝ := fun t ↦ gohTakeuchiLyapunov h ustar (γ t)
  let V' : ℝ → ℝ := fun t ↦
    (γ t 0 - ustar 0) * (43 / 100 - γ t 0 - 47 / 100 * γ t 1) +
      (γ t 1 - ustar 1) * (28 / 100 + 56 / 100 * γ t 0 - γ t 1)
  have hV_deriv : ∀ t, HasDerivAt V (V' t) t := fun t ↦ by
    have hVeq : V = fun s ↦ (γ s 0 - ustar 0 - ustar 0 * Real.log (γ s 0 / ustar 0)) +
        (γ s 1 - ustar 1 - ustar 1 * Real.log (γ s 1 / ustar 1)) := by
      ext s; simp [V, gohTakeuchiLyapunov_def, Fin.sum_univ_two, h, hu0, hu1]
    rw [hVeq]; have hd := coord_derivs_2D hγ t
    have hx_pos : 0 < γ t 0 := lt_trans (by norm_num) (hx_l t)
    have hy_pos : 0 < γ t 1 := lt_trans (by norm_num) (hy_l t)
    have h0 := (hd.1.sub_const (ustar 0)).sub
      (((hd.1.div_const (ustar 0)).log (div_ne_zero hx_pos.ne' hu0.ne')).const_mul (ustar 0))
    have h1 := (hd.2.sub_const (ustar 1)).sub
      (((hd.2.div_const (ustar 1)).log (div_ne_zero hy_pos.ne' hu1.ne')).const_mul (ustar 1))
    refine (h0.add h1).congr_deriv ?_; dsimp only [V']
    field_simp [hx_pos.ne', hy_pos.ne', hu0.ne', hu1.ne']
  have hV_diss : ∀ t, V' t ≤ -(1 / 2 : ℝ) * ((γ t 0 - ustar 0) ^ 2 + (γ t 1 - ustar 1) ^ 2) :=
    fun t ↦ by
      dsimp only [V', ustar, Matrix.cons_val_zero, Matrix.cons_val_one]
      nlinarith [sq_nonneg ((γ t 0 - 373 / 1579) - (γ t 1 - 651 / 1579))]
  have hV_nn : ∀ t, 0 ≤ V t := fun t ↦
    gohTakeuchiLyapunov_nonneg (fun i ↦ by rcases fin2_cases i with rfl | rfl <;> norm_num [h])
      ⟨((isLVCompleteTrajectory_def _ _ _).mp hγ).1 t, fun i _ ↦ by
        rcases fin2_cases i with rfl | rfl <;> linarith [hx_l t, hy_l t]⟩
  let M_L : ℝ := 2 - ustar 0 * Real.log (15 / 100) - ustar 1 * Real.log (20 / 100)
  have hV_ub : ∀ t, V t ≤ M_L := fun t ↦ by
    have hlog0 : Real.log (15 / 100) ≤ Real.log (γ t 0 / ustar 0) :=
      Real.log_le_log (by norm_num) (by
        rw [le_div_iff₀ hu0]; nlinarith [hx_l t, show ustar 0 < 1 by norm_num [ustar]])
    have hlog1 : Real.log (20 / 100) ≤ Real.log (γ t 1 / ustar 1) :=
      Real.log_le_log (by norm_num) (by
        rw [le_div_iff₀ hu1]; nlinarith [hy_l t, show ustar 1 < 1 by norm_num [ustar]])
    simp only [V, gohTakeuchiLyapunov_def, Fin.sum_univ_two, h, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, hu0, hu1, ite_true]
    dsimp only [M_L]; nlinarith [hx_u t, hy_u t]
  have hc0 : Continuous (fun s ↦ γ (-s) 0) := continuous_iff_continuousAt.mpr fun s ↦ by
    simpa only [zero_sub] using (coord_derivs_sub hγ 0 s).1.continuousAt
  have hc1 : Continuous (fun s ↦ γ (-s) 1) := continuous_iff_continuousAt.mpr fun s ↦ by
    simpa only [zero_sub] using (coord_derivs_sub hγ 0 s).2.continuousAt
  let W : ℝ → ℝ := fun s ↦ (γ (-s) 0 - ustar 0) ^ 2 + (γ (-s) 1 - ustar 1) ^ 2
  have hW_deriv : ∀ s, HasDerivAt W
      (2 * ((γ (-s) 0 - ustar 0) *
          (-(γ (-s) 0 * (43 / 100 - γ (-s) 0 - 47 / 100 * γ (-s) 1))) +
        (γ (-s) 1 - ustar 1) *
          (-(γ (-s) 1 * (28 / 100 + 56 / 100 * γ (-s) 0 - γ (-s) 1))))) s := fun s ↦ by
    have hd0 : HasDerivAt (fun r ↦ γ (-r) 0)
        (-(γ (-s) 0 * (43 / 100 - γ (-s) 0 - 47 / 100 * γ (-s) 1))) s := by
      simpa only [zero_sub] using (coord_derivs_sub hγ 0 s).1
    have hd1 : HasDerivAt (fun r ↦ γ (-r) 1)
        (-(γ (-s) 1 * (28 / 100 + 56 / 100 * γ (-s) 0 - γ (-s) 1))) s := by
      simpa only [zero_sub] using (coord_derivs_sub hγ 0 s).2
    exact (((hd0.sub_const (ustar 0)).pow 2).add ((hd1.sub_const (ustar 1)).pow 2)).congr_deriv
      (by ring)
  have hW_cont : Continuous W := ((hc0.sub continuous_const).pow 2).add
    ((hc1.sub continuous_const).pow 2)
  have hW_int : IntegrableOn W (Ici (0 : ℝ)) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (2 * (M_L - V 0)) 0
      (fun T ↦ hW_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self) tendsto_id
      (eventually_atTop.mpr ⟨0, fun T hT ↦ ?_⟩)
    have hV'_cont : Continuous (fun s ↦ -V' (-s)) :=
      (((hc0.sub continuous_const).mul ((continuous_const.sub hc0).sub
        (continuous_const.mul hc1))).add ((hc1.sub continuous_const).mul
          ((continuous_const.add (continuous_const.mul hc0)).sub hc1))).neg
    have hL_d : ∀ s, HasDerivAt (fun r ↦ V (-r)) (-V' (-s)) s := fun s ↦
      ((hV_deriv (-s)).scomp s (hasDerivAt_id' s).neg).congr_deriv (by simp [smul_eq_mul])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T)
      (fun s _ ↦ hL_d s) (hV'_cont.intervalIntegrable 0 T)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hT
      ((hW_cont.const_mul (1 / 2 : ℝ)).intervalIntegrable (μ := volume) 0 T)
      (hV'_cont.intervalIntegrable (μ := volume) 0 T) (fun s _ ↦ by linarith [hV_diss (-s)])
    rw [intervalIntegral.integral_const_mul] at hmono
    have hnorm : ∫ s in (0 : ℝ)..T, ‖W s‖ = ∫ s in (0 : ℝ)..T, W s :=
      intervalIntegral.integral_congr fun s _ ↦
        Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [id_eq, hnorm]; simp only [neg_zero] at hftc; linarith [hV_ub (-T)]
  have hW'_cont : Continuous (fun s ↦ 2 * ((γ (-s) 0 - ustar 0) *
      (-(γ (-s) 0 * (43 / 100 - γ (-s) 0 - 47 / 100 * γ (-s) 1))) +
    (γ (-s) 1 - ustar 1) *
      (-(γ (-s) 1 * (28 / 100 + 56 / 100 * γ (-s) 0 - γ (-s) 1))))) :=
    continuous_const.mul (((hc0.sub continuous_const).mul
      (hc0.mul ((continuous_const.sub hc0).sub (continuous_const.mul hc1))).neg).add
        ((hc1.sub continuous_const).mul
          (hc1.mul ((continuous_const.add (continuous_const.mul hc0)).sub hc1)).neg))
  have hW_lim : Tendsto W atTop (𝓝 0) :=
    (ODE.tendsto_zero_of_integrableOn_of_hasDerivAt_add_bound (ξ := fun _ ↦ (0 : ℝ)) (M := 8)
      hW_int (fun s _ ↦ by simpa only [zero_add] using hW_deriv s) (integrableOn_zero (μ := volume))
      hW'_cont.aestronglyMeasurable fun s _ ↦ by
        rw [Real.norm_eq_abs]
        have hx0 := hx_l (-s); have hx1 := hx_u (-s)
        have hy0 := hy_l (-s); have hy1 := hy_u (-s)
        have hd0 : |γ (-s) 0 - ustar 0| ≤ 1 := abs_le.mpr (by
          dsimp only [ustar, Matrix.cons_val_zero]; constructor <;> linarith)
        have hd1 : |γ (-s) 1 - ustar 1| ≤ 1 := abs_le.mpr (by
          dsimp only [ustar, Matrix.cons_val_one, Matrix.cons_val_zero]; constructor <;> linarith)
        have ha0 : |γ (-s) 0| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hb0 : |43 / 100 - γ (-s) 0 - 47 / 100 * γ (-s) 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have ha1 : |γ (-s) 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hb1 : |28 / 100 + 56 / 100 * γ (-s) 0 - γ (-s) 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have hf0 : |-(γ (-s) 0 * (43 / 100 - γ (-s) 0 - 47 / 100 * γ (-s) 1))| ≤ 1 := by
          rw [abs_neg, abs_mul]; exact (mul_le_mul ha0 hb0 (abs_nonneg _) zero_le_one).trans
            (by norm_num)
        have hf1 : |-(γ (-s) 1 * (28 / 100 + 56 / 100 * γ (-s) 0 - γ (-s) 1))| ≤ 1 := by
          rw [abs_neg, abs_mul]; exact (mul_le_mul ha1 hb1 (abs_nonneg _) zero_le_one).trans
            (by norm_num)
        have ht0 : |(γ (-s) 0 - ustar 0) *
            -(γ (-s) 0 * (43 / 100 - γ (-s) 0 - 47 / 100 * γ (-s) 1))| ≤ 1 := by
          rw [abs_mul]; exact (mul_le_mul hd0 hf0 (abs_nonneg _) zero_le_one).trans (by norm_num)
        have ht1 : |(γ (-s) 1 - ustar 1) *
            -(γ (-s) 1 * (28 / 100 + 56 / 100 * γ (-s) 0 - γ (-s) 1))| ≤ 1 := by
          rw [abs_mul]; exact (mul_le_mul hd1 hf1 (abs_nonneg _) zero_le_one).trans (by norm_num)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [abs_add_le
          ((γ (-s) 0 - ustar 0) * -(γ (-s) 0 * (43 / 100 - γ (-s) 0 - 47 / 100 * γ (-s) 1)))
          ((γ (-s) 1 - ustar 1) * -(γ (-s) 1 * (28 / 100 + 56 / 100 * γ (-s) 0 - γ (-s) 1)))]).2
  have hγ_bot : Tendsto γ atBot (𝓝 ustar) := by
    rw [tendsto_pi_nhds]; intro i
    have hsq : Tendsto (fun t ↦ (γ t i - ustar i) ^ 2) atBot (𝓝 0) :=
      squeeze_zero (g := fun t ↦ (γ t 0 - ustar 0) ^ 2 + (γ t 1 - ustar 1) ^ 2)
        (fun _ ↦ sq_nonneg _) (fun t ↦ by
          rcases fin2_cases i with rfl | rfl
          · exact le_add_of_nonneg_right (sq_nonneg (γ t 1 - ustar 1))
          · exact le_add_of_nonneg_left (sq_nonneg (γ t 0 - ustar 0)))
        (by simpa [Function.comp_def, W] using hW_lim.comp tendsto_neg_atBot_atTop)
    have habs : Tendsto (fun t ↦ |γ t i - ustar i|) atBot (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq
    have hsub : Tendsto (fun t ↦ γ t i - ustar i) atBot (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)
    simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := ustar i))
  have hV_bot : Tendsto V atBot (𝓝 0) := by
    have hVcont : ContinuousAt (gohTakeuchiLyapunov h ustar) ustar := by
      have heq : gohTakeuchiLyapunov h ustar = fun u ↦
          (u 0 - ustar 0 - ustar 0 * Real.log (u 0 / ustar 0)) +
            (u 1 - ustar 1 - ustar 1 * Real.log (u 1 / ustar 1)) := by
        ext u; simp [gohTakeuchiLyapunov_def, Fin.sum_univ_two, h, hu0, hu1]
      rw [heq]
      have hl0 : ContinuousAt (fun u : Fin 2 → ℝ ↦ Real.log (u 0 / ustar 0)) ustar :=
        (Real.continuousAt_log (div_ne_zero hu0.ne' hu0.ne')).comp
          (f := fun u : Fin 2 → ℝ ↦ u 0 / ustar 0) ((continuousAt_apply 0 ustar).div_const _)
      have hl1 : ContinuousAt (fun u : Fin 2 → ℝ ↦ Real.log (u 1 / ustar 1)) ustar :=
        (Real.continuousAt_log (div_ne_zero hu1.ne' hu1.ne')).comp
          (f := fun u : Fin 2 → ℝ ↦ u 1 / ustar 1) ((continuousAt_apply 1 ustar).div_const _)
      exact (((continuousAt_apply 0 ustar).sub continuousAt_const).sub
        (continuousAt_const.mul hl0)).add
        (((continuousAt_apply 1 ustar).sub continuousAt_const).sub (continuousAt_const.mul hl1))
    have hV0 : gohTakeuchiLyapunov h ustar ustar = 0 :=
      gohTakeuchiLyapunov_self fun i ↦ by rcases fin2_cases i with rfl | rfl <;> norm_num [ustar]
    exact hV0 ▸ hVcont.tendsto.comp hγ_bot
  have hV_anti : Antitone V :=
    antitone_of_deriv_nonpos (fun t ↦ (hV_deriv t).differentiableAt) fun t ↦ by
      rw [(hV_deriv t).deriv]
      exact (hV_diss t).trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hV_zero : ∀ t, V t = 0 := fun t ↦ le_antisymm
    (ge_of_tendsto hV_bot (eventually_atBot.mpr ⟨t, fun s hs ↦ hV_anti hs⟩)) (hV_nn t)
  intro t
  have hV'0 : V' t = 0 :=
    ((hV_deriv t).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ (hV_zero r).symm)).unique
      (hasDerivAt_const t 0)
  have hsq0 : (γ t 0 - ustar 0) ^ 2 + (γ t 1 - ustar 1) ^ 2 ≤ 0 := by linarith [hV_diss t, hV'0]
  ext i; rcases fin2_cases i with rfl | rfl <;>
    nlinarith [sq_nonneg (γ t 1 - ustar 1), sq_nonneg (γ t 0 - ustar 0)]

private lemma morse2D_classify_bounded_complete {γ : ℝ → Fin 2 → ℝ}
    (hγ : IsLVCompleteTrajectory morseExample2DA morseExample2DB γ)
    (hbdd : Bornology.IsBounded (Set.range γ)) :
    (∀ t, γ t = γ 0) ∨
      ∃ u₁ u₂ : Fin 2 → ℝ,
        u₁ ∈ (equilibriumOfCommunity morseExample2DA morseExample2DB) ''
          ({∅, {0}, {1}, {0, 1}} : Set (Finset (Fin 2))) ∧
        u₂ ∈ (equilibriumOfCommunity morseExample2DA morseExample2DB) ''
          ({∅, {0}, {1}, {0, 1}} : Set (Finset (Fin 2))) ∧
        Tendsto γ atBot (𝓝 u₁) ∧ Tendsto γ atTop (𝓝 u₂) ∧
        (u₁ = 0 ∨ ((∀ t, γ t ∈ posCone (Fin 2)) ∧
          u₂ = equilibriumOfCommunity morseExample2DA morseExample2DB {0, 1})) := by
  let hA := isVolterraLyapunovStable_morseExample2DA
  have he := admissibleCommunities_and_equilibria_morseExample2D
  have hnn : ∀ t, γ t ∈ nonnegCone (Fin 2) := ((isLVCompleteTrajectory_def _ _ _).mp hγ).1
  have hder : ∀ t, HasDerivAt γ (lvField morseExample2DA morseExample2DB (γ t)) t :=
    ((isLVCompleteTrajectory_def _ _ _).mp hγ).2
  have htop_all : Tendsto γ atTop
      (𝓝 (subcommunityGASS morseExample2DA morseExample2DB hA (supportFinset (γ 0)))) := by
    have heq := lvSol_eq_of_hasDerivWithinAt hA (hnn 0) (δ := γ) rfl fun s _ ↦
      (hder s).hasDerivWithinAt
    exact (tendsto_lvSol_subcommunityGASS morseExample2DB hA (hnn 0) rfl).congr'
      (eventually_atTop.mpr ⟨0, fun t ht ↦ (heq ht).symm⟩)
  have hu₂_mem : subcommunityGASS morseExample2DA morseExample2DB hA (supportFinset (γ 0)) ∈
      (equilibriumOfCommunity morseExample2DA morseExample2DB) ''
        ({∅, {0}, {1}, {0, 1}} : Set (Finset (Fin 2))) := by
    rw [subcommunityGASS_eq_equilibriumOfCommunity]
    refine ⟨subcommunityGASSCommunity morseExample2DA morseExample2DB hA (supportFinset (γ 0)),
      ?_, rfl⟩
    have hm := subcommunityGASSCommunity_mem_admissibleCommunities morseExample2DB hA
      (supportFinset (γ 0))
    rw [he.1] at hm; simpa using hm
  have hpos_top : γ 0 ∈ posCone (Fin 2) →
      Tendsto γ atTop (𝓝 (equilibriumOfCommunity morseExample2DA morseExample2DB {0, 1})) :=
    fun h0 ↦ by
      have heq := lvSol_eq_of_hasDerivWithinAt hA (hnn 0) (δ := γ) rfl fun s _ ↦
        (hder s).hasDerivWithinAt
      have hlim := tendsto_lvSol_gassOf hA morseExample2DB ⟨hnn 0, fun i _ ↦ h0 i⟩
      rw [invasionDigraph_morseExample2D_adj_one_univ.2.2.2.2.1, ← he.2.2.2.2.1] at hlim
      exact hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (heq ht).symm⟩)
  obtain ⟨hx_u, hy_u⟩ := morse2D_traj_bounds hγ hbdd
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hbd : ∀ t i, γ t i ≤ M := fun t i ↦
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (γ t) i).trans (hM _ ⟨t, rfl⟩))
  have hx_decay : ∀ {t₀}, γ t₀ 0 ≤ 15 / 100 → Tendsto (fun t ↦ γ t 0) atBot (𝓝 0) :=
    fun {t₀} ht₀ ↦ by
      have hstay : ∀ s ≥ (0 : ℝ), γ (t₀ - s) 0 < 16 / 100 := fun s hs ↦ by
        have h := gt_of_hasDerivAt_pos_at_level (L := -(16 / 100 : ℝ))
          (fun r ↦ ((coord_derivs_sub hγ t₀ r).1.fun_neg).congr_deriv (neg_neg _))
          (by simp only [sub_zero]; linarith) (fun r _ hr ↦ by nlinarith [hy_u (t₀ - r)]) s hs
        linarith
      exact tendsto_zero_atBot_of_exp_decay (t₀ := t₀) (c := 2 / 100) (by norm_num)
        (fun t ↦ hnn t 0) (fun s ↦ (coord_derivs_sub hγ t₀ s).1)
        (fun s hs ↦ by nlinarith [hstay s hs, hy_u (t₀ - s), hnn (t₀ - s) 0])
  have hy_decay : ∀ {t₁}, γ t₁ 1 ≤ 20 / 100 → Tendsto (fun t ↦ γ t 1) atBot (𝓝 0) :=
    fun {t₁} ht₁ ↦ by
      have hstay : ∀ s ≥ (0 : ℝ), γ (t₁ - s) 1 < 21 / 100 := fun s hs ↦ by
        have h := gt_of_hasDerivAt_pos_at_level (L := -(21 / 100 : ℝ))
          (fun r ↦ ((coord_derivs_sub hγ t₁ r).2.fun_neg).congr_deriv (neg_neg _))
          (by simp only [sub_zero]; linarith) (fun r _ hr ↦ by nlinarith [hnn (t₁ - r) 0]) s hs
        linarith
      exact tendsto_zero_atBot_of_exp_decay (t₀ := t₁) (c := 7 / 100) (by norm_num)
        (fun t ↦ hnn t 1) (fun s ↦ (coord_derivs_sub hγ t₁ s).2)
        (fun s hs ↦ by nlinarith [hstay s hs, hnn (t₁ - s) 0, hnn (t₁ - s) 1])
  by_cases hx_case : ∃ t₀, γ t₀ 0 ≤ 15 / 100
  · obtain ⟨t₀, ht₀⟩ := hx_case
    have hx_lim := hx_decay ht₀
    by_cases hy_case : ∃ t₁, γ t₁ 1 ≤ 20 / 100
    · obtain ⟨t₁, ht₁⟩ := hy_case; have hy_lim := hy_decay ht₁
      by_cases h0 : γ 0 = 0
      · left; intro t; ext i; rw [h0]
        exact (lv_coord_eq_zero_iff convex_univ (fun s _ ↦ (hder s).hasDerivWithinAt)
          (mem_univ 0) (mem_univ t) i).mpr (by rw [h0]; rfl)
      · right
        refine ⟨0, subcommunityGASS morseExample2DA morseExample2DB hA (supportFinset (γ 0)),
          ⟨∅, by simp, he.2.1.trans (by ext i; rcases fin2_cases i with rfl | rfl <;> rfl)⟩,
          hu₂_mem, ?_, htop_all, Or.inl rfl⟩
        rw [tendsto_pi_nhds]; intro i; rcases fin2_cases i with rfl | rfl
        exacts [hx_lim, hy_lim]
    · push Not at hy_case
      have hy_ge : ∀ t, 28 / 100 ≤ γ t 1 := fun t₁ ↦ by
        by_contra! hlt
        let ε := 28 / 100 - γ t₁ 1; have hε : ε = 28 / 100 - γ t₁ 1 := rfl
        have hle := le_of_bddAbove_of_deriv_ge_const (L := -(28 / 100 - ε / 2))
          (η := (20 / 100) * (ε / 2))
          (fun s ↦ ((coord_derivs_sub hγ t₁ s).2.fun_neg).congr_deriv (neg_neg _))
          ⟨0, fun s _ ↦ by linarith [hnn (t₁ - s) 1]⟩ (by nlinarith)
          (fun s _ hs ↦ by nlinarith [hy_case (t₁ - s), hnn (t₁ - s) 0])
        simp only [sub_zero] at hle; linarith
      have hy_ub_of : ∀ {T ε : ℝ}, 0 < ε → (∀ t ≤ T, γ t 0 ≤ ε / 2) →
          ∀ t ≤ T, γ t 1 ≤ 28 / 100 + ε := fun {T ε} hε hxT t₁ ht₁ ↦ by
        by_contra! hgt
        have hle := le_of_bddAbove_of_deriv_ge_const (L := 28 / 100 + (3 / 4 : ℝ) * ε)
          (η := (20 / 100) * (ε / 4)) (fun s ↦ (coord_derivs_sub hγ t₁ s).2)
          ⟨M, fun s _ ↦ hbd (t₁ - s) 1⟩ (by positivity)
          (fun s hs hge ↦ by nlinarith [hy_case (t₁ - s), hxT (t₁ - s) (by linarith)])
        simp only [sub_zero] at hle; linarith
      by_cases hx0 : γ 0 0 = 0
      · left
        have hx_all : ∀ t, γ t 0 = 0 := fun t ↦
          (lv_coord_eq_zero_iff convex_univ (fun s _ ↦ (hder s).hasDerivWithinAt)
            (mem_univ 0) (mem_univ t) 0).mpr hx0
        have hy_all : ∀ t, γ t 1 = 28 / 100 := fun t ↦ le_antisymm
          (le_of_forall_pos_le_add fun ε hε ↦ hy_ub_of hε (fun s _ ↦ by rw [hx_all s]; positivity)
            t le_rfl) (hy_ge t)
        intro t; ext i; rcases fin2_cases i with rfl | rfl <;> simp [hx_all, hy_all]
      · right
        have hpos0 : γ 0 ∈ posCone (Fin 2) := fun i ↦ by
          rcases fin2_cases i with rfl | rfl
          · exact lt_of_le_of_ne (hnn 0 0) (Ne.symm hx0)
          · linarith [hy_case 0]
        have hpos_all : ∀ t, γ t ∈ posCone (Fin 2) := fun t i ↦
          (lv_coord_pos_iff convex_univ (fun s _ ↦ (hder s).hasDerivWithinAt)
            (mem_univ 0) (mem_univ t) i).mpr (hpos0 i)
        have hy_lim : Tendsto (fun t ↦ γ t 1) atBot (𝓝 (28 / 100)) := by
          rw [Metric.tendsto_nhds]; intro ε hε
          obtain ⟨T, hT⟩ := eventually_atBot.mp
            (hx_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
          refine eventually_atBot.mpr ⟨T, fun t ht ↦ ?_⟩
          rw [Real.dist_eq, abs_lt]
          have h1 := hy_ub_of (half_pos hε) (fun s hs ↦ by linarith [hT s hs]) t ht
          constructor <;> linarith [hy_ge t]
        refine ⟨![0, 28 / 100], equilibriumOfCommunity morseExample2DA morseExample2DB {0, 1},
          ⟨{1}, by simp, he.2.2.2.1⟩, ⟨{0, 1}, by simp, rfl⟩, ?_, hpos_top hpos0,
          Or.inr ⟨hpos_all, rfl⟩⟩
        rw [tendsto_pi_nhds]; intro i; rcases fin2_cases i with rfl | rfl
        exacts [hx_lim, hy_lim]
  · push Not at hx_case
    by_cases hy_case : ∃ t₁, γ t₁ 1 ≤ 20 / 100
    · obtain ⟨t₁, ht₁⟩ := hy_case; have hy_lim := hy_decay ht₁
      have hx_lb_of : ∀ {T ε : ℝ}, 0 < ε → (∀ t ≤ T, γ t 1 ≤ ε / 2) →
          ∀ t ≤ T, 43 / 100 - ε ≤ γ t 0 := fun {T ε} hε hyT t₀ ht₀ ↦ by
        by_contra! hlt
        have hle := le_of_bddAbove_of_deriv_ge_const (L := -(43 / 100 - (3 / 4 : ℝ) * ε))
          (η := (15 / 100) * (ε / 4))
          (fun s ↦ ((coord_derivs_sub hγ t₀ s).1.fun_neg).congr_deriv (neg_neg _))
          ⟨0, fun s _ ↦ by linarith [hnn (t₀ - s) 0]⟩ (by positivity)
          (fun s hs hge ↦ by nlinarith [hx_case (t₀ - s), hyT (t₀ - s) (by linarith)])
        simp only [sub_zero] at hle; linarith
      by_cases hy0 : γ 0 1 = 0
      · left
        have hy_all : ∀ t, γ t 1 = 0 := fun t ↦
          (lv_coord_eq_zero_iff convex_univ (fun s _ ↦ (hder s).hasDerivWithinAt)
            (mem_univ 0) (mem_univ t) 1).mpr hy0
        have hx_all : ∀ t, γ t 0 = 43 / 100 := fun t ↦ le_antisymm (hx_u t)
          (le_of_forall_pos_le_add fun ε hε ↦ by
            linarith [hx_lb_of hε (fun s _ ↦ by rw [hy_all s]; positivity) t le_rfl])
        intro t; ext i; rcases fin2_cases i with rfl | rfl <;> simp [hx_all, hy_all]
      · right
        have hpos0 : γ 0 ∈ posCone (Fin 2) := fun i ↦ by
          rcases fin2_cases i with rfl | rfl
          · linarith [hx_case 0]
          · exact lt_of_le_of_ne (hnn 0 1) (Ne.symm hy0)
        have hpos_all : ∀ t, γ t ∈ posCone (Fin 2) := fun t i ↦
          (lv_coord_pos_iff convex_univ (fun s _ ↦ (hder s).hasDerivWithinAt)
            (mem_univ 0) (mem_univ t) i).mpr (hpos0 i)
        have hx_lim : Tendsto (fun t ↦ γ t 0) atBot (𝓝 (43 / 100)) := by
          rw [Metric.tendsto_nhds]; intro ε hε
          obtain ⟨T, hT⟩ := eventually_atBot.mp
            (hy_lim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4)))
          refine eventually_atBot.mpr ⟨T, fun t ht ↦ ?_⟩
          rw [Real.dist_eq, abs_lt]
          have h1 := hx_lb_of (half_pos hε) (fun s hs ↦ by linarith [hT s hs]) t ht
          constructor <;> linarith [hx_u t]
        refine ⟨![43 / 100, 0], equilibriumOfCommunity morseExample2DA morseExample2DB {0, 1},
          ⟨{0}, by simp, he.2.2.1⟩, ⟨{0, 1}, by simp, rfl⟩, ?_, hpos_top hpos0,
          Or.inr ⟨hpos_all, rfl⟩⟩
        rw [tendsto_pi_nhds]; intro i; rcases fin2_cases i with rfl | rfl
        exacts [hx_lim, hy_lim]
    · push Not at hy_case; left
      have hconst := morse2D_const_of_interior_lower_bounds hγ hx_u hy_u hx_case hy_case
      intro t; rw [hconst t, hconst 0]

/-! ### 4. Main Theorem: Gradient-Like Morse–Smale Property in 2D -/

/-- The 2-species restricted Lotka–Volterra system `(morseExample2DA, morseExample2DB)` of
Appendix A, Example 34 (`arXiv:2209.09802v6`, `(5)`) is a gradient-like Morse–Smale ODE on its
global attractor. -/
theorem isGradientMorseSmaleODE_morseExample2D :
    IsGradientMorseSmaleODE (lvField morseExample2DA morseExample2DB)
      (Subtype.val '' lvGlobalAttractor morseExample2DA morseExample2DB
        isVolterraLyapunovStable_morseExample2DA) := by
  let hA := isVolterraLyapunovStable_morseExample2DA
  let 𝒜 := Subtype.val '' lvGlobalAttractor morseExample2DA morseExample2DB hA
  have he := admissibleCommunities_and_equilibria_morseExample2D
  have hopen0 := isOpen_odeUnstableSet_zero_morseExample2D
  have h2d := invasionDigraph_morseExample2D_adj_one_univ
  rw [isGradientMorseSmaleODE_def]
  refine ⟨fun z hz ↦ ?_, ⟨he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2⟩, fun u₁ _ u₂ _ γ hhet t ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hz
    have hK := (lvGlobalAttractor_isCompactGlobalAttractor hA
      morseExample2DB).eq_boundedKernelSection
      (lvSemiflow_zero hA) (fun _ _ ht hs ↦ lvSemiflow_add hA ht hs)
    rw [hK, Dynamics.Semigroup.mem_boundedKernelSection_iff] at hx
    obtain ⟨γ_c, hcomp, hbdd_c, hγc0⟩ := hx
    let γ : ℝ → Fin 2 → ℝ := fun t ↦ (γ_c t : Fin 2 → ℝ)
    have hγ_lv : IsLVCompleteTrajectory morseExample2DA morseExample2DB γ :=
      (isLVCompleteTrajectory_iff_isCompleteTrajectory_lvSemiflow hA morseExample2DB γ_c).mp hcomp
    have hγ_bdd : Bornology.IsBounded (Set.range γ) := by
      obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hbdd_c
      exact Metric.isBounded_iff.mpr ⟨C, fun _ ⟨s₁, h₁⟩ _ ⟨s₂, h₂⟩ ↦
        h₁ ▸ h₂ ▸ hC ⟨s₁, rfl⟩ ⟨s₂, rfl⟩⟩
    have hγ_mem : ∀ t, γ t ∈ 𝒜 := fun t ↦
      ⟨γ_c t, (lvGlobalAttractor_isCompactGlobalAttractor hA morseExample2DB).isGlobalAttractor
        |>.range_subset_of_isCompleteTrajectory hcomp hbdd_c ⟨t, rfl⟩, rfl⟩
    have hγ0 : γ 0 = x.1 := congrArg Subtype.val hγc0
    rcases morse2D_classify_bounded_complete hγ_lv hγ_bdd with hconst |
      ⟨u₁, u₂, hu₁, hu₂, hbot, htop, _⟩
    · left; rw [mem_odeEquilibriumSet_iff]
      have hder0 := ((isLVCompleteTrajectory_def _ _ _).mp hγ_lv).2 0
      rw [hγ0] at hder0
      exact (hder0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        rw [hconst t, hγ0])).unique (hasDerivAt_const 0 x.1)
    · by_cases hnc : ∃ t₁ t₂, γ t₁ ≠ γ t₂
      · right
        refine ⟨u₁, he.2.2.2.2.2.1 ▸ hu₁, u₂, he.2.2.2.2.2.1 ▸ hu₂, γ, ?_, hγ0⟩
        exact (isODEHeteroclinic_def _ _ _ _ _).mpr
          ⟨fun t ↦ ⟨hγ_mem t, ((isLVCompleteTrajectory_def _ _ _).mp hγ_lv).2 t⟩, hnc, hbot, htop⟩
      · push Not at hnc; left; rw [mem_odeEquilibriumSet_iff]
        have hder0 := ((isLVCompleteTrajectory_def _ _ _).mp hγ_lv).2 0
        rw [hγ0] at hder0
        exact (hder0.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          rw [hnc t 0, hγ0])).unique (hasDerivAt_const 0 x.1)
  · obtain ⟨hγ_tr, hγ_nc, hγ_bot, hγ_top⟩ := (isODEHeteroclinic_def _ _ _ _ _).mp hhet
    have hγ_lv : IsLVCompleteTrajectory morseExample2DA morseExample2DB γ :=
      (isLVCompleteTrajectory_def _ _ _).mpr ⟨fun s ↦ by
        obtain ⟨x, _, hx⟩ := (hγ_tr s).1; exact hx ▸ x.2, fun s ↦ (hγ_tr s).2⟩
    have hγ_bdd : Bornology.IsBounded (Set.range γ) :=
      (((lvGlobalAttractor_isCompactGlobalAttractor hA morseExample2DB).isCompact.image
        continuous_subtype_val).isBounded).subset fun _ ⟨s, hs⟩ ↦ hs ▸ (hγ_tr s).1
    rcases morse2D_classify_bounded_complete hγ_lv hγ_bdd with hconst |
      ⟨v₁, v₂, _, _, hbot', htop', hcase⟩
    · obtain ⟨t₁, t₂, hne⟩ := hγ_nc
      exact absurd ((hconst t₁).trans (hconst t₂).symm) hne
    · have hv₁ : u₁ = v₁ := tendsto_nhds_unique hγ_bot hbot'
      have hv₂ : u₂ = v₂ := tendsto_nhds_unique hγ_top htop'
      rcases hcase with rfl | ⟨hpos, rfl⟩
      · rw [hv₁, hopen0.2 (γ t) (velocity_mem_tangentSubspaceAt_inf (fun s ↦ (hγ_tr s).2)
          (hv₁ ▸ hγ_bot) hγ_top t).1.1, top_sup_eq]
      · rw [hv₂, h2d.2.2.2.2.2.2.2.2 (γ t) (hpos t), sup_top_eq]

end Papers.arxiv_2209_09802
end
