module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-ge Xie, Peng Wang, "Repro Samples
   Method for Finite- and Large-Sample Inferences", arXiv:2206.06421 (v1),
   https://arxiv.org/abs/2206.06421. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.Divisibility
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2206_06421.Defs

import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nuisance Profiling and Candidate Sets (`arXiv:2206.06421v1`, Sections 3.2–3.3)

Sections 3.2–3.3 and Appendix I-B of Min-ge Xie and Peng Wang (`arXiv:2206.06421v1`):
- **Section 3.2 (Eqs. (8)–(10), Lemmas 2–3, Theorem 3)**: profile nuclear mapping, target coverage,
  empirical-depth counterexample (`stdGaussian`) and repaired identity.
- **Section 3.3 (Eqs. (11)–(16), Corollary 3, Condition (N1), Lemma 4 & Theorem 4)**: candidate
  repro sets, reverse-Jensen and Gaussian counterexample to unconditional `(N1)`, repaired `(N1)`,
  exponential miss-probability bounds, and `o_p(e^{-c N})` concentration.
-/

@[expose] public section

namespace Papers.arxiv_2206_06421

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma measureReal_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (s : Set Ω) : μ.real s ≤ 1 :=
  (measureReal_mono (subset_univ s)).trans_eq (by simp)

/-! ### Section 3.2: Profile nuclear mapping and target-parameter confidence sets -/
section NuisanceParameters
variable {Ω Target Nuisance Param U Z T_space : Type*}

/-- Profile minimal confidence level at which `(η, ξ_tilde)` enters `Γ α' (G_z (η, ξ) u)`. -/
noncomputable def profileNu (Γ : ℝ → Z → Set (Target × Nuisance)) (G_z : Target × Nuisance → U → Z)
    (u : U) (η : Target) (ξ ξ_tilde : Nuisance) : ℝ := reproMinLevel Γ (G_z (η, ξ) u) (η, ξ_tilde)

/-- `profileNu` always takes values in `[0, 1]`. -/
lemma profileNu_mem_Icc (Γ : ℝ → Z → Set (Target × Nuisance)) (G_z : Target × Nuisance → U → Z)
    (u : U) (η : Target) (ξ ξ_tilde : Nuisance) : profileNu Γ G_z u η ξ ξ_tilde ∈ Icc (0 : ℝ) 1 :=
  reproMinLevel_mem_Icc Γ (G_z (η, ξ) u) (η, ξ_tilde)

/-- Guarded profile nuclear mapping minimizing `profileNu` over `(θ.1, ξ_tilde) ∈ Θ`. -/
noncomputable def profileNuclearMap (Θ : Set (Target × Nuisance))
    (Γ : ℝ → Z → Set (Target × Nuisance)) (G_z : Target × Nuisance → U → Z) (u : U)
    (θ : Target × Nuisance) : ℝ :=
  sInf (insert (1 : ℝ) {v | ∃ ξ_tilde, (θ.1, ξ_tilde) ∈ Θ ∧ v = profileNu Γ G_z u θ.1 θ.2 ξ_tilde})

private lemma bddBelow_insert_profileSlice (Θ : Set (Target × Nuisance))
    (Γ : ℝ → Z → Set (Target × Nuisance)) (G_z : Target × Nuisance → U → Z) (u : U)
    (θ : Target × Nuisance) : BddBelow (insert (1 : ℝ)
      {v | ∃ ξ_tilde, (θ.1, ξ_tilde) ∈ Θ ∧ v = profileNu Γ G_z u θ.1 θ.2 ξ_tilde}) :=
  ⟨0, fun _ hx ↦ hx.elim (fun h ↦ by linarith)
    fun ⟨ξ_tilde, _, hv⟩ ↦ hv ▸ (profileNu_mem_Icc Γ G_z u θ.1 θ.2 ξ_tilde).1⟩

/-- `profileNuclearMap` always takes values in `[0, 1]`. -/
lemma profileNuclearMap_mem_Icc (Θ : Set (Target × Nuisance)) (Γ : ℝ → Z → Set (Target × Nuisance))
    (G_z : Target × Nuisance → U → Z) (u : U) (θ : Target × Nuisance) :
    profileNuclearMap Θ Γ G_z u θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csInf (insert_nonempty _ _) fun _ hx ↦ hx.elim (fun h ↦ by linarith)
      fun ⟨ξ_tilde, _, hv⟩ ↦ hv ▸ (profileNu_mem_Icc Γ G_z u θ.1 θ.2 ξ_tilde).1,
    csInf_le (bddBelow_insert_profileSlice Θ Γ G_z u θ) (mem_insert 1 _)⟩

/-- Whenever `(θ.1, ξ_tilde) ∈ Θ` is nonempty, `profileNuclearMap` equals the unguarded infimum. -/
lemma profileNuclearMap_eq_sInf {Θ : Set (Target × Nuisance)} (Γ : ℝ → Z → Set (Target × Nuisance))
    (G_z : Target × Nuisance → U → Z) (u : U) {θ : Target × Nuisance}
    (hθ : ∃ ξ_tilde, (θ.1, ξ_tilde) ∈ Θ) : profileNuclearMap Θ Γ G_z u θ =
      sInf {v | ∃ ξ_tilde, (θ.1, ξ_tilde) ∈ Θ ∧ v = profileNu Γ G_z u θ.1 θ.2 ξ_tilde} := by
  let S := {v | ∃ ξ_tilde, (θ.1, ξ_tilde) ∈ Θ ∧ v = profileNu Γ G_z u θ.1 θ.2 ξ_tilde}
  obtain ⟨ξ₀, hξ₀⟩ := hθ; have hbdd : BddBelow S :=
    ⟨0, fun _ ⟨ξ_tilde, _, hv⟩ ↦ hv ▸ (profileNu_mem_Icc Γ G_z u θ.1 θ.2 ξ_tilde).1⟩
  refine le_antisymm (csInf_le_csInf (bddBelow_insert_profileSlice Θ Γ G_z u θ) ⟨_, ξ₀, hξ₀, rfl⟩
    (subset_insert 1 S)) (le_csInf (insert_nonempty 1 S) fun x hx ↦ (mem_insert_iff.mp hx).elim
      (fun h ↦ h ▸ (csInf_le hbdd ⟨ξ₀, hξ₀, rfl⟩).trans
        (profileNu_mem_Icc Γ G_z u θ.1 θ.2 ξ₀).2) (csInf_le hbdd))

/-- For `θ ∈ Θ`, `profileNuclearMap` is bounded above by `profileNu` at `ξ_tilde = θ.2`. -/
lemma profileNuclearMap_le_profileNu_self {Θ : Set (Target × Nuisance)}
    (Γ : ℝ → Z → Set (Target × Nuisance)) (G_z : Target × Nuisance → U → Z) (u : U)
    {θ : Target × Nuisance} (hθ : θ ∈ Θ) :
    profileNuclearMap Θ Γ G_z u θ ≤ profileNu Γ G_z u θ.1 θ.2 θ.2 :=
  csInf_le (bddBelow_insert_profileSlice Θ Γ G_z u θ) (mem_insert_of_mem 1 ⟨θ.2, hθ, rfl⟩)

/-- Target-parameter repro confidence set profiling out the nuisance via `profileNuclearMap`. -/
def nuisanceConfidenceSet (Θ : Set (Target × Nuisance)) (U_set : Set U)
    (Γ : ℝ → Z → Set (Target × Nuisance)) (G_z : Target × Nuisance → U → Z) (α : ℝ) (z_obs : Z) :
    Set Target := {η | ∃ u ∈ U_set, ∃ ξ,
      (η, ξ) ∈ Θ ∧ z_obs = G_z (η, ξ) u ∧ profileNuclearMap Θ Γ G_z u (η, ξ) ≤ α}

/-- Definitional unfolding of `nuisanceConfidenceSet`. -/
lemma nuisanceConfidenceSet_def (Θ : Set (Target × Nuisance)) (U_set : Set U)
    (Γ : ℝ → Z → Set (Target × Nuisance)) (G_z : Target × Nuisance → U → Z) (α : ℝ) (z_obs : Z) :
    nuisanceConfidenceSet Θ U_set Γ G_z α z_obs = {η | ∃ u ∈ U_set, ∃ ξ,
      (η, ξ) ∈ Θ ∧ z_obs = G_z (η, ξ) u ∧ profileNuclearMap Θ Γ G_z u (η, ξ) ≤ α} := rfl

/-- Membership characterization for `nuisanceConfidenceSet`. -/
@[simp, grind =] lemma mem_nuisanceConfidenceSet_iff {Θ : Set (Target × Nuisance)} {U_set : Set U}
    {Γ : ℝ → Z → Set (Target × Nuisance)} {G_z : Target × Nuisance → U → Z} {α : ℝ} {z_obs : Z}
    {η : Target} : η ∈ nuisanceConfidenceSet Θ U_set Γ G_z α z_obs ↔ ∃ u ∈ U_set, ∃ ξ,
      (η, ξ) ∈ Θ ∧ z_obs = G_z (η, ξ) u ∧ profileNuclearMap Θ Γ G_z u (η, ξ) ≤ α := Iff.rfl

/-- `nuisanceConfidenceSet` equals `Prod.fst '' reproConfidenceSet` with `profileNuclearMap`. -/
theorem nuisanceConfidenceSet_eq_fst_image_reproConfidenceSet (Θ : Set (Target × Nuisance))
    (U_set : Set U) (Γ : ℝ → Z → Set (Target × Nuisance)) (G_z : Target × Nuisance → U → Z)
    (α : ℝ) (z_obs : Z) : nuisanceConfidenceSet Θ U_set Γ G_z α z_obs = Prod.fst ''
      reproConfidenceSet Θ U_set G_z (profileNuclearMap Θ Γ G_z) (fun _ ↦ Iic α) z_obs := by
  ext η; simp only [mem_nuisanceConfidenceSet_iff, mem_image, mem_reproConfidenceSet_iff, mem_Iic,
    Prod.exists]; exact ⟨fun ⟨u, hu, ξ, hθ, hz, hp⟩ ↦ ⟨η, ξ, ⟨hθ, u, hu, hz, hp⟩, rfl⟩,
    fun ⟨_, ξ, ⟨hθ, u, hu, hz, hp⟩, rfl⟩ ↦ ⟨u, hu, ξ, hθ, hz, hp⟩⟩

section NuisanceCoverage
variable [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
  {Θ : Set (Target × Nuisance)} {U_set : Set U} {G_z : Target × Nuisance → U → Z}
  {T_a : U → Target × Nuisance → T_space} {B : ℝ → Target × Nuisance → Set T_space}
  {U_rv : Ω → U} {Z_rv : Ω → Z}

/-- Finite-sample sub-uniformity `α ≤ P.real {ω | profileNuclearMap ... ≤ α}` for `α ∈ [0, 1]`. -/
theorem lemma2_profileNuclearMap_coverage {θ : Target × Nuisance} (hθ : θ ∈ Θ)
    (hU : ∀ ω, U_rv ω ∈ U_set) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (hB : α ≤ P.real {ω | T_a (U_rv ω) θ ∈ B α θ}) : α ≤ P.real {ω | profileNuclearMap Θ
      (fun α' ↦ reproConfidenceSet Θ U_set G_z T_a (B α')) G_z (U_rv ω) θ ≤ α} := by
  let Γ := fun α' ↦ reproConfidenceSet Θ U_set G_z T_a (B α')
  rcases eq_or_lt_of_le hα.1 with rfl | hα_pos
  · exact measureReal_nonneg
  rcases eq_or_lt_of_le hα.2 with rfl | hα_lt
  · exact hB.trans (measureReal_mono fun ω _ ↦ (profileNuclearMap_mem_Icc Θ Γ G_z (U_rv ω) θ).2)
  · exact hB.trans (measureReal_mono fun ω hT ↦ (profileNuclearMap_le_profileNu_self Γ G_z (U_rv ω)
      hθ).trans (reproMinLevel_le_of_mem ⟨hα_pos, hα_lt⟩
        (mem_reproConfidenceSet_of_eq hθ (hU ω) rfl hT)))

/-- Finite-sample coverage guarantee `α ≤ P.real {ω | η₀ ∈ nuisanceConfidenceSet ... (Z_rv ω)}`. -/
theorem theorem3_nuisanceConfidenceSet_coverage {η₀ : Target} {ξ₀ : Nuisance} (hθ₀ : (η₀, ξ₀) ∈ Θ)
    (hU : ∀ ω, U_rv ω ∈ U_set) (hZ : ∀ ω, Z_rv ω = G_z (η₀, ξ₀) (U_rv ω))
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hB : α ≤ P.real {ω | T_a (U_rv ω) (η₀, ξ₀) ∈ B α (η₀, ξ₀)}) :
    α ≤ P.real {ω | η₀ ∈ nuisanceConfidenceSet Θ U_set
      (fun α' ↦ reproConfidenceSet Θ U_set G_z T_a (B α')) G_z α (Z_rv ω)} := by
  let Γ := fun α' ↦ reproConfidenceSet Θ U_set G_z T_a (B α')
  refine (measureReal_mem_reproConfidenceSet_ge P hθ₀ hU hZ (B := fun _ ↦ Iic α)
    (T := profileNuclearMap Θ Γ G_z) (lemma2_profileNuclearMap_coverage P hθ₀ hU
      (Ioo_subset_Icc_self hα) hB)).trans (measureReal_mono fun ω hω ↦ ?_)
  change η₀ ∈ nuisanceConfidenceSet Θ U_set Γ G_z α (Z_rv ω)
  rw [nuisanceConfidenceSet_eq_fst_image_reproConfidenceSet]; exact ⟨(η₀, ξ₀), hω, rfl⟩
end NuisanceCoverage

/-! ### Section 3.2, Remark 2.4 & Lemma 3: Empirical depth profiling (counterexample and repair) -/

/-- Monte-Carlo empirical CDF of depth values `D θ (T_a u_s θ)` over a finite sample `V`. -/
noncomputable def empiricalDepthCdf (V : Finset U) (T_a : U → Param → T_space)
    (D : Param → T_space → ℝ) (θ : Param) (s : ℝ) : ℝ :=
  ((V.filter fun u_s ↦ D θ (T_a u_s θ) ≤ s).card : ℝ) / (V.card : ℝ)

/-- Definitional unfolding of `empiricalDepthCdf`. -/
lemma empiricalDepthCdf_def (V : Finset U) (T_a : U → Param → T_space)
    (D : Param → T_space → ℝ) (θ : Param) (s : ℝ) :
    empiricalDepthCdf V T_a D θ s =
      ((V.filter fun u_s ↦ D θ (T_a u_s θ) ≤ s).card : ℝ) / (V.card : ℝ) := rfl

/-- For any nonempty Monte-Carlo sample `V`, `empiricalDepthCdf` takes values in `[0, 1]`. -/
lemma empiricalDepthCdf_mem_Icc {V : Finset U} (hV : V.Nonempty) (T_a : U → Param → T_space)
    (D : Param → T_space → ℝ) (θ : Param) (s : ℝ) :
    empiricalDepthCdf V T_a D θ s ∈ Icc (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV.card_pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
    (div_le_one hpos).mpr (by exact_mod_cast Finset.card_filter_le V _)⟩

/-- Empirical central depth region `{t | 1 - α ≤ empiricalDepthCdf V T_a D θ (D θ t)}`. -/
def empiricalDepthRegion (V : Finset U) (T_a : U → Param → T_space) (D : Param → T_space → ℝ)
    (α : ℝ) (θ : Param) : Set T_space := {t | 1 - α ≤ empiricalDepthCdf V T_a D θ (D θ t)}

/-- Membership characterization for `empiricalDepthRegion`. -/
@[simp, grind =] lemma mem_empiricalDepthRegion_iff {V : Finset U} {T_a : U → Param → T_space}
    {D : Param → T_space → ℝ} {α : ℝ} {θ : Param} {t : T_space} :
    t ∈ empiricalDepthRegion V T_a D α θ ↔ 1 - α ≤ empiricalDepthCdf V T_a D θ (D θ t) := Iff.rfl

/-- 2D `stdGaussian` location counterexample where `profileNu = 1` while printed RHS equals `0`. -/
theorem lemma3_printed_formula_counterexample :
    let E2 := EuclideanSpace ℝ (Fin 2); let P : Measure E2 := stdGaussian E2
    let G_z : ℝ × ℝ → E2 → E2 := fun θ u ↦ WithLp.toLp 2 ![θ.1 + u 0, θ.2 + u 1]
    let T_a : E2 → ℝ × ℝ → E2 := fun u _ ↦ u; let D : ℝ × ℝ → E2 → ℝ := fun _ t ↦ 1 / (1 + ‖t‖ ^ 2)
    let V : Finset E2 := {0, EuclideanSpace.single 1 1}
    let Γ := fun α' ↦ reproConfidenceSet univ univ G_z T_a (empiricalDepthRegion V T_a D α')
    IsProbabilityMeasure P ∧ V.Nonempty ∧ profileNu Γ G_z 0 0 0 10 = 1 ∧
      sInf (insert (1 : ℝ) ((fun u_star ↦
          1 - empiricalDepthCdf V T_a D (0, 10) (D (0, 10) (T_a u_star (0, 10)))) ''
        {u_star ∈ (univ : Set E2) | G_z (0, 10) u_star = G_z (0, 10) 0})) = 0 := by
  intro E2 P G_z T_a D V Γ; let e₁ : E2 := EuclideanSpace.single 1 1
  have he1_ne : (0 : E2) ≠ e₁ := fun h ↦ by simpa [e₁] using congr_arg (fun v : E2 ↦ v 1) h
  have he1_sq : ‖e₁‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁]
  refine ⟨inferInstance, ⟨0, by simp [V]⟩, ?_, ?_⟩
  · refine reproMinLevel_eq_one_of_forall_notMem fun α' hα' ⟨_, u_star, _, hz, hdepth⟩ ↦ ?_
    have hc0 := congr_arg (fun v : E2 ↦ v 0) hz; have hc1 := congr_arg (fun v : E2 ↦ v 1) hz
    simp [G_z] at hc0 hc1
    have hD_ustar : D (0, 10) (T_a u_star (0, 10)) = 1 / 101 := by
      dsimp [D, T_a]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        show u_star 0 = 0 by linarith, show u_star 1 = -10 by linarith]; norm_num
    have hfilt : (V.filter fun u_s ↦ D (0, 10) (T_a u_s (0, 10)) ≤ 1 / 101) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro u_s hus
      rcases Finset.mem_insert.mp hus with rfl | hus1
      · dsimp [D, T_a]; rw [norm_zero]; norm_num
      · rw [Finset.mem_singleton.mp hus1]; dsimp [D, T_a]; rw [he1_sq]; norm_num
    rw [mem_empiricalDepthRegion_iff, empiricalDepthCdf, hD_ustar, hfilt] at hdepth
    simp only [Finset.card_empty, CharP.cast_eq_zero, zero_div] at hdepth; linarith [hα'.2]
  · have hset : {u_star ∈ (univ : Set E2) | G_z (0, 10) u_star = G_z (0, 10) 0} = {0} := by
      ext u_star; simp only [mem_univ, true_and, mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩; ext i; fin_cases i
      · have h0 := congr_arg (fun v : E2 ↦ v 0) h; simp [G_z] at h0; simpa using h0
      · have h1 := congr_arg (fun v : E2 ↦ v 1) h; simp [G_z] at h1; simpa using h1
    have hfilt0 : (V.filter fun u_s ↦ D (0, 10) (T_a u_s (0, 10)) ≤ 1) = V :=
      Finset.filter_eq_self.mpr fun u_s _ ↦ by
        dsimp [D, T_a]; exact (div_le_one (by positivity)).mpr (by linarith [sq_nonneg ‖u_s‖])
    have hcdf0 : empiricalDepthCdf V T_a D (0, 10) (D (0, 10) (T_a 0 (0, 10))) = 1 := by
      rw [show D (0, 10) (T_a 0 (0, 10)) = 1 by dsimp [D, T_a]; rw [norm_zero]; norm_num,
        empiricalDepthCdf, hfilt0, Finset.card_pair he1_ne]; norm_num
    rw [hset, image_singleton, hcdf0, sub_self]
    exact le_antisymm (csInf_le ⟨0, fun x hx ↦ by rcases hx with rfl | rfl <;> linarith⟩
      (mem_insert_of_mem 1 rfl))
      (le_csInf (insert_nonempty _ _) fun x hx ↦ by rcases hx with rfl | rfl <;> linarith)

/-- Repaired empirical-depth formula for `profileNu` under `G_z (η, ξ_tilde) u* = G_z (η, ξ) u`. -/
theorem lemma3_profileNu_empiricalDepth_eq {Θ : Set (Target × Nuisance)} {U_set : Set U}
    {G_z : Target × Nuisance → U → Z} {T_a : U → Target × Nuisance → T_space}
    {D : Target × Nuisance → T_space → ℝ} {V : Finset U} (hV : V.Nonempty)
    {η : Target} {ξ ξ_tilde : Nuisance} (hθ_tilde : (η, ξ_tilde) ∈ Θ) (u : U) :
    profileNu (fun α' ↦ reproConfidenceSet Θ U_set G_z T_a (empiricalDepthRegion V T_a D α'))
      G_z u η ξ ξ_tilde = sInf (insert (1 : ℝ) ((fun u_star ↦
        1 - empiricalDepthCdf V T_a D (η, ξ_tilde) (D (η, ξ_tilde) (T_a u_star (η, ξ_tilde)))) ''
        {u_star ∈ U_set | G_z (η, ξ_tilde) u_star = G_z (η, ξ) u})) := by
  let A := {u_star ∈ U_set | G_z (η, ξ_tilde) u_star = G_z (η, ξ) u}; let c : U → ℝ := fun u_star ↦
    1 - empiricalDepthCdf V T_a D (η, ξ_tilde) (D (η, ξ_tilde) (T_a u_star (η, ξ_tilde)))
  have hc_Icc : ∀ u_star, c u_star ∈ Icc (0 : ℝ) 1 := fun u_star ↦ by
    have hm := empiricalDepthCdf_mem_Icc hV T_a D (η, ξ_tilde)
      (D (η, ξ_tilde) (T_a u_star (η, ξ_tilde))); exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  let S_lhs : Set ℝ := insert (1 : ℝ) {α' ∈ Ioo (0 : ℝ) 1 | (η, ξ_tilde) ∈
    reproConfidenceSet Θ U_set G_z T_a (empiricalDepthRegion V T_a D α') (G_z (η, ξ) u)}
  have hbdd_lhs : BddBelow S_lhs := ⟨0, fun _ hx ↦ hx.elim (fun h ↦ by linarith) fun h ↦ h.1.1.le⟩
  have hbdd_rhs : BddBelow (insert (1 : ℝ) (c '' A)) :=
    ⟨0, fun _ hx ↦ hx.elim (fun h ↦ by linarith) fun ⟨u_star, _, hcu⟩ ↦ hcu ▸ (hc_Icc u_star).1⟩
  change sInf S_lhs = sInf (insert (1 : ℝ) (c '' A))
  refine le_antisymm (le_csInf (insert_nonempty _ _) fun y hy ↦ ?_)
    (le_csInf (insert_nonempty _ _) fun α' hα' ↦ ?_)
  · rcases mem_insert_iff.mp hy with rfl | ⟨u_star, huA, rfl⟩
    · exact csInf_le hbdd_lhs (mem_insert 1 _)
    · rcases eq_or_lt_of_le (hc_Icc u_star).2 with hcu1 | hcu_lt
      · exact hcu1 ▸ csInf_le hbdd_lhs (mem_insert 1 _)
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        let α' : ℝ := (c u_star + min 1 (c u_star + ε)) / 2
        have hα'_Ioo : α' ∈ Ioo (0 : ℝ) 1 := ⟨by have := (hc_Icc u_star).1; positivity,
          by dsimp [α']; linarith [min_le_left 1 (c u_star + ε)]⟩
        have hcu_le : c u_star ≤ α' := by
          dsimp [α']; linarith [lt_min hcu_lt (lt_add_of_pos_right (c u_star) hε)]
        exact (csInf_le hbdd_lhs (mem_insert_of_mem 1 ⟨hα'_Ioo, hθ_tilde, u_star, huA.1, huA.2.symm,
          mem_empiricalDepthRegion_iff.mpr (by dsimp [c] at hcu_le; linarith)⟩)).trans_lt
          (by dsimp [α']; linarith [min_le_right 1 (c u_star + ε)])
  · rcases mem_insert_iff.mp hα' with rfl | ⟨_, _, u_star, hu, hz, hdepth⟩
    · exact csInf_le hbdd_rhs (mem_insert 1 _)
    · rw [mem_empiricalDepthRegion_iff] at hdepth
      exact (csInf_le hbdd_rhs (mem_insert_of_mem 1 ⟨u_star, ⟨hu, hz.symm⟩, rfl⟩)).trans
        (by dsimp [c]; linarith)
end NuisanceParameters

/-! ### Section 3.3: Data-dependent candidate sets and Corollary 3 -/
section CandidateConfidenceSet
variable {Ω Param U Z T_space : Type*}

/-- Candidate-restricted repro confidence set `Θ_hat z_obs ∩ reproConfidenceSet ... z_obs`. -/
def candidateReproConfidenceSet (Θ_hat : Z → Set Param) (Θ : Set Param) (U_set : Set U)
    (G_z : Param → U → Z) (T : U → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    Set Param := Θ_hat z_obs ∩ reproConfidenceSet Θ U_set G_z T B z_obs

/-- Definitional unfolding of `candidateReproConfidenceSet`. -/
lemma candidateReproConfidenceSet_def (Θ_hat : Z → Set Param) (Θ : Set Param) (U_set : Set U)
    (G_z : Param → U → Z) (T : U → Param → T_space) (B : Param → Set T_space) (z_obs : Z) :
    candidateReproConfidenceSet Θ_hat Θ U_set G_z T B z_obs =
      Θ_hat z_obs ∩ reproConfidenceSet Θ U_set G_z T B z_obs := rfl

/-- Membership characterization for `candidateReproConfidenceSet`. -/
@[simp, grind =] lemma mem_candidateReproConfidenceSet_iff {Θ_hat : Z → Set Param} {Θ : Set Param}
    {U_set : Set U} {G_z : Param → U → Z} {T : U → Param → T_space} {B : Param → Set T_space}
    {z_obs : Z} {θ : Param} : θ ∈ candidateReproConfidenceSet Θ_hat Θ U_set G_z T B z_obs ↔
      θ ∈ Θ_hat z_obs ∧ θ ∈ Θ ∧ ∃ u ∈ U_set, z_obs = G_z θ u ∧ T u θ ∈ B θ := Iff.rfl

section Corollary3FiniteSample
variable [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
  {Θ_hat : Z → Set Param} {Θ : Set Param} {U_set : Set U} {G_z : Param → U → Z}
  {T : U → Param → T_space} {B : Param → Set T_space} {U_rv : Ω → U} {Z_rv : Ω → Z}

/-- Coverage lower bound for `candidateReproConfidenceSet` under a.e. model validity. -/
theorem corollary3_candidate_coverage_sub_ae {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hmodel : ∀ᵐ ω ∂P, U_rv ω ∈ U_set ∧ Z_rv ω = G_z θ₀ (U_rv ω)) {α : ℝ}
    (hB : α ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B θ₀}) : α - P.real {ω | θ₀ ∉ Θ_hat (Z_rv ω)} ≤
      P.real {ω | θ₀ ∈ candidateReproConfidenceSet Θ_hat Θ U_set G_z T B (Z_rv ω)} := by
  let E := {ω | θ₀ ∈ reproConfidenceSet Θ U_set G_z T B (Z_rv ω)}
  let C := {ω | θ₀ ∈ Θ_hat (Z_rv ω)}
  have hcov : α ≤ P.real E := measureReal_mem_reproConfidenceSet_ge_ae P hθ₀ hmodel hB
  have hsub : E ⊆ (C ∩ E) ∪ Cᶜ := fun ω hE ↦
    by_cases (fun hC : ω ∈ C ↦ Or.inl ⟨hC, hE⟩) (fun hnC ↦ Or.inr hnC)
  have hunion : P.real E ≤ P.real (C ∩ E) + P.real Cᶜ := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
    exact ENNReal.toReal_mono (by finiteness) ((measure_mono hsub).trans (measure_union_le _ _))
  change α - P.real Cᶜ ≤ P.real (C ∩ E); linarith

/-- Non-asymptotic coverage lower bound for `candidateReproConfidenceSet` without measurability. -/
theorem corollary3_candidate_coverage_sub {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ) (hU : ∀ ω, U_rv ω ∈ U_set)
    (hZ : ∀ ω, Z_rv ω = G_z θ₀ (U_rv ω)) {α : ℝ} (hB : α ≤ P.real {ω | T (U_rv ω) θ₀ ∈ B θ₀}) :
    α - P.real {ω | θ₀ ∉ Θ_hat (Z_rv ω)} ≤
      P.real {ω | θ₀ ∈ candidateReproConfidenceSet Θ_hat Θ U_set G_z T B (Z_rv ω)} :=
  corollary3_candidate_coverage_sub_ae P hθ₀ (Eventually.of_forall fun ω ↦ ⟨hU ω, hZ ω⟩) hB
end Corollary3FiniteSample

/-- Asymptotic `α - o(δ')` coverage of `candidateReproConfidenceSet` along an arbitrary filter. -/
theorem corollary3_candidate_approx_coverage {ι : Type*} {Ω_i U_i Z_i T_i : ι → Type*}
    [∀ i, MeasurableSpace (Ω_i i)] (P : ∀ i, Measure (Ω_i i)) [∀ i, IsProbabilityMeasure (P i)]
    {l : Filter ι} {δ' : ι → ℝ} {Θ : Set Param} {Θ_hat : ∀ i, Z_i i → Set Param}
    {U_set : ∀ i, Set (U_i i)} {G_z : ∀ i, Param → U_i i → Z_i i}
    {T : ∀ i, U_i i → Param → T_i i} {B : ∀ i, Param → Set (T_i i)}
    {U_rv : ∀ i, Ω_i i → U_i i} {Z_rv : ∀ i, Ω_i i → Z_i i} {θ₀ : Param} (hθ₀ : θ₀ ∈ Θ)
    (hU : ∀ i ω, U_rv i ω ∈ U_set i) (hZ : ∀ i ω, Z_rv i ω = G_z i θ₀ (U_rv i ω))
    {α : ℝ} (hB : ∀ i, α ≤ (P i).real {ω | T i (U_rv i ω) θ₀ ∈ B i θ₀})
    (hm : ∀ i, NullMeasurableSet {ω | θ₀ ∈ Θ_hat i (Z_rv i ω)} (P i))
    (hcand : (fun i ↦ 1 - (P i).real {ω | θ₀ ∈ Θ_hat i (Z_rv i ω)}) =o[l] δ') :
    ∃ r : ι → ℝ, r =o[l] δ' ∧ ∀ i, α - r i ≤ (P i).real {ω |
      θ₀ ∈ candidateReproConfidenceSet (Θ_hat i) Θ (U_set i) (G_z i) (T i) (B i) (Z_rv i ω)} :=
  ⟨fun i ↦ 1 - (P i).real {ω | θ₀ ∈ Θ_hat i (Z_rv i ω)}, hcand, fun i ↦ by
    dsimp only; rw [← probReal_compl_eq_one_sub₀ (hm i)]
    exact corollary3_candidate_coverage_sub (P i) hθ₀ (hU i) (hZ i) (hB i)⟩
end CandidateConfidenceSet
/-! ### Section 3.3: Discrete candidate sets, Condition (N1), Lemma 4 & Theorem 4 -/
section DiscreteCandidateTheory
variable {DiscreteParam Nuisance U Z T_space : Type*}

/-- Profiled data-discrepancy loss `⨅ ξ : Nuisance, L z_obs (G_z (κ, ξ) u_star)`. -/
noncomputable def profileLoss (L : Z → Z → ℝ) (G_z : DiscreteParam × Nuisance → U → Z)
    (z_obs : Z) (u_star : U) (κ : DiscreteParam) : ℝ := ⨅ ξ, L z_obs (G_z (κ, ξ) u_star)

/-- Zero value and global optimality of `profileLoss` at `(κ₀, u_rel)` when `L` is nonnegative. -/
lemma profileLoss_self_eq_zero {L : Z → Z → ℝ} {G_z : DiscreteParam × Nuisance → U → Z}
    {z_obs : Z} {κ₀ : DiscreteParam} {ξ₀ : Nuisance} {u_rel : U}
    (hz : z_obs = G_z (κ₀, ξ₀) u_rel) (hzero : L z_obs z_obs = 0) (hnonneg : ∀ z', 0 ≤ L z_obs z') :
    profileLoss L G_z z_obs u_rel κ₀ = 0 ∧
      ∀ κ : DiscreteParam, profileLoss L G_z z_obs u_rel κ₀ ≤ profileLoss L G_z z_obs u_rel κ := by
  have : Nonempty Nuisance := ⟨ξ₀⟩
  have hge : ∀ κ, 0 ≤ profileLoss L G_z z_obs u_rel κ := fun _ ↦ le_ciInf fun _ ↦ hnonneg _
  have hbdd : BddBelow (range fun ξ ↦ L z_obs (G_z (κ₀, ξ) u_rel)) :=
    ⟨0, by rintro _ ⟨_, rfl⟩; exact hnonneg _⟩
  have heq0 : profileLoss L G_z z_obs u_rel κ₀ = 0 :=
    le_antisymm ((ciInf_le hbdd ξ₀).trans_eq (by rw [← hz, hzero])) (hge κ₀)
  exact ⟨heq0, fun κ ↦ heq0 ▸ hge κ⟩

/-- Monte-Carlo candidate set of global minimizers of `profileLoss` across `v : Fin N → U`. -/
def lossCandidateSet (L : Z → Z → ℝ) (G_z : DiscreteParam × Nuisance → U → Z)
    (z_obs : Z) (N : ℕ) (v : Fin N → U) : Set DiscreteParam :=
  {κ | ∃ j : Fin N, ∀ κ', profileLoss L G_z z_obs (v j) κ ≤ profileLoss L G_z z_obs (v j) κ'}

/-- Membership characterization for `lossCandidateSet`. -/
@[simp, grind =] lemma mem_lossCandidateSet_iff {L : Z → Z → ℝ}
    {G_z : DiscreteParam × Nuisance → U → Z} {z_obs : Z} {N : ℕ} {v : Fin N → U}
    {κ : DiscreteParam} : κ ∈ lossCandidateSet L G_z z_obs N v ↔ ∃ j : Fin N,
      ∀ κ', profileLoss L G_z z_obs (v j) κ ≤ profileLoss L G_z z_obs (v j) κ' := Iff.rfl

/-- Selector-based Monte-Carlo discrete candidate set `{κ_hat z_obs (v j) | j : Fin N}`. -/
def selectorCandidateSet (κ_hat : Z → U → DiscreteParam) (z_obs : Z)
    (N : ℕ) (v : Fin N → U) : Set DiscreteParam := range fun j : Fin N ↦ κ_hat z_obs (v j)

/-- Membership characterization for `selectorCandidateSet`. -/
@[simp, grind =] lemma mem_selectorCandidateSet_iff {κ_hat : Z → U → DiscreteParam} {z_obs : Z}
    {N : ℕ} {v : Fin N → U} {κ : DiscreteParam} :
    κ ∈ selectorCandidateSet κ_hat z_obs N v ↔ ∃ j : Fin N, κ_hat z_obs (v j) = κ := Iff.rfl

/-- Global profile-loss minimization property for a discrete selector `κ_hat`. -/
def IsLossMinimizerSelector (L : Z → Z → ℝ) (G_z : DiscreteParam × Nuisance → U → Z)
    (κ_hat : Z → U → DiscreteParam) : Prop := ∀ z_obs u_star κ',
  profileLoss L G_z z_obs u_star (κ_hat z_obs u_star) ≤ profileLoss L G_z z_obs u_star κ'

/-- Every global-minimizer selector produces a subset of `lossCandidateSet`. -/
lemma selectorCandidateSet_subset_lossCandidateSet {L : Z → Z → ℝ}
    {G_z : DiscreteParam × Nuisance → U → Z} {κ_hat : Z → U → DiscreteParam}
    (hsel : IsLossMinimizerSelector L G_z κ_hat) (z_obs : Z) (N : ℕ) (v : Fin N → U) :
    selectorCandidateSet κ_hat z_obs N v ⊆ lossCandidateSet L G_z z_obs N v :=
  fun _ ⟨j, hj⟩ ↦ ⟨j, fun κ' ↦ hj ▸ hsel z_obs (v j) κ'⟩

/-! #### Unconditional vs. conditional neighborhood probability in Condition (N1) & Lemma 4 -/

/-- Unconditional joint-probability neighborhood condition on `(μ_U.prod μ_U)`. -/
structure UnconditionalConditionN1 [MeasurableSpace U] (μ_U : Measure U)
    (G_z : DiscreteParam × Nuisance → U → Z) (L : Z → Z → ℝ) (κ₀ : DiscreteParam) (ξ₀ : Nuisance)
    (S_N : U → Set U) (P_N : ℝ) : Prop where
  /-- Strictly positive joint hit probability lower bound `P_N`. -/
  pos : 0 < P_N
  /-- Joint measurability of the neighborhood relation `u_star ∈ S_N u`. -/
  measurableSet_rel : MeasurableSet {p : U × U | p.2 ∈ S_N p.1}
  /-- Unconditional joint lower bound `P_N ≤ P_{(U, U*)}(U* ∈ S_N(U))`. -/
  joint_prob_ge : P_N ≤ (μ_U.prod μ_U).real {p : U × U | p.2 ∈ S_N p.1}
  /-- Strict global optimality of `κ₀` for `profileLoss` whenever `u_star ∈ S_N u`. -/
  strict_min : ∀ u u_star, u_star ∈ S_N u → ∀ κ, κ ≠ κ₀ →
    profileLoss L G_z (G_z (κ₀, ξ₀) u) u_star κ₀ < profileLoss L G_z (G_z (κ₀, ξ₀) u) u_star κ

/-- Repaired conditional neighborhood condition requiring `∀ᵐ u ∂μ_U, P_N ≤ μ_U.real (S_N u)`. -/
structure ConditionN1 [MeasurableSpace U] (μ_U : Measure U)
    (G_z : DiscreteParam × Nuisance → U → Z) (L : Z → Z → ℝ) (κ₀ : DiscreteParam) (ξ₀ : Nuisance)
    (S_N : U → Set U) (P_N : ℝ) : Prop where
  /-- Strictly positive conditional hit probability lower bound `P_N`. -/
  pos : 0 < P_N
  /-- Joint measurability of the neighborhood relation `u_star ∈ S_N u`. -/
  measurableSet_rel : MeasurableSet {p : U × U | p.2 ∈ S_N p.1}
  /-- Almost-sure conditional lower bound `P_N ≤ P_{U*}(U* ∈ S_N(u))` across `u ~ μ_U`. -/
  cond_prob_ge : ∀ᵐ u ∂μ_U, P_N ≤ μ_U.real (S_N u)
  /-- Strict global optimality of `κ₀` for `profileLoss` whenever `u_star ∈ S_N u`. -/
  strict_min : ∀ u u_star, u_star ∈ S_N u → ∀ κ, κ ≠ κ₀ →
    profileLoss L G_z (G_z (κ₀, ξ₀) u) u_star κ₀ < profileLoss L G_z (G_z (κ₀, ξ₀) u) u_star κ

/-- Stochastic little-o predicate `X = o_p(r)` across sample spaces `(Ω k, μ k)` along `l`. -/
def IsLittleOInProbability {ι : Type*} {Ω : ι → Type*} [∀ k, MeasurableSpace (Ω k)]
    (l : Filter ι) (μ : ∀ k, Measure (Ω k)) (X : ∀ k, Ω k → ℝ) (r : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun k ↦ (μ k).real {ω | ε * |r k| ≤ |X k ω|}) l (𝓝 0)

/-- Equivalence between `IsLittleOInProbability` and `ProbabilityTheory.TendstoRelInProbability`. -/
theorem isLittleOInProbability_iff_tendstoRelInProbability {ι Ω : Type*} [MeasurableSpace Ω]
    (l : Filter ι) (μ : ι → Measure Ω) (X : ι → Ω → ℝ) (r : ι → ℝ) :
    IsLittleOInProbability l μ X r ↔ ProbabilityTheory.TendstoRelInProbability l μ
      (fun k ω ↦ X k ω + r k) (fun k _ ↦ r k) := by
  simp [IsLittleOInProbability, ProbabilityTheory.tendstoRelInProbability_iff]

/-- Conditional probability `P_{U | 𝒱_c}{κ₀ ∈ lossCandidateSet ...}` given `v : Fin N → U`. -/
noncomputable def condCandProb [MeasurableSpace U] (μ_U : Measure U) (L : Z → Z → ℝ)
    (G_z : DiscreteParam × Nuisance → U → Z) (κ₀ : DiscreteParam) (ξ₀ : Nuisance)
    (N : ℕ) (v : Fin N → U) : ℝ := μ_U.real {u | κ₀ ∈ lossCandidateSet L G_z (G_z (κ₀, ξ₀) u) N v}

/-- Conditional coverage probability `P_{U | 𝒱_c}{(κ₀, ξ₀) ∈ candidateReproConfidenceSet ...}`. -/
noncomputable def condScreenedCov [MeasurableSpace U] (μ_U : Measure U)
    (Θ : Set (DiscreteParam × Nuisance)) (U_set : Set U) (L : Z → Z → ℝ)
    (G_z : DiscreteParam × Nuisance → U → Z) (T : U → DiscreteParam × Nuisance → T_space)
    (B : DiscreteParam × Nuisance → Set T_space) (κ₀ : DiscreteParam) (ξ₀ : Nuisance)
    (N : ℕ) (v : Fin N → U) : ℝ := μ_U.real {u | (κ₀, ξ₀) ∈ candidateReproConfidenceSet
      (fun z ↦ Prod.fst ⁻¹' lossCandidateSet L G_z z N v) Θ U_set G_z T B (G_z (κ₀, ξ₀) u)}

/-- Non-strict global optimality of `κ₀` on `S_N u` derived from `ConditionN1`. -/
lemma ConditionN1.profileLoss_le [MeasurableSpace U] {μ_U : Measure U}
    {G_z : DiscreteParam × Nuisance → U → Z} {L : Z → Z → ℝ} {κ₀ : DiscreteParam} {ξ₀ : Nuisance}
    {S_N : U → Set U} {P_N : ℝ} (h : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N)
    {u u_star : U} (hu : u_star ∈ S_N u) (κ : DiscreteParam) :
    profileLoss L G_z (G_z (κ₀, ξ₀) u) u_star κ₀ ≤ profileLoss L G_z (G_z (κ₀, ξ₀) u) u_star κ :=
  (eq_or_ne κ κ₀).elim (fun heq ↦ heq ▸ le_rfl) fun hne ↦ (h.strict_min u u_star hu κ hne).le

private lemma hasLaw_prefix_pi {Ω_MC : Type*} [MeasurableSpace Ω_MC] [MeasurableSpace U]
    {P_MC : Measure Ω_MC} {μ_U : Measure U} {V_mc : ℕ → Ω_MC → U} (hindep : iIndepFun V_mc P_MC)
    (hlaw : ∀ k, HasLaw (V_mc k) μ_U P_MC) (N : ℕ) :
    HasLaw (fun ω (j : Fin N) ↦ V_mc j ω) (Measure.pi fun _ : Fin N ↦ μ_U) P_MC :=
  iIndepFun.hasLaw_pi (fun j ↦ hlaw j) (iIndepFun.precomp (Fin.val_injective (n := N)) hindep)

private noncomputable def condMissUpper [MeasurableSpace U] (μ_U : Measure U) (S_N : U → Set U)
    (N : ℕ) (v : Fin N → U) : ℝ := μ_U.real {u | ∀ j : Fin N, v j ∉ S_N u}

section MeasureBounds
variable [MeasurableSpace U] (μ_U : Measure U) [IsProbabilityMeasure μ_U]
  {G_z : DiscreteParam × Nuisance → U → Z} {L : Z → Z → ℝ} {κ₀ : DiscreteParam} {ξ₀ : Nuisance}
  {S_N : U → Set U} {P_N : ℝ} {Θ : Set (DiscreteParam × Nuisance)} {U_set : Set U}
  {T : U → DiscreteParam × Nuisance → T_space} {B : DiscreteParam × Nuisance → Set T_space}

private lemma prod_real_eq_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set (α × β)} (hs : MeasurableSet s) : Measurable (fun a ↦ ν.real (Prod.mk a ⁻¹' s)) ∧
      Integrable (fun a ↦ ν.real (Prod.mk a ⁻¹' s)) μ ∧
      (μ.prod ν).real s = ∫ a, ν.real (Prod.mk a ⁻¹' s) ∂μ := by
  have hm : Measurable (fun a ↦ ν.real (Prod.mk a ⁻¹' s)) :=
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left hs)
  have hi : Integrable (fun a ↦ ν.real (Prod.mk a ⁻¹' s)) μ := Integrable.of_mem_Icc 0 1
    hm.aemeasurable (Eventually.of_forall fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one ν _⟩)
  have hl : (μ.prod ν) s = ENNReal.ofReal (∫ a, ν.real (Prod.mk a ⁻¹' s) ∂μ) := by
    rw [Measure.prod_apply hs, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)]
    exact lintegral_congr fun _ ↦ (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  exact ⟨hm, hi, by
    rw [measureReal_def, hl, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]⟩

private lemma measurableSet_missTuple (hS : MeasurableSet {p : U × U | p.2 ∈ S_N p.1}) (N : ℕ) :
    MeasurableSet {p : U × (Fin N → U) | ∀ j : Fin N, p.2 j ∉ S_N p.1} := by
  have heq : {p : U × (Fin N → U) | ∀ j, p.2 j ∉ S_N p.1} = ⋂ j : Fin N,
      (fun p : U × (Fin N → U) ↦ (p.1, p.2 j)) ⁻¹' {q : U × U | q.2 ∈ S_N q.1}ᶜ := by ext p; simp
  exact heq ▸ MeasurableSet.iInter fun j ↦
    hS.compl.preimage (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))

private lemma prod_real_missTuple_eq_integral
    (hS : MeasurableSet {p : U × U | p.2 ∈ S_N p.1}) (N : ℕ) :
    Integrable (fun u ↦ (1 - μ_U.real (S_N u)) ^ N) μ_U ∧ (μ_U.prod (Measure.pi fun _ : Fin N ↦
      μ_U)).real {p : U × (Fin N → U) | ∀ j : Fin N, p.2 j ∉ S_N p.1} =
      ∫ u, (1 - μ_U.real (S_N u)) ^ N ∂μ_U := by
  obtain ⟨_, hi, heq⟩ := prod_real_eq_integral μ_U (Measure.pi fun _ : Fin N ↦ μ_U)
    (measurableSet_missTuple hS N)
  have hcongr : (fun u ↦ (Measure.pi fun _ : Fin N ↦ μ_U).real
      (Prod.mk u ⁻¹' {p : U × (Fin N → U) | ∀ j : Fin N, p.2 j ∉ S_N p.1})) =
      fun u ↦ (1 - μ_U.real (S_N u)) ^ N := funext fun u ↦ by
    have hSm : MeasurableSet (S_N u) := hS.preimage measurable_prodMk_left
    have hpre : Prod.mk u ⁻¹' {p : U × (Fin N → U) | ∀ j : Fin N, p.2 j ∉ S_N p.1} =
        univ.pi fun _ : Fin N ↦ (S_N u)ᶜ := by ext v; simp
    rw [hpre, measureReal_def, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
    rw [← measureReal_def, probReal_compl_eq_one_sub hSm]
  exact ⟨hcongr ▸ hi, heq.trans (by rw [hcongr])⟩

/-- Reverse Jensen bound `(1 - P(U* ∈ S_N(U)))^N ≤ P(∀ j, U*_j ∉ S_N(U))` via `ConvexOn`. -/
theorem jensen_reverse_miss_prob_ge (hS : MeasurableSet {p : U × U | p.2 ∈ S_N p.1}) (N : ℕ) :
    (1 - (μ_U.prod μ_U).real {p : U × U | p.2 ∈ S_N p.1}) ^ N ≤ (μ_U.prod (Measure.pi fun _ :
      Fin N ↦ μ_U)).real {p : U × (Fin N → U) | ∀ j : Fin N, p.2 j ∉ S_N p.1} := by
  obtain ⟨_, hf_int, hrel_eq⟩ := prod_real_eq_integral μ_U μ_U hS
  obtain ⟨hgf_int, hmiss_eq⟩ := prod_real_missTuple_eq_integral μ_U hS N; rw [hrel_eq, hmiss_eq]
  have hg_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun x ↦ (1 - x) ^ N) := ⟨convex_Icc 0 1,
    fun x hx y hy a b ha hb hab ↦ by
      simp only [smul_eq_mul]; rw [show 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) by linarith]
      exact (convexOn_pow N).2 (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2) ha hb hab⟩
  exact hg_conv.map_integral_le (Continuous.continuousOn (by fun_prop)) isClosed_Icc
    (Eventually.of_forall fun u ↦ ⟨measureReal_nonneg, measureReal_le_one μ_U (S_N u)⟩)
    hf_int hgf_int

/-- Under `IsProbabilityMeasure μ_U`, `ConditionN1` implies `P_N ≤ 1` and the joint bound. -/
lemma ConditionN1.toUnconditionalConditionN1 (h : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N) :
    P_N ≤ 1 ∧ UnconditionalConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N := by
  obtain ⟨_, hi, heq⟩ := prod_real_eq_integral μ_U μ_U h.measurableSet_rel
  have hjoint : P_N ≤ (μ_U.prod μ_U).real {p : U × U | p.2 ∈ S_N p.1} := by
    rw [heq]; simpa using integral_mono_ae (integrable_const P_N) hi h.cond_prob_ge
  exact ⟨hjoint.trans (measureReal_le_one _ _), ⟨h.pos, h.measurableSet_rel, hjoint, h.strict_min⟩⟩

private lemma missTuple_prob_le_pow (h : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N) (N : ℕ) :
    (μ_U.prod (Measure.pi fun _ : Fin N ↦ μ_U)).real
        {p : U × (Fin N → U) | ∀ j : Fin N, p.2 j ∉ S_N p.1} ≤ (1 - P_N) ^ N := by
  obtain ⟨hi, heq⟩ := prod_real_missTuple_eq_integral μ_U h.measurableSet_rel N; rw [heq]
  simpa using integral_mono_ae hi (integrable_const _) (h.cond_prob_ge.mono fun u hu ↦
    pow_le_pow_left₀ (by linarith [measureReal_le_one μ_U (S_N u)]) (by linarith) N)

/-- Exponential joint miss-probability bound `(1 - P_N) ^ N` for `lossCandidateSet`. -/
theorem lemma4_candidate_miss_prob_le (hN1 : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N) (N : ℕ) :
    (μ_U.prod (Measure.pi fun _ : Fin N ↦ μ_U)).real
      {p | κ₀ ∉ lossCandidateSet L G_z (G_z (κ₀, ξ₀) p.1) N p.2} ≤ (1 - P_N) ^ N := by
  have hsub : {p : U × (Fin N → U) | κ₀ ∉ lossCandidateSet L G_z (G_z (κ₀, ξ₀) p.1) N p.2} ⊆
      {p | ∀ j : Fin N, p.2 j ∉ S_N p.1} := fun p hp j hj ↦ hp ⟨j, hN1.profileLoss_le hj⟩
  exact (measureReal_mono hsub).trans (missTuple_prob_le_pow μ_U hN1 N)

/-- Exponential joint miss-probability bound `(1 - P_N) ^ N` for `selectorCandidateSet`. -/
theorem lemma4_selector_miss_prob_le {κ_hat : Z → U → DiscreteParam}
    (hsel : IsLossMinimizerSelector L G_z κ_hat) (hN1 : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N)
    (N : ℕ) : (μ_U.prod (Measure.pi fun _ : Fin N ↦ μ_U)).real
      {p | κ₀ ∉ selectorCandidateSet κ_hat (G_z (κ₀, ξ₀) p.1) N p.2} ≤ (1 - P_N) ^ N := by
  have hsub : {p : U × (Fin N → U) | κ₀ ∉ selectorCandidateSet κ_hat (G_z (κ₀, ξ₀) p.1) N p.2} ⊆
      {p | ∀ j : Fin N, p.2 j ∉ S_N p.1} := fun p hp j hj ↦ hp ⟨j, by
    by_contra hne
    exact not_lt_of_ge (hsel (G_z (κ₀, ξ₀) p.1) (p.2 j) κ₀) (hN1.strict_min p.1 (p.2 j) hj _ hne)⟩
  exact (measureReal_mono hsub).trans (missTuple_prob_le_pow μ_U hN1 N)

private lemma condMissUpper_properties (hN1 : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N) (N : ℕ) :
    Measurable (condMissUpper μ_U S_N N) ∧
      Integrable (condMissUpper μ_U S_N N) (Measure.pi fun _ : Fin N ↦ μ_U) ∧
      (∀ v, 0 ≤ condMissUpper μ_U S_N N v) ∧
      (∀ v, 1 - condCandProb μ_U L G_z κ₀ ξ₀ N v ≤ condMissUpper μ_U S_N N v) ∧
      (∀ v, μ_U.real {u | κ₀ ∉ lossCandidateSet L G_z (G_z (κ₀, ξ₀) u) N v} ≤
        condMissUpper μ_U S_N N v) ∧
      ∫ v, condMissUpper μ_U S_N N v ∂(Measure.pi fun _ : Fin N ↦ μ_U) ≤ (1 - P_N) ^ N := by
  let μ_MC := Measure.pi fun _ : Fin N ↦ μ_U
  let M_N : Set (U × (Fin N → U)) := {p | ∀ j, p.2 j ∉ S_N p.1}
  have hM_N : MeasurableSet M_N := measurableSet_missTuple hN1.measurableSet_rel N
  obtain ⟨hR_meas, hR_int, hswap_eq⟩ := prod_real_eq_integral μ_MC μ_U (measurable_swap hM_N)
  have hmiss_sub : ∀ v, {u | κ₀ ∉ lossCandidateSet L G_z (G_z (κ₀, ξ₀) u) N v} ⊆
      {u | ∀ j : Fin N, v j ∉ S_N u} := fun _ _ hu j hj ↦ hu ⟨j, hN1.profileLoss_le hj⟩
  refine ⟨hR_meas, hR_int, fun _ ↦ measureReal_nonneg, fun v ↦ ?_,
    fun v ↦ measureReal_mono (hmiss_sub v), ?_⟩
  · have hsec : MeasurableSet {u | ∀ j : Fin N, v j ∉ S_N u} :=
      hM_N.preimage (measurable_id.prodMk measurable_const)
    have hsub : {u | ∀ j : Fin N, v j ∉ S_N u}ᶜ ⊆
        {u | κ₀ ∈ lossCandidateSet L G_z (G_z (κ₀, ξ₀) u) N v} := fun u hu ↦ by
      rw [mem_compl_iff, mem_ofPred_eq, not_forall] at hu; obtain ⟨j, hj⟩ := hu
      exact ⟨j, hN1.profileLoss_le (not_not.mp hj)⟩
    have hle := measureReal_mono hsub (μ := μ_U)
    rw [probReal_compl_eq_one_sub hsec] at hle; dsimp [condCandProb, condMissUpper]; linarith
  · change (∫ v, μ_U.real (Prod.mk v ⁻¹' Prod.swap ⁻¹' M_N) ∂μ_MC) ≤ (1 - P_N) ^ N
    rw [← hswap_eq, measureReal_def, ← Measure.prod_swap,
      Measure.map_apply measurable_swap (measurable_swap hM_N), preimage_preimage]
    simpa [measureReal_def] using missTuple_prob_le_pow μ_U hN1 N

/-- Non-asymptotic Markov tail bound over Monte-Carlo draws `v ~ μ_U^N` for `1 - condCandProb`. -/
theorem theorem4_markov_tail_le (hN1 : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N) (N : ℕ)
    {a : ℝ} (ha : 0 < a) : (Measure.pi fun _ : Fin N ↦ μ_U).real
      {v : Fin N → U | a ≤ 1 - condCandProb μ_U L G_z κ₀ ξ₀ N v} ≤ (1 - P_N) ^ N / a := by
  obtain ⟨_, hR_int, hR_nn, hsub, _, hint_le⟩ := condMissUpper_properties μ_U hN1 N
  have hsub' : {v : Fin N → U | a ≤ 1 - condCandProb μ_U L G_z κ₀ ξ₀ N v} ⊆
      {v | a ≤ condMissUpper μ_U S_N N v} := fun v hv ↦ hv.trans (hsub v)
  exact (measureReal_mono hsub').trans ((le_div_iff₀' ha).mpr
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hR_nn) hR_int a).trans hint_le))

private lemma exists_rate_dom_condMissUpper (hN1 : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : (N : ℕ) → (Fin N → U) → ℝ,
      (∀ N v, 0 ≤ X N v ∧ X N v ≤ condMissUpper μ_U S_N N v) →
      IsLittleOInProbability atTop (fun N ↦ Measure.pi fun _ : Fin N ↦ μ_U) X
        (fun N ↦ Real.exp (-c * (N : ℝ))) := by
  let q : ℝ := max (1 / 2) (1 - P_N); let c : ℝ := -Real.log q / 2
  have hq_pos : 0 < q := by positivity
  have hc : 0 < c := by
    dsimp [c]; linarith [Real.log_neg hq_pos (max_lt (by norm_num) (by linarith [hN1.pos]))]
  refine ⟨c, hc, fun X hXR ε hε ↦ ?_⟩
  have hexp_lim : Tendsto (fun N : ℕ ↦ ε⁻¹ * Real.exp (-c * (N : ℝ))) atTop (𝓝 0) := by
    have hp : Tendsto (fun N : ℕ ↦ ε⁻¹ * (Real.exp (-c)) ^ N) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).const_mul ε⁻¹
    exact hp.congr fun N ↦ by rw [← Real.exp_nat_mul]; ring_nf
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) hexp_lim
  obtain ⟨_, hR_int, hR_nn, _, _, hint_le⟩ := condMissUpper_properties μ_U hN1 N
  let a : ℝ := ε * Real.exp (-c * (N : ℝ)); have ha : 0 < a := mul_pos hε (Real.exp_pos _)
  have hsub : {v : Fin N → U | ε * |Real.exp (-c * (N : ℝ))| ≤ |X N v|} ⊆
      {v | a ≤ condMissUpper μ_U S_N N v} := fun v hv ↦ by
    rw [mem_ofPred_eq, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hXR N v).1] at hv
    exact hv.trans (hXR N v).2
  have hpow_le : (1 - P_N) ^ N ≤ Real.exp (-2 * c * (N : ℝ)) := by
    have hq_eq : q = Real.exp (-2 * c) := by
      rw [show -2 * c = Real.log q by dsimp [c]; ring, Real.exp_log hq_pos]
    exact (pow_le_pow_left₀ (by linarith [(ConditionN1.toUnconditionalConditionN1 μ_U hN1).1])
      (show 1 - P_N ≤ q from le_max_right _ _) N).trans_eq
      (by rw [hq_eq, ← Real.exp_nat_mul]; ring_nf)
  refine (measureReal_mono hsub).trans (((le_div_iff₀' ha).mpr
    ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hR_nn) hR_int a).trans
      (hint_le.trans hpow_le))).trans_eq ?_)
  dsimp [a]; rw [div_mul_eq_div_div_swap, div_eq_inv_mul, ← Real.exp_sub]; ring_nf

private lemma condBounds_le (hθ₀ : (κ₀, ξ₀) ∈ Θ) (hU : ∀ᵐ u ∂μ_U, u ∈ U_set)
    {α : ℝ} (hB : α ≤ μ_U.real {u | T u (κ₀, ξ₀) ∈ B (κ₀, ξ₀)})
    (hN1 : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N) (N : ℕ) (v : Fin N → U) :
    (0 ≤ 1 - condCandProb μ_U L G_z κ₀ ξ₀ N v ∧
      1 - condCandProb μ_U L G_z κ₀ ξ₀ N v ≤ condMissUpper μ_U S_N N v) ∧
    α - condMissUpper μ_U S_N N v ≤ condScreenedCov μ_U Θ U_set L G_z T B κ₀ ξ₀ N v := by
  have h1 := measureReal_le_one μ_U {u | κ₀ ∈ lossCandidateSet L G_z (G_z (κ₀, ξ₀) u) N v}
  have hcor3 : α - μ_U.real {u | κ₀ ∉ lossCandidateSet L G_z (G_z (κ₀, ξ₀) u) N v} ≤
      condScreenedCov μ_U Θ U_set L G_z T B κ₀ ξ₀ N v :=
    corollary3_candidate_coverage_sub_ae μ_U hθ₀ (U_rv := id) (Z_rv := fun u ↦ G_z (κ₀, ξ₀) u)
      (Θ_hat := fun z ↦ Prod.fst ⁻¹' lossCandidateSet L G_z z N v)
      (hU.mono fun _ hu ↦ ⟨hu, rfl⟩) hB
  obtain ⟨_, _, _, hc1, hc2, _⟩ := condMissUpper_properties μ_U hN1 N
  exact ⟨⟨by dsimp [condCandProb]; linarith, hc1 v⟩, by linarith [hc2 v]⟩

/-- Exponential `o_p(e^{-c N})` concentration of conditional candidate-hit and screened coverage. -/
theorem theorem4_candidate_coverage_inProbability (hθ₀ : (κ₀, ξ₀) ∈ Θ) (hU : ∀ᵐ u ∂μ_U, u ∈ U_set)
    {α : ℝ} (hB : α ≤ μ_U.real {u | T u (κ₀, ξ₀) ∈ B (κ₀, ξ₀)})
    (hN1 : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N) :
    let μ_MC : (N : ℕ) → Measure (Fin N → U) := fun N ↦ Measure.pi fun _ : Fin N ↦ μ_U
    ∃ c : ℝ, 0 < c ∧ IsLittleOInProbability atTop μ_MC
        (fun N v ↦ 1 - condCandProb μ_U L G_z κ₀ ξ₀ N v) (fun N ↦ Real.exp (-c * (N : ℝ))) ∧
      (∃ R : (N : ℕ) → (Fin N → U) → ℝ, (∀ N v, 0 ≤ R N v) ∧
        IsLittleOInProbability atTop μ_MC R (fun N ↦ Real.exp (-c * (N : ℝ))) ∧
        ∀ N v, α - R N v ≤ condScreenedCov μ_U Θ U_set L G_z T B κ₀ ξ₀ N v) ∧
      IsLittleOInProbability atTop μ_MC
        (fun N v ↦ max 0 (α - condScreenedCov μ_U Θ U_set L G_z T B κ₀ ξ₀ N v))
        (fun N ↦ Real.exp (-c * (N : ℝ))) := by
  intro μ_MC; obtain ⟨c, hc_pos, hdom⟩ := exists_rate_dom_condMissUpper μ_U hN1
  have hb := condBounds_le μ_U hθ₀ hU hB hN1; exact ⟨c, hc_pos, hdom _ fun N v ↦ (hb N v).1,
    ⟨condMissUpper μ_U S_N, fun _ _ ↦ measureReal_nonneg,
      hdom _ fun _ _ ↦ ⟨measureReal_nonneg, le_rfl⟩, fun N v ↦ (hb N v).2⟩,
    hdom _ fun N v ↦ ⟨le_max_left 0 _, max_le measureReal_nonneg (by linarith [(hb N v).2])⟩⟩

/-- Ambient i.i.d. Monte-Carlo concentration via `ProbabilityTheory.TendstoRelInProbability`. -/
theorem theorem4_candidate_coverage_tendstoRelInProbability {Ω_MC : Type*} [MeasurableSpace Ω_MC]
    (P_MC : Measure Ω_MC) [IsProbabilityMeasure P_MC] {V_mc : ℕ → Ω_MC → U}
    (hindep : iIndepFun V_mc P_MC) (hlaw : ∀ k, HasLaw (V_mc k) μ_U P_MC)
    (hθ₀ : (κ₀, ξ₀) ∈ Θ) (hU : ∀ᵐ u ∂μ_U, u ∈ U_set)
    {α : ℝ} (hB : α ≤ μ_U.real {u | T u (κ₀, ξ₀) ∈ B (κ₀, ξ₀)})
    (hN1 : ConditionN1 μ_U G_z L κ₀ ξ₀ S_N P_N) :
    ∃ c : ℝ, 0 < c ∧ ProbabilityTheory.TendstoRelInProbability atTop (fun _ ↦ P_MC)
        (fun N ω ↦ (1 - condCandProb μ_U L G_z κ₀ ξ₀ N (fun j ↦ V_mc j ω)) +
          Real.exp (-c * (N : ℝ))) (fun N _ ↦ Real.exp (-c * (N : ℝ))) ∧
      ProbabilityTheory.TendstoRelInProbability atTop (fun _ ↦ P_MC)
        (fun N ω ↦ max 0 (α - condScreenedCov μ_U Θ U_set L G_z T B κ₀ ξ₀ N (fun j ↦ V_mc j ω)) +
          Real.exp (-c * (N : ℝ))) (fun N _ ↦ Real.exp (-c * (N : ℝ))) := by
  obtain ⟨c, hc_pos, hdom₀⟩ := exists_rate_dom_condMissUpper μ_U hN1
  have hR_lo := hdom₀ (condMissUpper μ_U S_N) fun _ _ ↦ ⟨measureReal_nonneg, le_rfl⟩
  have hdom : ∀ X : (N : ℕ) → (Fin N → U) → ℝ,
      (∀ N v, 0 ≤ X N v ∧ X N v ≤ condMissUpper μ_U S_N N v) →
      ProbabilityTheory.TendstoRelInProbability atTop (fun _ ↦ P_MC)
        (fun N ω ↦ X N (fun j ↦ V_mc j ω) + Real.exp (-c * (N : ℝ)))
        (fun N _ ↦ Real.exp (-c * (N : ℝ))) := fun X hXR ↦
    (isLittleOInProbability_iff_tendstoRelInProbability atTop (fun _ ↦ P_MC)
      (fun N ω ↦ X N (fun j ↦ V_mc j ω)) (fun N ↦ Real.exp (-c * (N : ℝ)))).mp fun ε hε ↦ by
      refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun N ↦ ?_) (hR_lo ε hε)
      obtain ⟨hR_meas, _, hR_nn, _, _, _⟩ := condMissUpper_properties μ_U hN1 N
      have hRm : MeasurableSet
          {v : Fin N → U | ε * |Real.exp (-c * (N : ℝ))| ≤ |condMissUpper μ_U S_N N v|} :=
        measurableSet_le measurable_const (continuous_abs.measurable.comp hR_meas)
      have hsub : {ω : Ω_MC | ε * |Real.exp (-c * (N : ℝ))| ≤ |X N (fun j ↦ V_mc j ω)|} ⊆
          {ω | ε * |Real.exp (-c * (N : ℝ))| ≤ |condMissUpper μ_U S_N N (fun j ↦ V_mc j ω)|} :=
        fun ω hω ↦ by
          rw [mem_ofPred_eq, abs_of_nonneg (hXR N _).1] at hω
          rw [mem_ofPred_eq, abs_of_nonneg (hR_nn _)]; exact hω.trans (hXR N _).2
      exact (measureReal_mono hsub (measure_ne_top P_MC _)).trans_eq
        ((hasLaw_prefix_pi hindep hlaw N).measureReal_eq hRm)
  have hb := condBounds_le μ_U hθ₀ hU hB hN1; exact ⟨c, hc_pos,
    hdom (fun N v ↦ 1 - condCandProb μ_U L G_z κ₀ ξ₀ N v) (fun N v ↦ (hb N v).1),
    hdom (fun N v ↦ max 0 (α - condScreenedCov μ_U Θ U_set L G_z T B κ₀ ξ₀ N v)) fun N v ↦
      ⟨le_max_left 0 _, max_le measureReal_nonneg (by have h := (hb N v).2; linarith only [h])⟩⟩
end MeasureBounds

/-- `gaussianReal 0 1` counterexample to `UnconditionalConditionN1` exceeding `(1 - P_N) ^ N`. -/
theorem lemma4_printed_unconditionalN1_counterexample :
    let μ_U : Measure ℝ := gaussianReal 0 1; let δ : ℝ → ℝ := fun u_star ↦ max 1 (2 - u_star)
    let G_z : Bool × Unit → ℝ → ℝ := fun θ u ↦ if θ.1 then u + 2 * δ u else u
    let L : ℝ → ℝ → ℝ := fun z z' ↦ (z - z') ^ 2; let P_N : ℝ := μ_U.real (Iic 1)
    let S_N : ℝ → Set ℝ := fun u ↦ {u_star : ℝ | u < max 2 (u_star + 1)}
    IsProbabilityMeasure μ_U ∧ (∀ u : ℝ, u ∈ S_N u ∧ IsOpen (S_N u)) ∧
      UnconditionalConditionN1 μ_U G_z L false () S_N P_N ∧
      ∀ᶠ N : ℕ in atTop, (1 - P_N) ^ N < (μ_U.prod (Measure.pi fun _ : Fin N ↦ μ_U)).real
        {p : ℝ × (Fin N → ℝ) | false ∉ lossCandidateSet L G_z (G_z (false, ()) p.1) N p.2} := by
  intro μ_U δ G_z L P_N S_N
  have hopen_pos : ∀ a b : ℝ, a < b → 0 < μ_U.real (Ioo a b) := fun a b hab ↦
    ENNReal.toReal_pos (fun h0 ↦ by
      have hv := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) h0
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hv; linarith) (measure_ne_top μ_U _)
  have hS_meas : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S_N p.1} :=
    measurableSet_lt measurable_fst (measurable_const.max (measurable_snd.add measurable_const))
  have hδ_pos : ∀ u_star, 0 < δ u_star := fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiff : ∀ u u_star, L u (u_star + 2 * δ u_star) - L u u_star =
      4 * δ u_star * (max 2 (u_star + 1) - u) := fun u u_star ↦ by
    have hsum : u_star + δ u_star = max 2 (u_star + 1) := by
      dsimp [δ]; rcases le_total 1 (2 - u_star) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]
    rw [← hsum]; dsimp [L]; ring
  have hpl (z u_star) (κ) : profileLoss L G_z z u_star κ = L z (G_z (κ, ()) u_star) := ciInf_unique
  have hP_pos : 0 < P_N :=
    (hopen_pos 0 1 zero_lt_one).trans_le (measureReal_mono fun _ hx ↦ hx.2.le)
  have hP_joint : P_N ≤ (μ_U.prod μ_U).real {p : ℝ × ℝ | p.2 ∈ S_N p.1} := by
    have hsub : Iic (1 : ℝ) ×ˢ (univ : Set ℝ) ⊆ {p : ℝ × ℝ | p.2 ∈ S_N p.1} := fun p hp ↦
      lt_of_lt_of_le (by linarith [show p.1 ≤ 1 from hp.1] : p.1 < 2) (le_max_left 2 (p.2 + 1))
    simpa [P_N, μ_U] using measureReal_mono hsub (μ := μ_U.prod μ_U)
  refine ⟨inferInstance, fun u ↦ ⟨lt_of_lt_of_le (lt_add_one u) (le_max_right _ _),
      isOpen_lt continuous_const (continuous_const.max (continuous_id.add continuous_const))⟩,
    ⟨hP_pos, hS_meas, hP_joint, fun u u_star hu κ hne ↦ ?_⟩, ?_⟩
  · cases κ <;> [exact (hne rfl).elim; rw [hpl, hpl]]
    dsimp [G_z]; linarith [hdiff u u_star,
      mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (hδ_pos u_star)) (sub_pos.mpr hu)]
  · have h1mP_lt_P : 1 - P_N < P_N := by
      have hm := @gaussianReal_map_neg 0 1; rw [neg_zero] at hm
      have hc : 1 - P_N = μ_U.real (Iio (-1)) := by
        dsimp [P_N]; rw [← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic,
          ← show (fun x : ℝ ↦ -x) ⁻¹' Iio (-1) = Ioi 1 by ext x; simp,
          ← map_measureReal_apply measurable_neg measurableSet_Iio, hm]
      have hsub2 : Iio (-1 : ℝ) ∪ Ioo (-1) 1 ⊆ Iic 1 :=
        fun x hx ↦ hx.elim (fun h : x < -1 ↦ h.le.trans (by norm_num)) fun h ↦ h.2.le
      have hdisj : Disjoint (Iio (-1 : ℝ)) (Ioo (-1) 1) :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1.le h1
      have hle : μ_U.real (Iio (-1)) + μ_U.real (Ioo (-1) 1) ≤ P_N :=
        (measureReal_union (μ := μ_U) hdisj measurableSet_Ioo).symm.trans_le
          (measureReal_mono hsub2)
      linarith [hc, hopen_pos (-1) 1 (by norm_num)]
    have hlim : Tendsto (fun N : ℕ ↦ ((1 - P_N) / P_N) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one
        (div_nonneg (by linarith [measureReal_le_one μ_U (Iic 1)]) hP_pos.le)
        ((div_lt_one hP_pos).mpr h1mP_lt_P)
    filter_upwards [(tendsto_order.mp hlim).2 (μ_U.real (Ioo 3 4))
      (hopen_pos 3 4 (by norm_num))] with N hN
    have hrect : Ioo (3 : ℝ) 4 ×ˢ univ.pi (fun _ : Fin N ↦ Iic 1) ⊆
        {p : ℝ × (Fin N → ℝ) | false ∉ lossCandidateSet L G_z (G_z (false, ()) p.1) N p.2} := by
      intro p ⟨hu, hv⟩ ⟨j, hmin⟩; have hvj : p.2 j ≤ 1 := hv j (mem_univ j)
      have hlt : max 2 (p.2 j + 1) < p.1 := max_lt (by linarith [hu.1]) (by linarith [hu.1])
      have hle := hmin true; rw [hpl, hpl] at hle; dsimp [G_z] at hle
      linarith [hdiff p.1 (p.2 j), mul_neg_of_pos_of_neg
        (mul_pos (by norm_num : (0 : ℝ) < 4) (hδ_pos (p.2 j))) (sub_neg.mpr hlt)]
    have hprod_eq : (μ_U.prod (Measure.pi fun _ : Fin N ↦ μ_U)).real
        (Ioo (3 : ℝ) 4 ×ˢ univ.pi (fun _ : Fin N ↦ Iic 1)) = μ_U.real (Ioo 3 4) * P_N ^ N := by
      rw [measureReal_prod_prod, measureReal_def (Measure.pi _), Measure.pi_pi]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ← measureReal_def]; rfl
    rw [div_pow] at hN; exact ((div_lt_iff₀ (pow_pos hP_pos N)).mp hN).trans_le
      (hprod_eq ▸ measureReal_mono hrect)
end DiscreteCandidateTheory
end Papers.arxiv_2206_06421
