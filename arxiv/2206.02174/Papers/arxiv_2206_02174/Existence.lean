module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shanfa Lai, Guolin Qin, and Weicheng Zhan, "Existence and Stability of the Lamb Dipoles for the
Quasi-Geostrophic Shallow-Water Equations", arXiv:2206.02174 (v1),
https://arxiv.org/abs/2206.02174. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2206_02174.Existence.EnergyContinuity
public import Papers.arxiv_2206_02174.Existence.SupEnergy

/-!
# Section 3: Existence of Maximizers and Strict Monotonicity in Impulse

Completes Section 3 (`\label{sect2}`) of Shanfa Lai, Guolin Qin, and Weicheng Zhan,
*Existence and Stability of the Lamb Dipoles for the Quasi-Geostrophic Shallow-Water Equations*
(`main.tex`, `arXiv:2206.02174v1`), proved under standard Lean
axioms, and re-exports the potential, Steiner-symmetrization, supremum-energy, weak-`L²(Π)`, and
kinetic-energy-continuity submodules `Existence.Estimates`, `Existence.SupEnergy`,
`Existence.WeakContinuity`, and `Existence.EnergyContinuity`.

## Main declarations

* `Papers.«arxiv-2206.02174».maximizerSet_nonempty`,
  `Papers.«arxiv-2206.02174».lemma_3_6_maximizerSet_nonempty`: nonemptiness of
  `maximizerSet μ ν lam` and full impulse identity `impulseHalfPlane ω = μ` for all `1 < lam`,
  `0 < μ`, `0 < ν` (and under `μ * lambVarRho lam ≤ ν`).
* `Papers.«arxiv-2206.02174».supEnergy_strictMono_mu`,
  `Papers.«arxiv-2206.02174».lemma_3_7_supEnergy_strictMono_mu`: strict monotonicity
  `supEnergy μ₁ ν lam < supEnergy μ₂ ν lam` for `0 < μ₁ < μ₂`.

## Source correspondence

* `main.tex` (`arXiv:2206.02174v1`, Section 3 / `\label{sect2}`):
  - Lemma `3.1` (`\label{lm2.1}`, equations `(3.2)`–`(3.3)` / `\label{2.1}`, `\label{2.3}`):
    `lemma_3_1_potential_and_energy_le`.
  - Lemma `3.2` (`\label{lm2.22}`, equation `(3.4)` / `\label{2.2}`):
    `lemma_3_2_potential_tendsto_zero`.
  - Lemma `3.3` (`\label{lm2.2}`, equation `(3.5)`): `lemma_3_3_steiner_symmetrization`.
  - Lemma `3.4` (`\label{lm2.3}`, equation `(3.6)` / `\label{2.5}`):
    `lemma_3_4_steiner_potential_decay`.
  - Lemma `3.5` (`\label{lm2.4}`, equation `(3.9)` / `\label{2.8}`): `supEnergy_pos_and_le`,
    `lemma_3_5_supEnergy_pos_and_le`.
  - Lemma `3.6` (`\label{lm2.5}`): `maximizerSet_nonempty`, `lemma_3_6_maximizerSet_nonempty`.
  - Lemma `3.7` (`\label{lm2.6}`): `supEnergy_strictMono_mu`, `lemma_3_7_supEnergy_strictMono_mu`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric PDE Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_2206_02174

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Existence of Maximizers and Full Impulse Identity (Lemma 3.6) -/

/-- Unconditional existence of maximizers in `maximizerSet μ ν lam` and full impulse identity
`impulseHalfPlane ω = μ` over all parameters `1 < lam`, `0 < μ`, and `0 < ν`. -/
theorem maximizerSet_nonempty {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ) (hν : 0 < ν) :
    (maximizerSet μ ν lam).Nonempty ∧
      ∀ ω ∈ maximizerSet μ ν lam, impulseHalfPlane ω = μ := by
  let μU : Measure E2 := volume.restrict PDE.upperHalfPlane
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨hadm_ne, hbdd, hS_pos, -⟩ := supEnergy_pos_and_le hlam hμ hν
  set S : ℝ := supEnergy μ ν lam
  have hex_seq : ∀ n : ℕ, ∃ ω ∈ admissibleSet μ ν,
      0 < qgswEnergy lam ω ∧ S - 1 / ((n : ℝ) + 1) ≤ qgswEnergy lam ω := fun n ↦ by
    set δn : ℝ := min (S / 2) (1 / ((n : ℝ) + 1))
    have hδn_pos : 0 < δn := lt_min (half_pos hS_pos) (by positivity)
    have hlt : S - δn < sSup (qgswEnergy lam '' admissibleSet μ ν) := by
      rw [← supEnergy_def]; linarith
    obtain ⟨_, ⟨ω, hω_adm, rfl⟩, hgt⟩ := (lt_csSup_iff hbdd (hadm_ne.image _)).mp hlt
    refine ⟨ω, hω_adm, ?_, ?_⟩
    · have hle1 : δn ≤ S / 2 := min_le_left _ _
      linarith
    · have hle2 : δn ≤ 1 / ((n : ℝ) + 1) := min_le_right _ _
      linarith
  choose ω_raw hω_raw_adm hω_raw_pos hω_raw_lb using hex_seq
  have hex_star : ∀ n : ℕ, ∃ ωStar : E2 → ℝ,
      (∀ x, 0 ≤ ωStar x) ∧
      (∀ y₁ y₂, ωStar !₂[-y₁, y₂] = ωStar !₂[y₁, y₂]) ∧
      (∀ y₂ a b, 0 < a → a ≤ b → ωStar !₂[b, y₂] ≤ ωStar !₂[a, y₂]) ∧
      MemLp ωStar 1 μU ∧
      MemLp ωStar 2 μU ∧
      (∫ x in PDE.upperHalfPlane, ωStar x) ≤ ν ∧
      IntegrableOn (fun x ↦ x 1 * ωStar x) PDE.upperHalfPlane volume ∧
      impulseHalfPlane ωStar = μ ∧
      0 < qgswEnergy lam ωStar ∧
      S - 1 / ((n : ℝ) + 1) ≤ qgswEnergy lam ωStar ∧
      qgswEnergy lam ωStar ≤ S := fun n ↦ by
    have hadm := hω_raw_adm n
    rw [mem_admissibleSet_iff] at hadm
    obtain ⟨h2, h1, himp_int, hnn, himp_eq, hmass⟩ := hadm
    obtain ⟨ωStar, hSt_nn, hSt_ev, hSt_anti, -, hSt1, hSt2, hint_eq, -, hSt_imp_int, hSt_imp_eq,
      -, hSt_E⟩ := lemma_3_3_steiner_symmetrization hnn h1 h2 himp_int
    have hSt_adm : ωStar ∈ admissibleSet μ ν := by
      rw [mem_admissibleSet_iff]
      exact ⟨hSt2, hSt1, hSt_imp_int, Eventually.of_forall hSt_nn, hSt_imp_eq.trans himp_eq,
        hint_eq.trans_le hmass⟩
    have hSt_ub : qgswEnergy lam ωStar ≤ S := by
      rw [show S = sSup (qgswEnergy lam '' admissibleSet μ ν) from supEnergy_def μ ν lam]
      exact le_csSup hbdd ⟨ωStar, hSt_adm, rfl⟩
    exact ⟨ωStar, hSt_nn, hSt_ev, hSt_anti, hSt1, hSt2, hint_eq.trans_le hmass,
      hSt_imp_int, hSt_imp_eq.trans himp_eq, (hω_raw_pos n).trans_le (hSt_E lam),
      (hω_raw_lb n).trans (hSt_E lam), hSt_ub⟩
  choose ωStar hStar_nn hStar_ev hStar_anti hStar1 hStar2 hStar_mass hStar_imp_int hStar_imp
    hStar_pos hStar_lb hStar_ub using hex_star
  have htend_E : Tendsto (fun n ↦ qgswEnergy lam (ωStar n)) atTop (𝓝 S) := by
    have hlow : Tendsto (fun n : ℕ ↦ S - 1 / ((n : ℝ) + 1)) atTop (𝓝 S) := by
      simpa using (tendsto_const_nhds (x := S)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hStar_lb hStar_ub
  obtain ⟨C₀, hC₀_pos, h21⟩ := lemma_3_1_potential_and_energy_le
  let u : ℕ → Lp ℝ 2 μU := fun n ↦ (hStar2 n).toLp (ωStar n)
  have hu_coe : ∀ n, (u n : E2 → ℝ) =ᵐ[μU] ωStar n := fun n ↦ (hStar2 n).coeFn_toLp
  have hu_norm_eq : ∀ n, ‖u n‖ = (eLpNorm (ωStar n) 2 μU).toReal := fun n ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae (hu_coe n)]
  set B_norm : ℝ := 2 * lam * (C₀ * ν ^ (3 / 2 : ℝ))
  have hB_norm_pos : 0 < B_norm := by dsimp only [B_norm]; positivity
  set M₂ : ℝ := max 1 B_norm
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_le : ∀ n, ‖u n‖ ≤ M₂ := fun n ↦ by
    rcases le_or_gt ‖u n‖ 1 with hle1 | hgt1
    · exact hle1.trans (le_max_left _ _)
    · have hn1_le : (eLpNorm (ωStar n) 1 μU).toReal ≤ ν :=
        (eLpNorm_one_toReal_eq_integral (hStar1 n) (Eventually.of_forall (hStar_nn n))).trans_le
          (hStar_mass n)
      have hkin_le : PDE.besselKineticEnergy (ωStar n) ≤
          C₀ * ν ^ (3 / 2 : ℝ) * ‖u n‖ ^ (1 / 2 : ℝ) := by
        have hE := (h21 (ωStar n) (Eventually.of_forall (hStar_nn n)) (hStar1 n) (hStar2 n)).2
        rw [← hu_norm_eq n] at hE
        refine hE.trans ?_
        have hn1_nn : 0 ≤ (eLpNorm (ωStar n) 1 μU).toReal := ENNReal.toReal_nonneg
        have hnorm_nn : 0 ≤ ‖u n‖ ^ (1 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
        gcongr
      have hsq_eq : ∫ x in PDE.upperHalfPlane, (ωStar n x) ^ 2 = ‖u n‖ ^ 2 := by
        rw [hu_norm_eq n, eLpNorm_two_toReal_sq_eq_integral_sq (hStar2 n)]
      have hpos_E := hStar_pos n
      rw [qgswEnergy_apply, hsq_eq] at hpos_E
      have hsq_le : ‖u n‖ ^ 2 ≤ B_norm * ‖u n‖ ^ (1 / 2 : ℝ) := by
        have h1 : (1 / (2 * lam)) * ‖u n‖ ^ 2 ≤ PDE.besselKineticEnergy (ωStar n) := by linarith
        have h2 := mul_le_mul_of_nonneg_left (h1.trans hkin_le) (by positivity : (0 : ℝ) ≤ 2 * lam)
        have hlhs : (2 * lam) * ((1 / (2 * lam)) * ‖u n‖ ^ 2) = ‖u n‖ ^ 2 := by
          field_simp [hlam_pos.ne']
        have hrhs : (2 * lam) * (C₀ * ν ^ (3 / 2 : ℝ) * ‖u n‖ ^ (1 / 2 : ℝ)) =
            B_norm * ‖u n‖ ^ (1 / 2 : ℝ) := by dsimp only [B_norm]; ring
        linarith
      have hrpow_le : ‖u n‖ ^ (1 / 2 : ℝ) ≤ ‖u n‖ := by
        calc ‖u n‖ ^ (1 / 2 : ℝ) ≤ ‖u n‖ ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hgt1.le (by norm_num)
          _ = ‖u n‖ := Real.rpow_one _
      have hsq_le' : ‖u n‖ * ‖u n‖ ≤ B_norm * ‖u n‖ := by
        calc ‖u n‖ * ‖u n‖ = ‖u n‖ ^ 2 := (sq _).symm
          _ ≤ B_norm * ‖u n‖ ^ (1 / 2 : ℝ) := hsq_le
          _ ≤ B_norm * ‖u n‖ := mul_le_mul_of_nonneg_left hrpow_le hB_norm_pos.le
      have hleB : ‖u n‖ ≤ B_norm := le_of_mul_le_mul_right hsq_le' (zero_lt_one.trans hgt1)
      exact hleB.trans (le_max_right _ _)
  obtain ⟨uLim, φ, hφ, hu_weak⟩ := exists_tendsto_subseq_toWeakSpace_lp_two hu_le
  let ωLim : E2 → ℝ := (uLim : E2 → ℝ)
  have hωLim2 : MemLp ωLim 2 μU := Lp.memLp uLim
  have huφ_nn : ∀ k, ∀ᵐ x ∂μU, 0 ≤ (u (φ k) : E2 → ℝ) x := fun k ↦ by
    filter_upwards [hu_coe (φ k)] with x hx
    exact hx ▸ hStar_nn (φ k) x
  have hωLim_nn : ∀ᵐ x ∂μU, 0 ≤ ωLim x := ae_nonneg_of_weak_nonneg huφ_nn hu_weak
  have hmass_lim : IntegrableOn ωLim PDE.upperHalfPlane volume ∧
      (∫ x in PDE.upperHalfPlane, ωLim x) ≤ ν := by
    have hw1 := integrableOn_weight_mul_and_le_of_weak (w := fun _ ↦ (1 : ℝ)) continuous_const
      (fun _ _ ↦ zero_le_one) huφ_nn hu_weak hν.le
      (fun k ↦ by
        have hint : IntegrableOn (ωStar (φ k)) PDE.upperHalfPlane volume :=
          memLp_one_iff_integrable.mp (hStar1 (φ k))
        refine hint.congr_fun_ae ?_
        filter_upwards [hu_coe (φ k)] with x hx
        rw [one_mul, hx])
      (fun k ↦ by
        have hcongr : (∫ x in PDE.upperHalfPlane, 1 * (u (φ k) : E2 → ℝ) x) =
            ∫ x in PDE.upperHalfPlane, ωStar (φ k) x := by
          refine integral_congr_ae ?_
          filter_upwards [hu_coe (φ k)] with x hx
          rw [one_mul, hx]
        exact hcongr.trans_le (hStar_mass (φ k)))
    simpa only [one_mul] using hw1
  have hωLim1 : MemLp ωLim 1 μU := memLp_one_iff_integrable.mpr hmass_lim.1
  have himp_lim : IntegrableOn (fun x ↦ x 1 * ωLim x) PDE.upperHalfPlane volume ∧
      impulseHalfPlane ωLim ≤ μ := by
    have hw2 := integrableOn_weight_mul_and_le_of_weak (w := fun x : E2 ↦ x 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
      (fun _ hxU ↦ (PDE.mem_upperHalfPlane_iff.mp hxU).le) huφ_nn hu_weak hμ.le
      (fun k ↦ (hStar_imp_int (φ k)).congr_fun_ae <| by
        filter_upwards [hu_coe (φ k)] with x hx
        exact congrArg (x 1 * ·) hx.symm)
      (fun k ↦ by
        have hcongr : (∫ x in PDE.upperHalfPlane, x 1 * (u (φ k) : E2 → ℝ) x) =
            impulseHalfPlane (ωStar (φ k)) := by
          rw [impulseHalfPlane_def]
          refine integral_congr_ae ?_
          filter_upwards [hu_coe (φ k)] with x hx
          exact congrArg (x 1 * ·) hx
        exact hcongr.trans_le (hStar_imp (φ k)).le)
    exact ⟨hw2.1, (impulseHalfPlane_def ωLim).trans_le hw2.2⟩
  have htend_kin : Tendsto (fun k ↦ PDE.besselKineticEnergy (ωStar (φ k))) atTop
      (𝓝 (PDE.besselKineticEnergy ωLim)) :=
    tendsto_besselKineticEnergy_of_steiner_weak
      (fun k ↦ hStar_nn (φ k)) (fun k ↦ hStar_ev (φ k)) (fun k ↦ hStar_anti (φ k))
      (fun k ↦ hStar1 (φ k)) (fun k ↦ hStar2 (φ k)) (fun k ↦ hStar_imp_int (φ k))
      hμ hν hM₂_pos (fun k ↦ hStar_mass (φ k)) (fun k ↦ (hStar_imp (φ k)).le)
      (fun k ↦ (hu_norm_eq (φ k)).symm.trans_le (hu_le (φ k)))
      (fun k ↦ hu_coe (φ k)) hu_weak hωLim1
  have hS_le_lim : S ≤ qgswEnergy lam ωLim := by
    have hnorm_tend : Tendsto (fun k ↦ ‖u (φ k)‖ ^ (2 : ℝ)) atTop
        (𝓝 (2 * lam * (PDE.besselKineticEnergy ωLim - S))) := by
      have hrew : (fun k ↦ ‖u (φ k)‖ ^ (2 : ℝ)) =
          fun k ↦ 2 * lam * (PDE.besselKineticEnergy (ωStar (φ k)) -
            qgswEnergy lam (ωStar (φ k))) := by
        ext k
        rw [Real.rpow_two, hu_norm_eq (φ k),
          eLpNorm_two_toReal_sq_eq_integral_sq (hStar2 (φ k)), qgswEnergy_apply]
        field_simp [hlam_pos.ne']
        ring
      rw [hrew]
      exact (htend_kin.sub (htend_E.comp hφ.tendsto_atTop)).const_mul (2 * lam)
    have hlsc := TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (by norm_num : (1 : ℝ) ≤ 2)
      hu_weak
    rw [hnorm_tend.liminf_eq, Real.rpow_two, Lp.norm_def,
      eLpNorm_two_toReal_sq_eq_integral_sq hωLim2] at hlsc
    rw [qgswEnergy_apply]
    have hdiv := mul_le_mul_of_nonneg_left hlsc (by positivity : (0 : ℝ) ≤ 1 / (2 * lam))
    have hrhs : (1 / (2 * lam)) * (2 * lam * (PDE.besselKineticEnergy ωLim - S)) =
        PDE.besselKineticEnergy ωLim - S := by field_simp [hlam_pos.ne']
    linarith
  have hmass_pos : 0 < ∫ x in PDE.upperHalfPlane, ωLim x := by
    have hnn_int : 0 ≤ ∫ x in PDE.upperHalfPlane, ωLim x := integral_nonneg_of_ae hωLim_nn
    rcases eq_or_lt_of_le hnn_int with h0 | hpos
    · exfalso
      have hn1_0 : (eLpNorm ωLim 1 μU).toReal = 0 :=
        (eLpNorm_one_toReal_eq_integral hωLim1 hωLim_nn).trans h0.symm
      have hE_le0 : PDE.besselKineticEnergy ωLim ≤ 0 := by
        have hE := (h21 ωLim hωLim_nn hωLim1 hωLim2).2
        rw [hn1_0] at hE
        simpa using hE
      have hsq_nn : 0 ≤ (1 / (2 * lam)) * ∫ x in PDE.upperHalfPlane, (ωLim x) ^ 2 :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hE_tot_le0 : qgswEnergy lam ωLim ≤ 0 := by
        rw [qgswEnergy_apply]; linarith
      linarith
    · exact hpos
  have himp_eq_mu : impulseHalfPlane ωLim = μ := by
    rcases eq_or_lt_of_le himp_lim.2 with heq | hlt
    · exact heq
    · exfalso
      set τ : ℝ := (μ - impulseHalfPlane ωLim) / ∫ x in PDE.upperHalfPlane, ωLim x
      have hτ_pos : 0 < τ := div_pos (sub_pos.mpr hlt) hmass_pos
      obtain ⟨hsh_nn, hsh1, hsh2, hsh_mass, -, hsh_imp_int, hsh_imp_eq⟩ :=
        verticalShift_properties hτ_pos hωLim_nn hωLim1 hωLim2 himp_lim.1
      have hsh_adm : verticalShift τ ωLim ∈ admissibleSet μ ν := by
        rw [mem_admissibleSet_iff]
        refine ⟨hsh2, hsh1, hsh_imp_int, hsh_nn, ?_, hsh_mass.trans_le hmass_lim.2⟩
        rw [hsh_imp_eq]
        dsimp only [τ]
        field_simp [hmass_pos.ne']
        ring
      have hsh_ub : qgswEnergy lam (verticalShift τ ωLim) ≤ S := by
        rw [show S = sSup (qgswEnergy lam '' admissibleSet μ ν) from supEnergy_def μ ν lam]
        exact le_csSup hbdd ⟨verticalShift τ ωLim, hsh_adm, rfl⟩
      have hsh_gt := (qgswEnergy_lt_verticalShift hτ_pos hωLim_nn hωLim1 hωLim2 himp_lim.1
        hmass_pos).2 lam
      linarith
  have hωLim_adm : ωLim ∈ admissibleSet μ ν := by
    rw [mem_admissibleSet_iff]
    exact ⟨hωLim2, hωLim1, himp_lim.1, hωLim_nn, himp_eq_mu, hmass_lim.2⟩
  have hωLim_ub : qgswEnergy lam ωLim ≤ S := by
    rw [show S = sSup (qgswEnergy lam '' admissibleSet μ ν) from supEnergy_def μ ν lam]
    exact le_csSup hbdd ⟨ωLim, hωLim_adm, rfl⟩
  have hωLim_max : ωLim ∈ maximizerSet μ ν lam := by
    rw [mem_maximizerSet_iff]
    exact ⟨hωLim_adm, le_antisymm hωLim_ub hS_le_lim⟩
  refine ⟨⟨ωLim, hωLim_max⟩, fun ω hω ↦ ?_⟩
  rw [mem_maximizerSet_iff, mem_admissibleSet_iff] at hω
  exact hω.1.2.2.2.2.1

/-- When `1 < lam`, `0 < μ`, and `μ * lambVarRho lam ≤ ν`, the maximizer set `maximizerSet μ ν lam`
is nonempty and every maximizer `ω ∈ maximizerSet μ ν lam` satisfies `impulseHalfPlane ω = μ`. -/
theorem lemma_3_6_maximizerSet_nonempty {lam μ ν : ℝ} (hlam : 1 < lam) (hμ : 0 < μ)
    (hν : μ * lambVarRho lam ≤ ν) :
    (maximizerSet μ ν lam).Nonempty ∧
      ∀ ω ∈ maximizerSet μ ν lam, impulseHalfPlane ω = μ :=
  maximizerSet_nonempty hlam hμ ((mul_pos hμ (lambVarRho_pos hlam)).trans_le hν)

/-! ### 2. Strict Monotonicity of Supremum Energy in Impulse `μ` (Lemma 3.7) -/

/-- Unconditional strict monotonicity `supEnergy μ₁ ν lam < supEnergy μ₂ ν lam` for `1 < lam`,
`0 < ν`, and `0 < μ₁ < μ₂`. -/
theorem supEnergy_strictMono_mu {lam ν μ₁ μ₂ : ℝ} (hlam : 1 < lam) (hν : 0 < ν)
    (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) :
    supEnergy μ₁ ν lam < supEnergy μ₂ ν lam := by
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam
  have hμ₂ : 0 < μ₂ := hμ₁.trans hμ
  obtain ⟨⟨ω₁, hω₁_max⟩, -⟩ := maximizerSet_nonempty hlam hμ₁ hν
  obtain ⟨-, hbdd₂, -, -⟩ := supEnergy_pos_and_le hlam hμ₂ hν
  obtain ⟨-, -, hS₁_pos, -⟩ := supEnergy_pos_and_le hlam hμ₁ hν
  rw [mem_maximizerSet_iff] at hω₁_max
  obtain ⟨hω₁_adm, hω₁_E⟩ := hω₁_max
  rw [mem_admissibleSet_iff] at hω₁_adm
  obtain ⟨hω₁2, hω₁1, himp₁, hω₁_nn, himp₁_eq, hmass₁⟩ := hω₁_adm
  have hmass₁_pos : 0 < ∫ x in PDE.upperHalfPlane, ω₁ x := by
    have hnn_int : 0 ≤ ∫ x in PDE.upperHalfPlane, ω₁ x := integral_nonneg_of_ae hω₁_nn
    rcases eq_or_lt_of_le hnn_int with h0 | hpos
    · exfalso
      obtain ⟨C₀, _, h21⟩ := lemma_3_1_potential_and_energy_le
      have hn1_0 : (eLpNorm ω₁ 1 (volume.restrict PDE.upperHalfPlane)).toReal = 0 :=
        (eLpNorm_one_toReal_eq_integral hω₁1 hω₁_nn).trans h0.symm
      have hE_le0 : PDE.besselKineticEnergy ω₁ ≤ 0 := by
        have hE := (h21 ω₁ hω₁_nn hω₁1 hω₁2).2
        rw [hn1_0] at hE
        simpa using hE
      have hsq_nn : 0 ≤ (1 / (2 * lam)) * ∫ x in PDE.upperHalfPlane, (ω₁ x) ^ 2 :=
        mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hE_tot_le0 : qgswEnergy lam ω₁ ≤ 0 := by
        rw [qgswEnergy_apply]; linarith
      linarith
    · exact hpos
  set τ : ℝ := (μ₂ - μ₁) / ∫ x in PDE.upperHalfPlane, ω₁ x
  have hτ_pos : 0 < τ := div_pos (sub_pos.mpr hμ) hmass₁_pos
  obtain ⟨hsh_nn, hsh1, hsh2, hsh_mass, -, hsh_imp_int, hsh_imp_eq⟩ :=
    verticalShift_properties hτ_pos hω₁_nn hω₁1 hω₁2 himp₁
  have hsh_adm : verticalShift τ ω₁ ∈ admissibleSet μ₂ ν := by
    rw [mem_admissibleSet_iff]
    refine ⟨hsh2, hsh1, hsh_imp_int, hsh_nn, ?_, hsh_mass.trans_le hmass₁⟩
    rw [hsh_imp_eq, himp₁_eq]
    dsimp only [τ]
    field_simp [hmass₁_pos.ne']
    ring
  have hsh_ub : qgswEnergy lam (verticalShift τ ω₁) ≤ supEnergy μ₂ ν lam := by
    rw [supEnergy_def]
    exact le_csSup hbdd₂ ⟨verticalShift τ ω₁, hsh_adm, rfl⟩
  have hsh_gt := (qgswEnergy_lt_verticalShift hτ_pos hω₁_nn hω₁1 hω₁2 himp₁ hmass₁_pos).2 lam
  linarith

/-- Under `1 < lam` and `μ₂ * lambVarRho lam ≤ ν`, if `0 < μ₁ < μ₂`, then
`supEnergy μ₁ ν lam < supEnergy μ₂ ν lam`. -/
theorem lemma_3_7_supEnergy_strictMono_mu {lam ν μ₁ μ₂ : ℝ} (hlam : 1 < lam)
    (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂) (hν : μ₂ * lambVarRho lam ≤ ν) :
    supEnergy μ₁ ν lam < supEnergy μ₂ ν lam :=
  supEnergy_strictMono_mu hlam ((mul_pos (hμ₁.trans hμ) (lambVarRho_pos hlam)).trans_le hν)
    hμ₁ hμ

end Papers.arxiv_2206_02174

end
