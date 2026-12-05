module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rim Adenane, Eric Avila-Vales, Florin
   Avram, Andrei Halanay, Angel G. C. Pérez, "On a three-dimensional and two four-dimensional
   oncolytic viro-therapy models", arXiv:2210.00401, https://arxiv.org/abs/2210.00401, DOI:
   https://doi.org/10.1007/s40590-023-00534-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00401.Defs
public import PaperLib.Analysis.ODE.CompactExit

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Analysis.ODE.SpectralInstability
import PaperLib.Analysis.Polynomial.SignChange
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Section 1 Remarks and Section 2: The 3-Dimensional Oncolytic Viral Model (`arxiv:2210.00401`)

Formalization of Section 1 remarks (`int.tex:41-47, 81-84`) and Section 2 (`3.tex:1-170`) on
`\eqref{Tian11}`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Covers orthant/domain invariance, decoupling from `viroField`, nondimensional `(K, γ)` rescaling,
equilibrium classification and boundary stability (`E_0`, `E_K`), the Routh–Hurwitz quartic `Φ(b)`,
Lemma `l:bH` (`b_H > b_0`), stability/instability of `E_*`, source discrepancy repairs
(`viral3HurwitzH_sub_viral3Phi_div`, `tian11_lem3_10_counterexample`,
`cubic_pure_imag_a1_mul_a3_pos`), and `bif11T_witness`.
-/

public section

open Filter Matrix Metric Polynomial Set Topology

namespace Papers.arxiv_2210_00401

private lemma viralField3_contDiffAt_one (lam K beta gamma b delta : ℝ) (u : Fin 3 → ℝ) :
    ContDiffAt ℝ 1 (viralField3 lam K beta gamma b delta) u :=
  (contDiff_one_viralField3 lam K beta gamma b delta).contDiffAt

private lemma viralField3_locallyLipschitzOn (lam K beta gamma b delta : ℝ) :
    LocallyLipschitzOn univ (viralField3 lam K beta gamma b delta) := fun x _ ↦
  let ⟨L, t, ht, hL⟩ :=
    (viralField3_contDiffAt_one lam K beta gamma b delta x).exists_lipschitzOnWith
  ⟨L, t, nhdsWithin_le_nhds ht, hL⟩

private lemma proj_hasDerivWithinAt {n : ℕ} {x : ℝ → Fin n → ℝ} {d : Fin n → ℝ} {s : Set ℝ}
    {t : ℝ} (hx : HasDerivWithinAt x d s t) (i : Fin n) :
    HasDerivWithinAt (fun τ ↦ x τ i) (d i) s t :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivWithinAt
    t hx

private lemma fun_fin_three_eq {α : Type*} {u v : Fin 3 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; rcases i with ⟨_ | _ | _ | i, hi⟩ <;> [exact h0; exact h1; exact h2; omega]

private lemma mat_fin_three_eq {α : Type*} {A B : Matrix (Fin 3) (Fin 3) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
    first | omega | exact h00 | exact h01 | exact h02 | exact h10 | exact h11 | exact h12 |
      exact h20 | exact h21 | exact h22

private lemma not_isLyapunovStable_of_unstable {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {S : Set (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} (h : ODE.IsLocalUnstableOn f S x₀) :
    ¬ ODE.IsLyapunovStable f x₀ := by
  rw [← ODE.isLocalLyapunovStableOn_iff_isLyapunovStable_of_isOpen isOpen_univ (mem_univ _)]
  exact ODE.not_isLocalLyapunovStableOn_of_isLocalUnstableOn (h.mono_domain (subset_univ _))

private lemma isLocalUnstableOn_of_not_isLyapunovStable_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {Ω : Set E} {x₀ : E}
    (hΩ : IsOpen Ω) (hx₀ : x₀ ∈ Ω) (hf0 : f x₀ = 0) (hnot : ¬ ODE.IsLyapunovStable f x₀) :
    ODE.IsLocalUnstableOn f Ω x₀ := by
  rw [← ODE.isLocalLyapunovStableOn_iff_isLyapunovStable_of_isOpen hΩ hx₀,
    ODE.isLocalLyapunovStableOn_iff] at hnot
  simp only [not_and, not_forall, not_exists, not_lt] at hnot
  obtain ⟨ε, hε, hex⟩ := hnot hx₀ hf0
  refine ⟨hx₀, hf0, ε, hε, fun δ hδ ↦ ?_⟩
  obtain ⟨_, _, x, hx, h0, t, ht, hge⟩ := hex δ hδ
  exact ⟨t, ht.1, x, hx.restrict_Icc ht.1 ht.2, h0, hge⟩

/-! ### 1. Nonnegative Orthant Invariance, Decoupling, and Nondimensional Rescaling -/

/-- Local forward invariance of `nonnegOrthant3` under `viralField3` (`int.tex:41-45`). -/
theorem nonnegOrthant3_local_positivelyInvariant {lam K beta gamma b delta : ℝ}
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) :
    ∀ T ≥ 0, ∀ x : ℝ → Fin 3 → ℝ,
      ODE.IsLocalForwardODESol (viralField3 lam K beta gamma b delta) univ (x 0) T x →
      x 0 ∈ nonnegOrthant3 → ∀ t ∈ Icc 0 T, x t ∈ nonnegOrthant3 := by
  intro T hT x hx hx0 t ht; rw [mem_nonnegOrthant3_iff]
  refine mem_nonnegOrthant_of_inward_fin (contDiff_one_viralField3 lam K beta gamma b delta) hT
    hx.continuousOn (fun _ hs ↦ hx.hasDerivWithinAt_Ici hs) (mem_nonnegOrthant3_iff.mp hx0)
    (fun y hy i hyi ↦ ?_) t ht
  fin_cases i
  · change 0 ≤ viralField3 lam K beta gamma b delta y 0; simp [show y 0 = 0 from hyi]
  · change 0 ≤ viralField3 lam K beta gamma b delta y 1
    simp only [viralField3_apply_one, show y 1 = 0 from hyi, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg hbeta (hy 0)) (hy 2)
  · change 0 ≤ viralField3 lam K beta gamma b delta y 2
    simp only [viralField3_apply_two, show y 2 = 0 from hyi, mul_zero, sub_zero]
    exact mul_nonneg (mul_nonneg hb hgamma) (hy 1)

/-- Positive invariance of `nonnegOrthant3` under `viralField3` (`int.tex:41-45`). -/
theorem nonnegOrthant3_positivelyInvariant {lam K beta gamma b delta : ℝ}
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) :
    ODE.IsPositivelyInvariant (viralField3 lam K beta gamma b delta) nonnegOrthant3 :=
  fun _ hx hx0 t ht ↦ nonnegOrthant3_local_positivelyInvariant hbeta hgamma hb t ht _
    (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-- Decoupling (`int.tex:81-84`): at `β_y = β_v = 0`, `(x, y, v)` of `viroField` equals
`viralField3`, and `z' = -c * z ^ (eps + 1)`. -/
theorem viroField_decoupled_of_betaY_zero_betaV_zero (lam K beta rho gamma b delta c : ℝ)
    (eps : ℕ) (u : Fin 4 → ℝ) :
    (∀ i : Fin 3,
      viroField lam K beta rho 0 gamma b delta 0 c eps u i.castSucc =
        viralField3 lam K beta gamma b delta (fun j : Fin 3 ↦ u j.castSucc) i) ∧
      viroField lam K beta rho 0 gamma b delta 0 c eps u 3 = -(c * u 3 ^ (eps + 1)) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
  simp only [viroField_apply_three, zero_mul, mul_zero, zero_sub, pow_succ']; ring

/-- Pointwise rescaling of `viralField3` under `u = K • ũ` (`int.tex:47`, `3.tex:43`). -/
theorem viralField3_rescaled {lam K beta gamma b delta : ℝ} (hK : K ≠ 0) (hgamma : gamma ≠ 0)
    (u : Fin 3 → ℝ) :
    (K * gamma)⁻¹ • viralField3 lam K beta gamma b delta (K • u) =
      viralField3 (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma) u := by
  refine fun_fin_three_eq ?_ ?_ ?_ <;>
    · simp only [Pi.smul_apply, smul_eq_mul, viralField3_apply_zero, viralField3_apply_one,
        viralField3_apply_two, div_one, one_mul, mul_one]; field_simp [hK, hgamma]

/-- Trajectory derivative equivalence under `x̃(s) = K⁻¹ • x(s / γ)` (`int.tex:47`, `3.tex:43`). -/
theorem viralField3_rescaled_deriv {lam K beta gamma b delta : ℝ} (hK : 0 < K) (hgamma : 0 < gamma)
    {x : ℝ → Fin 3 → ℝ} {I J : Set ℝ} {s : ℝ}
    (hmaps : MapsTo (fun τ : ℝ ↦ τ / gamma) I J)
    (hx : HasDerivWithinAt x (viralField3 lam K beta gamma b delta (x (s / gamma))) J
      (s / gamma)) :
    HasDerivWithinAt (fun τ ↦ K⁻¹ • x (τ / gamma))
      (viralField3 (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma) (K⁻¹ • x (s / gamma)))
      I s := by
  have hd : HasDerivWithinAt (fun τ ↦ x (τ / gamma))
      (gamma⁻¹ • viralField3 lam K beta gamma b delta (x (s / gamma))) I s := by
    simpa only [Function.comp_def, one_div] using
      hx.scomp s ((hasDerivAt_id' s).div_const gamma).hasDerivWithinAt hmaps
  convert hd.const_smul K⁻¹ using 1
  rw [smul_smul, show K⁻¹ * gamma⁻¹ = (K * gamma)⁻¹ by ring,
    ← viralField3_rescaled hK.ne' hgamma.ne' (K⁻¹ • x (s / gamma)), smul_smul,
    mul_inv_cancel₀ hK.ne', one_smul]

private lemma viralField3_unscaled_deriv {lam K beta gamma b delta : ℝ}
    (hK : 0 < K) (hgamma : 0 < gamma) {x : ℝ → Fin 3 → ℝ} {I J : Set ℝ} {t : ℝ}
    (hmaps : MapsTo (fun τ : ℝ ↦ gamma * τ) I J)
    (hy : HasDerivWithinAt (fun τ ↦ K⁻¹ • x (τ / gamma))
      (viralField3 (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma)
        (K⁻¹ • x (gamma * t / gamma))) J (gamma * t)) :
    HasDerivWithinAt x (viralField3 lam K beta gamma b delta (x t)) I t := by
  have h1 : HasDerivWithinAt (fun τ ↦ K⁻¹ • x (gamma * τ / gamma))
      (gamma • viralField3 (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma)
        (K⁻¹ • x (gamma * t / gamma))) I t := by
    simpa only [Function.comp_def, mul_one] using
      hy.scomp t ((hasDerivAt_id' t).const_mul gamma).hasDerivWithinAt hmaps
  convert h1.const_smul K using 1
  · ext τ i; simp [mul_div_cancel_left₀ τ hgamma.ne', hK.ne']
  · rw [mul_div_cancel_left₀ t hgamma.ne', ← viralField3_rescaled hK.ne' hgamma.ne' (K⁻¹ • x t),
      smul_smul, smul_smul, mul_inv_cancel₀ (mul_ne_zero hK.ne' hgamma.ne'), one_smul,
      smul_smul, mul_inv_cancel₀ hK.ne', one_smul]

private lemma mem_inv_smul_image_iff {K : ℝ} (hK : K ≠ 0) {S : Set (Fin 3 → ℝ)} {u : Fin 3 → ℝ} :
    u ∈ (K⁻¹ • ·) '' S ↔ K • u ∈ S :=
  ⟨fun ⟨w, hw, h⟩ ↦ by rwa [← h, smul_smul, mul_inv_cancel₀ hK, one_smul],
   fun h ↦ ⟨K • u, h, by dsimp only; rw [smul_smul, inv_mul_cancel₀ hK, one_smul]⟩⟩

/-- Equivalence of local forward ODE solutions under `x = K * x̃`, `t̃ = γ * t`. -/
theorem isLocalForwardODESol_viralField3_rescaled_iff {lam K beta gamma b delta : ℝ}
    (hK : 0 < K) (hgamma : 0 < gamma) {S : Set (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ} {T : ℝ}
    {x : ℝ → Fin 3 → ℝ} :
    ODE.IsLocalForwardODESol (viralField3 lam K beta gamma b delta) S x₀ T x ↔
      ODE.IsLocalForwardODESol
        (viralField3 (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma))
        ((K⁻¹ • ·) '' S) (K⁻¹ • x₀) (gamma * T) (fun s ↦ K⁻¹ • x (s / gamma)) := by
  refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
  · have hm : MapsTo (fun τ : ℝ ↦ τ / gamma) (Icc 0 (gamma * T)) (Icc 0 T) := fun τ hτ ↦
      ⟨div_nonneg hτ.1 hgamma.le, (div_le_iff₀ hgamma).mpr (by linarith [hτ.2])⟩
    exact ⟨mul_nonneg hgamma.le hx.nonneg, by simp [hx.apply_zero],
      fun s hs ↦ ⟨x (s / gamma), hx.mem_domain (hm hs), rfl⟩,
      fun s hs ↦ viralField3_rescaled_deriv hK hgamma hm (hx.hasDerivWithinAt (hm hs))⟩
  · have hm : MapsTo (fun τ : ℝ ↦ gamma * τ) (Icc 0 T) (Icc 0 (gamma * T)) := fun τ hτ ↦
      ⟨mul_nonneg hgamma.le hτ.1, mul_le_mul_of_nonneg_left hτ.2 hgamma.le⟩
    exact ⟨nonneg_of_mul_nonneg_right hy.nonneg hgamma,
      by simpa only [zero_div, smul_smul, mul_inv_cancel₀ hK.ne', one_smul] using
        congrArg (K • ·) hy.apply_zero,
      fun t ht ↦ by simpa only [mem_inv_smul_image_iff hK.ne', mul_div_cancel_left₀ t hgamma.ne',
        smul_smul, mul_inv_cancel₀ hK.ne', one_smul] using hy.mem_domain (hm ht),
      fun t ht ↦ viralField3_unscaled_deriv hK hgamma hm (hy.hasDerivWithinAt (hm ht))⟩

/-- Equivalence of global forward ODE solutions under `x = K * x̃`, `t̃ = γ * t`. -/
theorem isGlobalForwardODESol_viralField3_rescaled_iff {lam K beta gamma b delta : ℝ}
    (hK : 0 < K) (hgamma : 0 < gamma) {S : Set (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ}
    {x : ℝ → Fin 3 → ℝ} :
    ODE.IsGlobalForwardODESol (viralField3 lam K beta gamma b delta) S x₀ x ↔
      ODE.IsGlobalForwardODESol
        (viralField3 (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma))
        ((K⁻¹ • ·) '' S) (K⁻¹ • x₀) (fun s ↦ K⁻¹ • x (s / gamma)) := by
  refine ⟨fun hx ↦ ?_, fun hy ↦ ?_⟩
  · have hm : MapsTo (fun τ : ℝ ↦ τ / gamma) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
      fun _ h ↦ div_nonneg h hgamma.le
    exact ⟨by simp [hx.apply_zero], fun s hs ↦ ⟨x (s / gamma), hx.mem_domain (hm hs), rfl⟩,
      fun s hs ↦ viralField3_rescaled_deriv hK hgamma hm (hx.hasDerivWithinAt (hm hs))⟩
  · have hm : MapsTo (fun τ : ℝ ↦ gamma * τ) (Ici (0 : ℝ)) (Ici (0 : ℝ)) :=
      fun _ h ↦ mul_nonneg hgamma.le h
    exact ⟨by simpa only [zero_div, smul_smul, mul_inv_cancel₀ hK.ne', one_smul] using
        congrArg (K • ·) hy.apply_zero,
      fun t ht ↦ by simpa only [mem_inv_smul_image_iff hK.ne', mul_div_cancel_left₀ t hgamma.ne',
        smul_smul, mul_inv_cancel₀ hK.ne', one_smul] using hy.mem_domain (hm ht),
      fun t ht ↦ viralField3_unscaled_deriv hK hgamma hm (hy.hasDerivWithinAt (hm ht))⟩

/-- Rescaling of `basicReprNumber`, `bCrit`, `viralE0`, `viralEK`, `viralEStar`,
and `viralJacobian3` (`int.tex:47`, `3.tex:43`). -/
theorem viral3_rescaled_quantities {lam K beta gamma b delta : ℝ}
    (hK : 0 < K) (hgamma : 0 < gamma) (u : Fin 3 → ℝ) :
    basicReprNumber 1 (beta * K / gamma) b (delta / gamma) = basicReprNumber K beta b delta ∧
      bCrit 1 (beta * K / gamma) (delta / gamma) = bCrit K beta delta ∧
      K⁻¹ • viralE0 = viralE0 ∧ K⁻¹ • viralEK K = viralEK 1 ∧
      K⁻¹ • viralEStar lam K beta gamma b delta =
        viralEStar (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma) ∧
      viralJacobian3 lam K beta gamma b delta (K • u) =
        gamma • viralJacobian3 (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma) u := by
  refine ⟨by simp only [basicReprNumber_def, mul_one]; field_simp [hgamma.ne'],
    by simp only [bCrit_def, mul_one]; field_simp [hgamma.ne'],
    fun_fin_three_eq (by simp) (by simp) (by simp),
    fun_fin_three_eq (by simp [hK.ne']) (by simp) (by simp), fun_fin_three_eq ?_ ?_ ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, viralEStar_apply_zero]; field_simp [hK.ne', hgamma.ne']
  · simp only [Pi.smul_apply, smul_eq_mul, viralEStar_apply_one, one_mul]
    field_simp [hK.ne', hgamma.ne']
  · simp only [Pi.smul_apply, smul_eq_mul, viralEStar_apply_two, one_div]
    field_simp [hK.ne', hgamma.ne']
  · refine mat_fin_three_eq ?_ ?_ ?_ ?_ (by simp) ?_ ?_ ?_ ?_ <;>
      · simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, viralJacobian3_0_0,
          viralJacobian3_0_1, viralJacobian3_0_2, viralJacobian3_1_0, viralJacobian3_1_2,
          viralJacobian3_2_0, viralJacobian3_2_1, viralJacobian3_2_2, div_one, mul_one]
        field_simp [hK.ne', hgamma.ne']

theorem viralDomain3_image_inv_smul {K gamma b delta : ℝ} (hK : 0 < K) (hgamma : 0 < gamma) :
    (K⁻¹ • ·) '' viralDomain3 K gamma b delta = viralDomain3 1 1 b (delta / gamma) := by
  ext u; rw [mem_inv_smul_image_iff hK.ne', mem_viralDomain3_iff, mem_viralDomain3_iff]
  refine ⟨fun ⟨hnn, hsum, hv⟩ ↦ ⟨fun i ↦ nonneg_of_mul_nonneg_right (hnn i) hK,
    le_of_mul_le_mul_left (by simpa [mul_add] using hsum) hK, le_of_mul_le_mul_left ?_ hK⟩,
    fun ⟨hnn, hsum, hv⟩ ↦ ⟨fun i ↦ mul_nonneg hK.le (hnn i),
      by simpa [mul_add] using mul_le_mul_of_nonneg_left hsum hK.le, ?_⟩⟩
  · simpa only [Pi.smul_apply, smul_eq_mul, mul_one] using hv.trans_eq (by field_simp [hgamma.ne'])
  · simpa only [Pi.smul_apply, smul_eq_mul] using
      (mul_le_mul_of_nonneg_left hv hK.le).trans_eq (by field_simp [hgamma.ne'])

theorem posOrthant3_image_inv_smul {K : ℝ} (hK : 0 < K) :
    (K⁻¹ • ·) '' posOrthant3 = posOrthant3 := by
  ext u; rw [mem_inv_smul_image_iff hK.ne', mem_posOrthant3_iff, mem_posOrthant3_iff]
  exact ⟨fun h i ↦ pos_of_mul_pos_right (h i) hK.le, fun h i ↦ mul_pos hK (h i)⟩

theorem nonnegOrthant3_image_inv_smul {K : ℝ} (hK : 0 < K) :
    (K⁻¹ • ·) '' nonnegOrthant3 = nonnegOrthant3 := by
  ext u; rw [mem_inv_smul_image_iff hK.ne', mem_nonnegOrthant3_iff, mem_nonnegOrthant3_iff]
  exact ⟨fun h i ↦ nonneg_of_mul_nonneg_right (h i) hK, fun h i ↦ mul_nonneg hK.le (h i)⟩

/-- Transfer of `ODE.IsLocalUnstableOn` from the rescaled `(1, 1)` system back to `(K, γ)`. -/
theorem isLocalUnstableOn_viralField3_of_rescaled {lam K beta gamma b delta : ℝ}
    (hK : 0 < K) (hgamma : 0 < gamma) {S : Set (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ}
    (hinst : ODE.IsLocalUnstableOn
      (viralField3 (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma))
      ((K⁻¹ • ·) '' S) (K⁻¹ • x₀)) :
    ODE.IsLocalUnstableOn (viralField3 lam K beta gamma b delta) S x₀ := by
  obtain ⟨hx₀_img, hf0, ε, hε, hinst'⟩ := hinst
  have hx₀ : x₀ ∈ S := by
    simpa only [mem_inv_smul_image_iff hK.ne', smul_smul, mul_inv_cancel₀ hK.ne', one_smul]
      using hx₀_img
  have hf0' : viralField3 lam K beta gamma b delta x₀ = 0 := by
    have h1 := viralField3_rescaled (lam := lam) (beta := beta) (b := b) (delta := delta)
      hK.ne' hgamma.ne' (K⁻¹ • x₀)
    rw [smul_smul, mul_inv_cancel₀ hK.ne', one_smul, hf0] at h1
    simpa only [smul_smul, mul_inv_cancel₀ (mul_ne_zero hK.ne' hgamma.ne'), one_smul,
      smul_zero] using congrArg ((K * gamma) • ·) h1
  refine ⟨hx₀, hf0', K * ε, mul_pos hK hε, fun δ hδ ↦ ?_⟩
  obtain ⟨T, hT, y, hy, hy0, hyT⟩ := hinst' (K⁻¹ * δ) (mul_pos (inv_pos.mpr hK) hδ)
  let x : ℝ → Fin 3 → ℝ := fun t ↦ K • y (gamma * t)
  have hy' : ODE.IsLocalForwardODESol
      (viralField3 (lam / gamma) 1 (beta * K / gamma) 1 b (delta / gamma))
      ((K⁻¹ • ·) '' S) (K⁻¹ • x 0) (gamma * (T / gamma)) (fun s ↦ K⁻¹ • x (s / gamma)) := by
    simpa only [x, mul_div_cancel₀ _ hgamma.ne', mul_zero, smul_smul,
      inv_mul_cancel₀ hK.ne', one_smul] using hy
  have hns (u : Fin 3 → ℝ) : ‖K • u‖ = K * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg hK.le]
  refine ⟨T / gamma, div_nonneg hT hgamma.le, x,
    (isLocalForwardODESol_viralField3_rescaled_iff hK hgamma).mpr hy', ?_, ?_⟩
  · rw [show x 0 - x₀ = K • (y 0 - K⁻¹ • x₀) by simp [x, smul_sub, smul_smul, hK.ne'], hns]
    exact (mul_lt_mul_of_pos_left hy0 hK).trans_eq (by field_simp [hK.ne'])
  · rw [show x (T / gamma) - x₀ = K • (y T - K⁻¹ • x₀) by
      simp [x, mul_div_cancel₀ T hgamma.ne', smul_sub, smul_smul, hK.ne'], hns]
    exact mul_le_mul_of_nonneg_left hyT hK.le

/-! ### 2. Invariant Domain and Global Well-Posedness -/

/-- Local forward invariance of `viralDomain3` under `viralField3` (`3.tex:8`). -/
theorem viralDomain3_local_positivelyInvariant {lam K beta gamma b delta : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b)
    (hdelta : 0 < delta) :
    ∀ T ≥ 0, ∀ x : ℝ → Fin 3 → ℝ,
      ODE.IsLocalForwardODESol (viralField3 lam K beta gamma b delta) univ (x 0) T x →
      x 0 ∈ viralDomain3 K gamma b delta → ∀ t ∈ Icc 0 T, x t ∈ viralDomain3 K gamma b delta := by
  intro T hT x hx hx0; rw [mem_viralDomain3_iff] at hx0
  have hnn : ∀ t ∈ Icc 0 T, ∀ i, 0 ≤ x t i := fun t ht ↦
    mem_nonnegOrthant3_iff.mp (nonnegOrthant3_local_positivelyInvariant hbeta hgamma hb T hT x hx
      (mem_nonnegOrthant3_iff.mpr hx0.1) t ht)
  have hsum : ∀ t ∈ Icc 0 T, x t 0 + x t 1 ≤ K := fun t ht ↦
    le_of_hasDerivWithinAt_nonpos_of_ge (M := 0)
      (((continuous_apply (0 : Fin 3)).comp_continuousOn hx.continuousOn).add
        ((continuous_apply (1 : Fin 3)).comp_continuousOn hx.continuousOn))
      (fun s hs ↦ (proj_hasDerivWithinAt (hx.hasDerivWithinAt_Ici hs) 0).add
        (proj_hasDerivWithinAt (hx.hasDerivWithinAt_Ici hs) 1)) hx0.2.1
      (fun s hs hge ↦ by
        dsimp only [Function.comp_apply, Pi.add_apply] at hge
        have hfac : 1 - (x s 0 + x s 1) / K ≤ 0 := by rw [sub_nonpos, one_le_div hK]; exact hge
        have h1 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hlam (hnn s (Ico_subset_Icc_self hs) 0)) hfac
        have h2 := mul_nonneg hgamma (hnn s (Ico_subset_Icc_self hs) 1)
        simp only [viralField3_apply_zero, viralField3_apply_one, zero_mul]; linarith) ht
  have hvb : ∀ t ∈ Icc 0 T, x t 2 ≤ b * gamma * K / delta := fun t ht ↦
    le_of_hasDerivWithinAt_nonpos_of_ge (M := 0)
      ((continuous_apply (2 : Fin 3)).comp_continuousOn hx.continuousOn)
      (fun s hs ↦ proj_hasDerivWithinAt (hx.hasDerivWithinAt_Ici hs) 2) hx0.2.2
      (fun s hs hge ↦ by
        dsimp only [Function.comp_apply] at hge; have hsI := Ico_subset_Icc_self hs
        have hb1 := mul_le_mul_of_nonneg_left
          (by linarith [hnn s hsI 0, hsum s hsI] : x s 1 ≤ K) (mul_nonneg hb hgamma)
        have hb2 : b * gamma * K ≤ delta * x s 2 := by linarith [(div_le_iff₀ hdelta).mp hge]
        have ht0 := mul_nonneg (mul_nonneg hbeta (hnn s hsI 0)) (hnn s hsI 2)
        simp only [viralField3_apply_two, zero_mul]; linarith) ht
  intro t ht; rw [mem_viralDomain3_iff]; exact ⟨hnn t ht, hsum t ht, hvb t ht⟩

/-- Positive invariance of `viralDomain3` under `viralField3` (`3.tex:8`). -/
theorem viralDomain3_positivelyInvariant {lam K beta gamma b delta : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b)
    (hdelta : 0 < delta) :
    ODE.IsPositivelyInvariant (viralField3 lam K beta gamma b delta)
      (viralDomain3 K gamma b delta) :=
  fun _ hx hx0 t ht ↦ viralDomain3_local_positivelyInvariant hlam hK hbeta hgamma hb hdelta t ht _
    (hx.restrict_Icc ht) hx0 t ⟨ht, le_rfl⟩

/-- Global existence and uniqueness on `[0, ∞)` inside `viralDomain3` via `CompactExit`. -/
theorem exists_globalForwardODESol_viralDomain3 {lam K beta gamma b delta : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b)
    (hdelta : 0 < delta) {u₀ : Fin 3 → ℝ} (hu₀ : u₀ ∈ viralDomain3 K gamma b delta) :
    ∃ x : ℝ → Fin 3 → ℝ,
      ODE.IsGlobalForwardODESol (viralField3 lam K beta gamma b delta)
        (viralDomain3 K gamma b delta) u₀ x ∧
      ∀ y : ℝ → Fin 3 → ℝ,
        ODE.IsGlobalForwardODESol (viralField3 lam K beta gamma b delta)
          (viralDomain3 K gamma b delta) u₀ y → EqOn y x (Ici 0) := by
  obtain ⟨x, hx_univ, hx_trap, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (viralField3_locallyLipschitzOn lam K beta gamma b delta)
    (isCompact_viralDomain3 K gamma b delta) (subset_univ _) hu₀
    fun T hT y hy t ht ↦ viralDomain3_local_positivelyInvariant hlam hK hbeta hgamma hb hdelta
      T hT y (by simpa [hy.apply_zero] using hy) (by simpa [hy.apply_zero] using hu₀) t ht
  exact ⟨x, ⟨hx_univ.apply_zero, hx_trap, hx_univ.2.2⟩,
    fun y hy ↦ huniq y (hy.mono_domain (subset_univ _))⟩

/-! ### 3. Equilibria of the 3D Viral Model (`3.tex:18-48`) -/

@[simp] theorem viralField3_viralE0 (lam K beta gamma b delta : ℝ) :
    viralField3 lam K beta gamma b delta viralE0 = 0 :=
  fun_fin_three_eq (by simp) (by simp) (by simp)

theorem viralField3_viralEK {K : ℝ} (hK : K ≠ 0) (lam beta gamma b delta : ℝ) :
    viralField3 lam K beta gamma b delta (viralEK K) = 0 :=
  fun_fin_three_eq (by simp [div_self hK]) (by simp) (by simp)

theorem viralField3_viralEStar {lam K beta gamma b delta : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hb : b - 1 ≠ 0)
    (hden : K * beta * gamma * (b - 1) + lam * delta ≠ 0) :
    viralField3 lam K beta gamma b delta (viralEStar lam K beta gamma b delta) = 0 := by
  set D := K * beta * gamma * (b - 1) + lam * delta; have hD : D ≠ 0 := hden
  refine fun_fin_three_eq ?_ ?_ ?_ <;>
    · simp only [viralField3_apply_zero, viralField3_apply_one, viralField3_apply_two,
        viralEStar_apply_zero, viralEStar_apply_one, viralEStar_apply_two, Pi.zero_apply]
      rw [show K * beta * gamma * (b - 1) + lam * delta = D from rfl]
      field_simp [hK, hbeta, hb, hD]; dsimp only [D]; ring

theorem viralEStar_eq_viralEK_at_bCrit {lam K beta gamma delta : ℝ}
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hdelta : delta ≠ 0)
    (hden : K * beta * gamma * (bCrit K beta delta - 1) + lam * delta ≠ 0) :
    viralEStar lam K beta gamma (bCrit K beta delta) delta = viralEK K := by
  refine fun_fin_three_eq ?_ ?_ ?_ <;>
    · simp only [viralEStar_apply_zero, viralEStar_apply_one, viralEStar_apply_two,
        viralEK_apply_zero, viralEK_apply_one, viralEK_apply_two]
      try rw [div_eq_iff hden, zero_mul]
      simp only [bCrit_def]; field_simp [hK, hbeta, hdelta]; ring

theorem viralEStar_mem_posOrthant3_iff {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta) :
    viralEStar lam K beta gamma b delta ∈ posOrthant3 ↔ 1 < basicReprNumber K beta b delta := by
  rw [one_lt_basicReprNumber_iff hK hbeta hdelta, bCrit_def, mem_posOrthant3_iff]; constructor
  · intro h
    have h0 : 0 < delta / (beta * (b - 1)) := by simpa only [viralEStar_apply_zero] using h 0
    have hb1 : 0 < b - 1 := by
      by_contra hle; push Not at hle
      have := div_nonpos_of_nonneg_of_nonpos hdelta.le (mul_nonpos_of_nonneg_of_nonpos hbeta.le hle)
      linarith
    have hden : 0 < K * beta * gamma * (b - 1) + lam * delta := by positivity
    have h2 : 0 < lam * (gamma / beta) * (K * beta * (b - 1) - delta) /
        (K * beta * gamma * (b - 1) + lam * delta) := by
      simpa only [viralEStar_apply_two] using h 2
    have hnum : 0 < K * beta * (b - 1) - delta :=
      pos_of_mul_pos_right (by simpa using (lt_div_iff₀ hden).mp h2) (by positivity)
    linarith [(div_lt_iff₀ (mul_pos hbeta hK)).mpr (by linarith : delta < (b - 1) * (beta * K))]
  · intro hb
    have hpos : 0 < delta / (beta * K) := by positivity
    have hb1 : 0 < b - 1 := by linarith
    have hnum : 0 < K * beta * (b - 1) - delta := by
      linarith [(div_lt_iff₀ (mul_pos hbeta hK)).mp (by linarith : delta / (beta * K) < b - 1)]
    have hden : 0 < K * beta * gamma * (b - 1) + lam * delta := by positivity
    intro i; rcases i with ⟨_ | _ | _ | i, hi⟩
    · change 0 < viralEStar lam K beta gamma b delta 0; rw [viralEStar_apply_zero]; positivity
    · change 0 < viralEStar lam K beta gamma b delta 1; rw [viralEStar_apply_one]; positivity
    · change 0 < viralEStar lam K beta gamma b delta 2; rw [viralEStar_apply_two]; positivity
    · omega

/-- `viralEStar` lies in the topological interior of `viralDomain3` whenever `1 < R_0`. -/
theorem viralEStar_mem_nhds_viralDomain3 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    viralDomain3 K gamma b delta ∈ 𝓝 (viralEStar lam K beta gamma b delta) := by
  have hpos := mem_posOrthant3_iff.mp
    ((viralEStar_mem_posOrthant3_iff hlam hK hbeta hgamma hdelta).mpr hR0)
  have hb0 : bCrit K beta delta < b := (one_lt_basicReprNumber_iff hK hbeta hdelta).mp hR0
  have hb1_pos : 0 < b - 1 := by have := one_lt_bCrit hK hbeta hdelta; linarith
  have heq0 := viralField3_viralEStar (lam := lam) (K := K) (beta := beta) (gamma := gamma)
    (b := b) (delta := delta) hK.ne' hbeta.ne' hb1_pos.ne' (by positivity)
  set E := viralEStar lam K beta gamma b delta
  have h0_eq : lam * E 0 * (1 - (E 0 + E 1) / K) = beta * E 0 * E 2 := by
    have := congrFun heq0 0; simp only [viralField3_apply_zero, Pi.zero_apply] at this; linarith
  have h2_eq : b * gamma * E 1 = beta * E 0 * E 2 + delta * E 2 := by
    have := congrFun heq0 2; simp only [viralField3_apply_two, Pi.zero_apply] at this; linarith
  have hsum_lt : E 0 + E 1 < K := by
    have hfac : 0 < 1 - (E 0 + E 1) / K := pos_of_mul_pos_right
      (h0_eq.symm ▸ mul_pos (mul_pos hbeta (hpos 0)) (hpos 2)) (mul_pos hlam (hpos 0)).le
    rwa [sub_pos, div_lt_one hK] at hfac
  have hv_lt : E 2 < b * gamma * K / delta := by
    have hb_pos : 0 < b := by linarith
    have : 0 < beta * E 0 * E 2 := mul_pos (mul_pos hbeta (hpos 0)) (hpos 2)
    have : b * gamma * E 1 < b * gamma * K :=
      mul_lt_mul_of_pos_left (by linarith [hpos 0, hsum_lt]) (mul_pos hb_pos hgamma)
    exact (lt_div_iff₀ hdelta).mpr (by linarith)
  let U : Set (Fin 3 → ℝ) := (⋂ i : Fin 3, {u | 0 < u i}) ∩
    ({u | u 0 + u 1 < K} ∩ {u | u 2 < b * gamma * K / delta})
  have hU_open : IsOpen U :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)).inter
      ((isOpen_lt ((continuous_apply (0 : Fin 3)).add (continuous_apply (1 : Fin 3)))
        continuous_const).inter (isOpen_lt (continuous_apply (2 : Fin 3)) continuous_const))
  exact mem_of_superset (hU_open.mem_nhds ⟨mem_iInter.mpr hpos, hsum_lt, hv_lt⟩) fun _ hu ↦
    mem_viralDomain3_iff.mpr ⟨fun i ↦ (mem_iInter.mp hu.1 i).le, hu.2.1.le, hu.2.2.le⟩

theorem viralEStar_mem_viralDomain3_of_one_lt_R0 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    viralEStar lam K beta gamma b delta ∈ viralDomain3 K gamma b delta :=
  mem_of_mem_nhds (viralEStar_mem_nhds_viralDomain3 hlam hK hbeta hgamma hdelta hR0)

/-- Complete characterization of equilibria of `viralField3` in `nonnegOrthant3` (`3.tex:18-22`). -/
theorem viralField3_eq_zero_iff_nonnegOrthant3 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    {u : Fin 3 → ℝ} (hu : u ∈ nonnegOrthant3) :
    viralField3 lam K beta gamma b delta u = 0 ↔
      u = viralE0 ∨ u = viralEK K ∨
        (1 < basicReprNumber K beta b delta ∧ u = viralEStar lam K beta gamma b delta) := by
  rw [mem_nonnegOrthant3_iff] at hu; constructor
  · intro hzero
    have he0 : lam * u 0 * (1 - (u 0 + u 1) / K) - beta * u 0 * u 2 = 0 := by
      simpa [viralField3_apply_zero] using congrFun hzero 0
    have he1 : beta * u 0 * u 2 - gamma * u 1 = 0 := by
      simpa [viralField3_apply_one] using congrFun hzero 1
    have he2 : b * gamma * u 1 - beta * u 0 * u 2 - delta * u 2 = 0 := by
      simpa [viralField3_apply_two] using congrFun hzero 2
    by_cases hv : u 2 = 0
    · have hy0 : u 1 = 0 := (mul_eq_zero.mp (by
        rw [hv, mul_zero, zero_sub, neg_eq_zero] at he1; exact he1)).resolve_left hgamma.ne'
      have hx_mul : lam * u 0 * (1 - u 0 / K) = 0 := by
        rw [hv, hy0, add_zero, mul_zero, sub_zero] at he0; exact he0
      rcases mul_eq_zero.mp hx_mul with h0 | h1
      · exact Or.inl (fun_fin_three_eq (by simp [(mul_eq_zero.mp h0).resolve_left hlam.ne'])
          (by simp [hy0]) (by simp [hv]))
      · exact Or.inr (Or.inl (fun_fin_three_eq
          (by simp [(div_eq_one_iff_eq hK.ne').mp (by linarith)]) (by simp [hy0]) (by simp [hv])))
    · have hv_pos : 0 < u 2 := lt_of_le_of_ne (hu 2) (Ne.symm hv)
      have hbx : (b - 1) * beta * u 0 = delta := by
        have hm : ((b - 1) * beta * u 0 - delta) * u 2 = 0 := by linear_combination he2 + b * he1
        linarith [(mul_eq_zero.mp hm).resolve_right hv_pos.ne']
      have hb1_pos : 0 < b - 1 := by
        by_contra hle; push Not at hle
        have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hbeta.le) (hu 0)
        linarith
      have hx_eq : u 0 = delta / (beta * (b - 1)) := by
        rw [eq_div_iff (mul_pos hbeta hb1_pos).ne']; linarith
      have hx_pos : 0 < u 0 := by rw [hx_eq]; exact div_pos hdelta (mul_pos hbeta hb1_pos)
      have hy_eq : u 1 = beta * u 0 * u 2 / gamma := by rw [eq_div_iff hgamma.ne']; linarith
      have hden_pos : 0 < K * beta * gamma * (b - 1) + lam * delta := by positivity
      have he0' : lam * (1 - (u 0 + u 1) / K) = beta * u 2 := by
        have hfac : u 0 * (lam * (1 - (u 0 + u 1) / K) - beta * u 2) = 0 := by
          linear_combination he0
        linarith [(mul_eq_zero.mp hfac).resolve_left hx_pos.ne']
      have hv_eq : u 2 = lam * (gamma / beta) * (K * beta * (b - 1) - delta) /
          (K * beta * gamma * (b - 1) + lam * delta) := by
        rw [eq_div_iff hden_pos.ne']
        have hmul := congrArg (· * (K * beta * gamma * (b - 1))) he0'; rw [hy_eq, hx_eq] at hmul
        field_simp [hK.ne', hbeta.ne', hgamma.ne', hb1_pos.ne'] at hmul ⊢; linarith
      have hnum_pos : 0 < K * beta * (b - 1) - delta := by
        by_contra hle; push Not at hle
        have := hv_eq ▸ div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle) hden_pos.le
        linarith
      have hR0 : 1 < basicReprNumber K beta b delta := by
        rw [one_lt_basicReprNumber_iff hK hbeta hdelta, bCrit_def]
        linarith [(div_lt_iff₀ (mul_pos hbeta hK)).mpr (by linarith : delta < (b - 1) * (beta * K))]
      refine Or.inr (Or.inr ⟨hR0, fun_fin_three_eq
        (by simpa only [viralEStar_apply_zero] using hx_eq) ?_
        (by simpa only [viralEStar_apply_two] using hv_eq)⟩)
      rw [hy_eq, hx_eq, hv_eq, viralEStar_apply_one]
      field_simp [hbeta.ne', hgamma.ne', hb1_pos.ne', hden_pos.ne']
  · rintro (rfl | rfl | ⟨hR0, rfl⟩)
    · exact viralField3_viralE0 lam K beta gamma b delta
    · exact viralField3_viralEK hK.ne' lam beta gamma b delta
    · have hb0 : bCrit K beta delta < b := (one_lt_basicReprNumber_iff hK hbeta hdelta).mp hR0
      have hb1_pos : 0 < b - 1 := by have := one_lt_bCrit hK hbeta hdelta; linarith
      exact viralField3_viralEStar hK.ne' hbeta.ne' hb1_pos.ne' (by positivity)

/-! ### 4. Stability of `E_0` and `E_K` (`3.tex:24-33`) -/

/-- Explicit characteristic polynomial of `viralJacobian3` at `E_0 = (0, 0, 0)` (`3.tex:24`). -/
theorem viralJacobian3_viralE0_charpoly (lam K beta gamma b delta : ℝ) :
    (viralJacobian3 lam K beta gamma b delta viralE0).charpoly =
      (X - C lam) * (X + C gamma) * (X + C delta) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [viralJacobian3_0_0, viralJacobian3_0_1, viralJacobian3_0_2, viralJacobian3_1_0,
    viralJacobian3_1_1, viralJacobian3_1_2, viralJacobian3_2_0, viralJacobian3_2_1,
    viralJacobian3_2_2, viralE0_apply_zero, viralE0_apply_one, viralE0_apply_two,
    mul_zero, add_zero, zero_div, sub_zero, map_zero, map_add, map_sub, map_mul, map_neg]
  ring

/-- `E_0` is unstable on `viralDomain3` when `λ > 0` (`3.tex:24`). -/
theorem isLocalUnstableOn_viralE0_viralDomain3 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b)
    (hdelta : 0 < delta) :
    ODE.IsLocalUnstableOn (viralField3 lam K beta gamma b delta)
      (viralDomain3 K gamma b delta) viralE0 := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let ε : ℝ := min (K / 8) (lam / (4 * (beta + 1)))
  have hE0 : viralE0 ∈ viralDomain3 K gamma b delta := mem_viralDomain3_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp, by simp [hK.le], by simp only [viralE0_apply_two]; positivity⟩
  refine isLocalUnstableOn_of_linear_growth_invariant (ε := ε)
    (contDiff_one_viralField3 lam K beta gamma b delta)
    (viralDomain3_local_positivelyInvariant hlam.le hK hbeta hgamma hb hdelta) hE0
    (viralField3_viralE0 lam K beta gamma b delta) L (lt_min (by positivity) (by positivity))
    (half_pos hlam) ?_ ?_
  · intro u hu hnorm; rw [mem_viralDomain3_iff] at hu
    have hlt (i : Fin 3) : u i < ε := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (hu.1 i),
        show viralE0 i = 0 by fin_cases i <;> simp, sub_zero] using
        (norm_le_pi_norm (u - viralE0) i).trans_lt hnorm
    have hsum_bd : 3 / 4 ≤ 1 - (u 0 + u 1) / K := by
      have : u 0 + u 1 ≤ K / 4 := by
        linarith [hlt 0, hlt 1, min_le_left (K / 8) (lam / (4 * (beta + 1)))]
      rw [le_sub_comm]; norm_num; exact (div_le_iff₀ hK).mpr (by linarith)
    have hbeta_bd : beta * u 2 ≤ lam / 4 := calc
      beta * u 2 ≤ (beta + 1) * (lam / (4 * (beta + 1))) :=
        mul_le_mul (by linarith) ((hlt 2).le.trans (min_le_right _ _)) (hu.1 2) (by positivity)
      _ = lam / 4 := by field_simp [show beta + 1 ≠ 0 by linarith]
    have hrate : lam / 2 ≤ lam * (1 - (u 0 + u 1) / K) - beta * u 2 := by
      have := mul_le_mul_of_nonneg_left hsum_bd hlam.le; linarith
    simp only [L, ContinuousLinearMap.proj_apply, viralE0_apply_zero, sub_zero,
      viralField3_apply_zero]
    linarith [mul_le_mul_of_nonneg_right hrate (hu.1 0)]
  · intro d hd; let t : ℝ := min (d / 2) (K / 2)
    have ht : 0 < t := lt_min (half_pos hd) (half_pos hK)
    have ht_lt : t < d := (min_le_left _ _).trans_lt (half_lt_self hd)
    refine ⟨![t, 0, 0], mem_viralDomain3_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [ht.le],
        by simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero]
           exact (min_le_right _ _).trans (by linarith),
        by simp only [Fin.isValue, Matrix.cons_val]; positivity⟩,
      (pi_norm_lt_iff hd).mpr fun i ↦ by
        fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos ht, ht_lt, hd],
      by simpa [L] using ht⟩

/-- `E_0` is unstable on `nonnegOrthant3` when `λ > 0`. -/
theorem isLocalUnstableOn_viralE0_nonnegOrthant3 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b)
    (hdelta : 0 < delta) :
    ODE.IsLocalUnstableOn (viralField3 lam K beta gamma b delta) nonnegOrthant3 viralE0 :=
  (isLocalUnstableOn_viralE0_viralDomain3 hlam hK hbeta hgamma hb hdelta).mono_domain
    viralDomain3_subset_nonnegOrthant3

/-- `E_0` is not Lyapunov stable on `ℝ^3` when `λ > 0` (`3.tex:24`). -/
theorem not_isLyapunovStable_viralE0 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b)
    (hdelta : 0 < delta) :
    ¬ ODE.IsLyapunovStable (viralField3 lam K beta gamma b delta) viralE0 :=
  not_isLyapunovStable_of_unstable (isLocalUnstableOn_viralE0_viralDomain3 hlam hK hbeta hgamma hb
    hdelta)

/-- Explicit characteristic polynomial of `viralJacobian3` at `E_K = (K, 0, 0)` (`3.tex:24-27`). -/
theorem viralJacobian3_viralEK_charpoly {K beta delta : ℝ} (hK : K ≠ 0)
    (hden : beta * K + delta ≠ 0) (lam gamma b : ℝ) :
    (viralJacobian3 lam K beta gamma b delta (viralEK K)).charpoly =
      (X + C lam) * (X ^ 2 + C (gamma + beta * K + delta) * X +
        C (gamma * (beta * K + delta) * (1 - basicReprNumber K beta b delta))) := by
  let M := viralJacobian3 lam K beta gamma b delta (viralEK K)
  have htr : M.trace = -(lam + gamma + beta * K + delta) := by
    rw [Matrix.trace_fin_three]
    simp only [M, viralJacobian3_0_0, viralJacobian3_1_1, viralJacobian3_2_2, viralEK_apply_zero,
      viralEK_apply_one, viralEK_apply_two]
    field_simp [hK]; ring
  have hm2 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) =
      lam * (gamma + beta * K + delta) + gamma * (beta * K + delta - b * (beta * K)) := by
    simp only [M, viralJacobian3_0_0, viralJacobian3_0_1, viralJacobian3_0_2, viralJacobian3_1_0,
      viralJacobian3_1_1, viralJacobian3_1_2, viralJacobian3_2_0, viralJacobian3_2_1,
      viralJacobian3_2_2, viralEK_apply_zero, viralEK_apply_one, viralEK_apply_two]
    field_simp [hK]; ring
  have hdet : M.det = -(lam * gamma * (beta * K + delta - b * (beta * K))) := by
    rw [Matrix.det_fin_three]
    simp only [M, viralJacobian3_0_0, viralJacobian3_0_1, viralJacobian3_0_2, viralJacobian3_1_0,
      viralJacobian3_1_1, viralJacobian3_1_2, viralJacobian3_2_0, viralJacobian3_2_1,
      viralJacobian3_2_2, viralEK_apply_zero, viralEK_apply_one, viralEK_apply_two]
    field_simp [hK]; ring
  rw [Matrix.charpoly_fin_three_eq]; change X ^ 3 - C M.trace * X ^ 2 + C _ * X - C M.det = _
  rw [htr, hm2, hdet, basicReprNumber_def,
    show gamma * (beta * K + delta) * (1 - beta * K / (beta * K + delta) * b) =
      gamma * (beta * K + delta - b * (beta * K)) by field_simp [hden]]
  simp only [map_add, map_sub, map_mul, map_neg]; ring

/-- `E_K` has Hurwitz-stable Jacobian if and only if `R_0 < 1` (`3.tex:24-27`). -/
theorem isHurwitzStable_viralJacobian3_viralEK_iff {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hgamma : 0 < gamma) (hdelta : 0 < delta) :
    (viralJacobian3 lam K beta gamma b delta (viralEK K)).IsHurwitzStable ↔
      basicReprNumber K beta b delta < 1 := by
  let p : ℝ := gamma + beta * K + delta
  let q : ℝ := gamma * (beta * K + delta) * (1 - basicReprNumber K beta b delta)
  have hden_pos : 0 < beta * K + delta := by positivity
  have hchar : (viralJacobian3 lam K beta gamma b delta (viralEK K)).charpoly =
      X ^ 3 + C (lam + p) * X ^ 2 + C (lam * p + q) * X + C (lam * q) := by
    rw [viralJacobian3_viralEK_charpoly hK.ne' hden_pos.ne']
    simp only [p, q, map_add, map_mul]; ring
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly hchar]; have hp_pos : 0 < p := by positivity
  refine ⟨fun ⟨_, _, hq_pos, _⟩ ↦ ?_, fun hR0 ↦ ?_⟩
  · linarith [pos_of_mul_pos_right (pos_of_mul_pos_right hq_pos hlam.le)
      (mul_pos hgamma hden_pos).le]
  · have hq_pos : 0 < q := mul_pos (mul_pos hgamma hden_pos) (sub_pos.mpr hR0)
    have hpos : 0 < lam * (lam + p) * p + p * q := by positivity
    exact ⟨by linarith, by positivity, mul_pos hlam hq_pos, by linarith⟩

/-- Local asymptotic stability of `E_K` when `R_0 < 1` (`3.tex:24-27`). -/
theorem isLocallyAsymptoticallyStable_viralEK_of_R0_lt_one {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : basicReprNumber K beta b delta < 1) :
    ODE.IsLocallyAsymptoticallyStable (viralField3 lam K beta gamma b delta) (viralEK K) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    (viralField3_viralEK hK.ne' lam beta gamma b delta)
    (hasFDerivAt_viralField3 lam K beta gamma b delta (viralEK K))
    ((isHurwitzStable_viralJacobian3_viralEK_iff hlam hK hbeta hgamma hdelta).mpr hR0)

/-- `E_K` is unstable on `viralDomain3` when `R_0 > 1` (`3.tex:24-27`). -/
theorem isLocalUnstableOn_viralEK_viralDomain3_of_one_lt_R0 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ODE.IsLocalUnstableOn (viralField3 lam K beta gamma b delta)
      (viralDomain3 K gamma b delta) (viralEK K) := by
  have hden_pos : 0 < beta * K + delta := by positivity
  let p : ℝ := gamma + beta * K + delta
  let q : ℝ := gamma * (beta * K + delta) * (1 - basicReprNumber K beta b delta)
  have hq_neg : q < 0 := mul_neg_of_pos_of_neg (mul_pos hgamma hden_pos) (sub_neg.mpr hR0)
  let Q : ℝ → ℝ := fun r ↦ r ^ 2 + p * r + q
  have hQR : 0 < Q (|p| + |q| + 1) := by
    nlinarith [sq_nonneg (|p| + |q| + 1), abs_nonneg p, abs_nonneg q, neg_abs_le p, neg_abs_le q]
  obtain ⟨mu, hmu_mem, hmu_eq⟩ := intermediate_value_Icc (by positivity : 0 ≤ |p| + |q| + 1)
    (by fun_prop : ContinuousOn Q (Icc 0 (|p| + |q| + 1))) ⟨(by simpa [Q] using hq_neg.le), hQR.le⟩
  have hmu_pos : 0 < mu := lt_of_le_of_ne hmu_mem.1 fun h0 ↦ by
    rw [← h0] at hmu_eq; exact absurd hmu_eq (by simpa [Q] using hq_neg.ne)
  let w₁ : ℝ := beta * K + delta + mu; let w₂ : ℝ := beta * K
  have hw₁_pos : 0 < w₁ := by positivity
  have hbg_eq : w₂ * (b * gamma) - w₁ * gamma = mu * w₁ := by
    have hR : basicReprNumber K beta b delta * (beta * K + delta) = b * (beta * K) := by
      rw [basicReprNumber_def]; field_simp [hden_pos.ne']
    have hq_eq : q = gamma * (beta * K + delta) - b * gamma * (beta * K) := by
      dsimp only [q]; linear_combination -gamma * hR
    have hmu' : mu ^ 2 + (gamma + beta * K + delta) * mu + q = 0 := hmu_eq
    rw [hq_eq] at hmu'; dsimp only [w₁, w₂]; linear_combination -hmu'
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    w₁ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1 +
      w₂ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2
  let ε : ℝ := min 1 (mu * K / (2 * (delta + mu)))
  have hb_pos : 0 < b := (one_pos.trans (one_lt_bCrit hK hbeta hdelta)).trans
    ((one_lt_basicReprNumber_iff hK hbeta hdelta).mp hR0)
  have hEK : viralEK K ∈ viralDomain3 K gamma b delta := mem_viralDomain3_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> simp [hK.le], by simp, by simp only [viralEK_apply_two]; positivity⟩
  refine isLocalUnstableOn_of_linear_growth_invariant (ε := ε)
    (contDiff_one_viralField3 lam K beta gamma b delta)
    (viralDomain3_local_positivelyInvariant hlam.le hK hbeta.le hgamma.le hb_pos.le hdelta) hEK
    (viralField3_viralEK hK.ne' lam beta gamma b delta) L
    (lt_min one_pos (by positivity)) (half_pos hmu_pos) ?_ ?_
  · intro u hu hnorm; rw [mem_viralDomain3_iff] at hu
    have h0_diff : |u 0 - K| < ε := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs, viralEK_apply_zero] using
        (norm_le_pi_norm (u - viralEK K) 0).trans_lt hnorm
    have hL_f : L (viralField3 lam K beta gamma b delta u) =
        mu * (w₁ * u 1 + w₂ * u 2) + (w₁ - w₂) * beta * (u 0 - K) * u 2 := by
      simp only [L, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        viralField3_apply_one, viralField3_apply_two]
      have hsub : (w₁ - w₂) * beta * K - w₂ * delta = mu * w₂ := by dsimp only [w₁, w₂]; ring
      linear_combination u 1 * hbg_eq + u 2 * hsub
    have hdiff_le : -(mu / 2 * w₂ * u 2) ≤ (w₁ - w₂) * beta * (u 0 - K) * u 2 := by
      have hbd : -(mu * K / (2 * (delta + mu))) ≤ u 0 - K :=
        (neg_le_neg (min_le_right _ _)).trans (neg_le_of_abs_le h0_diff.le)
      have h2 := mul_le_mul_of_nonneg_left hbd (by positivity : 0 ≤ (delta + mu) * beta)
      have h3 : (delta + mu) * beta * (-(mu * K / (2 * (delta + mu)))) = -(beta * K * mu / 2) := by
        field_simp [show delta + mu ≠ 0 by positivity]
      rw [show w₁ - w₂ = delta + mu by dsimp only [w₁, w₂]; ring]
      have h4 := mul_le_mul_of_nonneg_right (h3 ▸ h2) (hu.1 2)
      dsimp only [w₂]; linarith
    rw [hL_f]
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      viralEK_apply_one, viralEK_apply_two, mul_zero, add_zero, sub_zero]
    nlinarith [mul_nonneg hmu_pos.le (mul_nonneg hw₁_pos.le (hu.1 1))]
  · intro d hd; let t : ℝ := min (d / 2) (min (K / 2) (b * gamma * K / delta))
    have ht : 0 < t := lt_min (half_pos hd) (lt_min (half_pos hK) (by positivity))
    have htK : t ≤ K / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have htv : t ≤ b * gamma * K / delta := (min_le_right _ _).trans (min_le_right _ _)
    have ht_lt : t < d := (min_le_left _ _).trans_lt (half_lt_self hd)
    refine ⟨![K - t, t / 2, t / 2],
      mem_viralDomain3_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp <;> linarith,
        by change K - t + t / 2 ≤ K; linarith, by change t / 2 ≤ b * gamma * K / delta; linarith⟩,
      (pi_norm_lt_iff hd).mpr fun i ↦ by
        fin_cases i <;> simp [Real.norm_eq_abs, abs_of_pos ht] <;> linarith, ?_⟩
    have hL0 : L (viralEK K) = 0 := by simp [L]
    have hLs : L ![K - t, t / 2, t / 2] = w₁ * (t / 2) + w₂ * (t / 2) := by simp [L]
    rw [hL0, hLs]; positivity

/-- `E_K` is unstable on `nonnegOrthant3` when `R_0 > 1`. -/
theorem isLocalUnstableOn_viralEK_nonnegOrthant3_of_one_lt_R0 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ODE.IsLocalUnstableOn (viralField3 lam K beta gamma b delta) nonnegOrthant3 (viralEK K) :=
  (isLocalUnstableOn_viralEK_viralDomain3_of_one_lt_R0 hlam hK hbeta hgamma hdelta hR0).mono_domain
    viralDomain3_subset_nonnegOrthant3

/-- `E_K` is not Lyapunov stable on `ℝ^3` when `R_0 > 1`. -/
theorem not_isLyapunovStable_viralEK_of_one_lt_R0 {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    ¬ ODE.IsLyapunovStable (viralField3 lam K beta gamma b delta) (viralEK K) :=
  not_isLyapunovStable_of_unstable
    (isLocalUnstableOn_viralEK_viralDomain3_of_one_lt_R0 hlam hK hbeta hgamma hdelta hR0)

/-! ### 5. Routh–Hurwitz Polynomial `Φ(b)` and Tian11 Lemma 3.10 (`3.tex:43-124`) -/

/-- Monic cubic coefficient `a₁ = -Tr(J_3(E_*))` for `K = γ = 1` (`3.tex:65`). -/
noncomputable def viral3A1 (lam beta b delta : ℝ) : ℝ :=
  (beta * (b + b * delta - 1) + delta * lam) / ((b - 1) * beta)
theorem viral3A1_def (lam beta b delta : ℝ) :
    viral3A1 lam beta b delta =
      (beta * (b + b * delta - 1) + delta * lam) / ((b - 1) * beta) := by rfl

/-- Monic cubic coefficient `a₂ = M_2(J_3(E_*))` for `K = γ = 1` (`3.tex:66`). -/
noncomputable def viral3A2 (lam beta b delta : ℝ) : ℝ :=
  delta * lam * ((b - 1) * beta * (beta - 1 + delta + b * (1 - beta + delta)) +
    ((b - 1) ^ 2 * beta + b * delta ^ 2) * lam) /
    ((b - 1) ^ 2 * beta * ((b - 1) * beta + delta * lam))
theorem viral3A2_def (lam beta b delta : ℝ) :
    viral3A2 lam beta b delta =
      delta * lam * ((b - 1) * beta * (beta - 1 + delta + b * (1 - beta + delta)) +
        ((b - 1) ^ 2 * beta + b * delta ^ 2) * lam) /
        ((b - 1) ^ 2 * beta * ((b - 1) * beta + delta * lam)) := by rfl

/-- Monic cubic coefficient `a₃ = -Det(J_3(E_*))` for `K = γ = 1` (`3.tex:67`). -/
noncomputable def viral3A3 (lam beta b delta : ℝ) : ℝ :=
  delta * lam * (1 + delta / (beta * (1 - b)))
theorem viral3A3_def (lam beta b delta : ℝ) :
    viral3A3 lam beta b delta = delta * lam * (1 + delta / (beta * (1 - b))) := by rfl

/-- Routh–Hurwitz determinant `H(b) = -a₃ + a₁ a₂` (`\eqref{H}`, `3.tex:61`). -/
noncomputable def viral3HurwitzH (lam beta b delta : ℝ) : ℝ :=
  viral3A1 lam beta b delta * viral3A2 lam beta b delta - viral3A3 lam beta b delta
theorem viral3HurwitzH_def (lam beta b delta : ℝ) :
    viral3HurwitzH lam beta b delta =
      viral3A1 lam beta b delta * viral3A2 lam beta b delta - viral3A3 lam beta b delta := by rfl

/-- Coefficient `B_4` of `Φ(b)` (`3.tex:88`). -/
def viral3PhiB4 (beta : ℝ) : ℝ := -beta ^ 3
theorem viral3PhiB4_def (beta : ℝ) : viral3PhiB4 beta = -beta ^ 3 := by rfl

/-- Coefficient `B_3` of `Φ(b)` (`3.tex:89`). -/
def viral3PhiB3 (lam beta delta : ℝ) : ℝ :=
  beta ^ 2 * (-beta * (delta - 3) + delta * (delta + 3) + lam + 1)
theorem viral3PhiB3_def (lam beta delta : ℝ) :
    viral3PhiB3 lam beta delta =
      beta ^ 2 * (-beta * (delta - 3) + delta * (delta + 3) + lam + 1) := by rfl

/-- Coefficient `B_2` of `Φ(b)` (`3.tex:90`). -/
def viral3PhiB2 (lam beta delta : ℝ) : ℝ :=
  beta * (beta ^ 2 * (2 * delta - 3) - 3 * beta * (2 * delta + lam + 1) +
    delta * lam * (delta * (delta + 3) + lam + 1))
theorem viral3PhiB2_def (lam beta delta : ℝ) :
    viral3PhiB2 lam beta delta =
      beta * (beta ^ 2 * (2 * delta - 3) - 3 * beta * (2 * delta + lam + 1) +
        delta * lam * (delta * (delta + 3) + lam + 1)) := by rfl

/-- Coefficient `B_1` of `Φ(b)` (`3.tex:91`). -/
def viral3PhiB1 (lam beta delta : ℝ) : ℝ :=
  -beta ^ 3 * (delta - 1) + beta ^ 2 * (-delta ^ 2 + 3 * delta + 3 * lam + 3) -
    beta * delta * lam * (3 * delta + 2 * lam + 2) + delta ^ 3 * lam ^ 2
theorem viral3PhiB1_def (lam beta delta : ℝ) :
    viral3PhiB1 lam beta delta =
      -beta ^ 3 * (delta - 1) + beta ^ 2 * (-delta ^ 2 + 3 * delta + 3 * lam + 3) -
        beta * delta * lam * (3 * delta + 2 * lam + 2) + delta ^ 3 * lam ^ 2 := by rfl

/-- Coefficient `B_0` of `Φ(b)` (`3.tex:92`). -/
def viral3PhiB0 (lam beta delta : ℝ) : ℝ := beta * (lam + 1) * (delta * lam - beta)
theorem viral3PhiB0_def (lam beta delta : ℝ) :
    viral3PhiB0 lam beta delta = beta * (lam + 1) * (delta * lam - beta) := by rfl

/-- Quartic Routh–Hurwitz polynomial `Φ(b) = B_4 b^4 + B_3 b^3 + B_2 b^2 + B_1 b + B_0`
(`\eqref{Phi}`, `3.tex:82`). -/
def viral3Phi (lam beta delta b : ℝ) : ℝ :=
  viral3PhiB4 beta * b ^ 4 + viral3PhiB3 lam beta delta * b ^ 3 +
    viral3PhiB2 lam beta delta * b ^ 2 + viral3PhiB1 lam beta delta * b +
    viral3PhiB0 lam beta delta
theorem viral3Phi_def (lam beta delta b : ℝ) :
    viral3Phi lam beta delta b =
      viral3PhiB4 beta * b ^ 4 + viral3PhiB3 lam beta delta * b ^ 3 +
        viral3PhiB2 lam beta delta * b ^ 2 + viral3PhiB1 lam beta delta * b +
        viral3PhiB0 lam beta delta := by rfl

/-- Shifted coefficient `B̃_4` of `Φ(b_0 + x)` (`3.tex:136`). -/
def viral3PhiShiftB4 (beta : ℝ) : ℝ := -beta ^ 3
theorem viral3PhiShiftB4_def (beta : ℝ) : viral3PhiShiftB4 beta = -beta ^ 3 := by rfl

/-- Shifted coefficient `B̃_3` of `Φ(b_0 + x)` (`3.tex:135`). -/
def viral3PhiShiftB3 (lam beta delta : ℝ) : ℝ :=
  beta ^ 2 * (-beta * (delta + 1) + (delta - 1) * delta + lam + 1)
theorem viral3PhiShiftB3_def (lam beta delta : ℝ) :
    viral3PhiShiftB3 lam beta delta =
      beta ^ 2 * (-beta * (delta + 1) + (delta - 1) * delta + lam + 1) := by rfl

/-- Shifted coefficient `B̃_2` of `Φ(b_0 + x)` (`3.tex:134`). -/
def viral3PhiShiftB2 (lam beta delta : ℝ) : ℝ :=
  beta * delta * (-beta ^ 2 + delta * (delta + 3) * lam + 3 * delta * (delta + 1) +
    lam ^ 2 + 4 * lam + 3)
theorem viral3PhiShiftB2_def (lam beta delta : ℝ) :
    viral3PhiShiftB2 lam beta delta =
      beta * delta * (-beta ^ 2 + delta * (delta + 3) * lam + 3 * delta * (delta + 1) +
        lam ^ 2 + 4 * lam + 3) := by rfl

/-- Shifted coefficient `B̃_1` of `Φ(b_0 + x)` (`3.tex:133`). -/
def viral3PhiShiftB1 (lam beta delta : ℝ) : ℝ :=
  delta ^ 2 * (beta * (2 * delta * lam + 3 * delta + 3 * lam + 3) + (delta + 2) * lam ^ 2 +
    2 * delta * (delta + 3) * lam + delta * (3 * delta + 5) + 5 * lam + 3)
theorem viral3PhiShiftB1_def (lam beta delta : ℝ) :
    viral3PhiShiftB1 lam beta delta =
      delta ^ 2 * (beta * (2 * delta * lam + 3 * delta + 3 * lam + 3) + (delta + 2) * lam ^ 2 +
        2 * delta * (delta + 3) * lam + delta * (3 * delta + 5) + 5 * lam + 3) := by rfl

/-- Shifted coefficient `B̃_0` of `Φ(b_0 + x)` (`3.tex:132`). -/
noncomputable def viral3PhiShiftB0 (lam beta delta : ℝ) : ℝ :=
  delta ^ 3 * (lam + 1) * (beta + delta + 1) * (beta + delta + lam + 1) / beta
theorem viral3PhiShiftB0_def (lam beta delta : ℝ) :
    viral3PhiShiftB0 lam beta delta =
      delta ^ 3 * (lam + 1) * (beta + delta + 1) * (beta + delta + lam + 1) / beta := by rfl

/-- Trace of `J_3(E_*)` for `K = γ = 1` (`3.tex:60, 65`). -/
theorem viralJacobian3_viralEStar_trace_eq {lam beta b delta : ℝ}
    (hbeta : beta ≠ 0) (hb : b - 1 ≠ 0) (hden : (b - 1) * beta + delta * lam ≠ 0) :
    (viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)).trace =
      -1 + delta * (b * beta + lam) / (beta * (1 - b)) ∧
      (viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)).trace =
        -viral3A1 lam beta b delta := by
  have h1b : 1 - b ≠ 0 := fun h ↦ hb (by linarith)
  set D := (b - 1) * beta + delta * lam; have hD : D ≠ 0 := hden
  have hD' : 1 * beta * 1 * (b - 1) + lam * delta = D := by dsimp only [D]; ring
  rw [Matrix.trace_fin_three]
  simp only [viralJacobian3_0_0, viralJacobian3_1_1, viralJacobian3_2_2, viralEStar_apply_zero,
    viralEStar_apply_one, viralEStar_apply_two, viral3A1_def, hD']
  constructor <;> · field_simp [hbeta, hb, h1b, hD]; dsimp only [D]; ring

private lemma viralJacobian3_viralEStar_det_neg_A3 {lam beta b delta : ℝ}
    (hbeta : beta ≠ 0) (hb : b - 1 ≠ 0) (hden : (b - 1) * beta + delta * lam ≠ 0) :
    (viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)).det =
      -viral3A3 lam beta b delta := by
  have h1b : 1 - b ≠ 0 := fun h ↦ hb (by linarith)
  set D := (b - 1) * beta + delta * lam; have hD : D ≠ 0 := hden
  have hD' : 1 * beta * 1 * (b - 1) + lam * delta = D := by dsimp only [D]; ring
  rw [Matrix.det_fin_three]
  simp only [viralJacobian3_0_0, viralJacobian3_0_1, viralJacobian3_0_2, viralJacobian3_1_0,
    viralJacobian3_1_1, viralJacobian3_1_2, viralJacobian3_2_0, viralJacobian3_2_1,
    viralJacobian3_2_2, viralEStar_apply_zero, viralEStar_apply_one, viralEStar_apply_two,
    viral3A3_def, hD']
  field_simp [hbeta, hb, h1b, hD]; dsimp only [D]; ring

/-- Determinant of `J_3(E_*)` for `K = γ = 1` (`3.tex:60, 67`). -/
theorem viralJacobian3_viralEStar_det_eq {lam beta b delta : ℝ}
    (hbeta : beta ≠ 0) (hb : b - 1 ≠ 0) (hden : (b - 1) * beta + delta * lam ≠ 0)
    (hbd : beta + delta ≠ 0) :
    (viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)).det =
      (1 - basicReprNumber 1 beta b delta) *
        (delta * lam * (beta + delta) / (beta * (b - 1))) ∧
      (viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)).det =
        -viral3A3 lam beta b delta := by
  refine ⟨?_, viralJacobian3_viralEStar_det_neg_A3 hbeta hb hden⟩
  set D := (b - 1) * beta + delta * lam; have hD : D ≠ 0 := hden
  have hD' : 1 * beta * 1 * (b - 1) + lam * delta = D := by dsimp only [D]; ring
  rw [Matrix.det_fin_three]
  simp only [viralJacobian3_0_0, viralJacobian3_0_1, viralJacobian3_0_2, viralJacobian3_1_0,
    viralJacobian3_1_1, viralJacobian3_1_2, viralJacobian3_2_0, viralJacobian3_2_1,
    viralJacobian3_2_2, viralEStar_apply_zero, viralEStar_apply_one, viralEStar_apply_two,
    basicReprNumber_def, hD']
  field_simp [hbeta, hb, hbd, hD]; dsimp only [D]; ring

/-- Characteristic polynomial of `viralJacobian3` at `E_*` for `K = γ = 1` (`3.tex:65-67`). -/
theorem viralJacobian3_viralEStar_charpoly {lam beta b delta : ℝ}
    (hbeta : beta ≠ 0) (hb : b - 1 ≠ 0) (hden : (b - 1) * beta + delta * lam ≠ 0) :
    (viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)).charpoly =
      X ^ 3 + C (viral3A1 lam beta b delta) * X ^ 2 + C (viral3A2 lam beta b delta) * X +
        C (viral3A3 lam beta b delta) := by
  let M := viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)
  set D := (b - 1) * beta + delta * lam; have hD : D ≠ 0 := hden
  have hD' : 1 * beta * 1 * (b - 1) + lam * delta = D := by dsimp only [D]; ring
  have hm2 : (M 0 0 * M 1 1 - M 0 1 * M 1 0) + (M 0 0 * M 2 2 - M 0 2 * M 2 0) +
      (M 1 1 * M 2 2 - M 1 2 * M 2 1) = viral3A2 lam beta b delta := by
    simp only [M, viralJacobian3_0_0, viralJacobian3_0_1, viralJacobian3_0_2, viralJacobian3_1_0,
      viralJacobian3_1_1, viralJacobian3_1_2, viralJacobian3_2_0, viralJacobian3_2_1,
      viralJacobian3_2_2, viralEStar_apply_zero, viralEStar_apply_one, viralEStar_apply_two,
      viral3A2_def, hD']
    change _ = delta * lam * ((b - 1) * beta * (beta - 1 + delta + b * (1 - beta + delta)) +
      ((b - 1) ^ 2 * beta + b * delta ^ 2) * lam) / ((b - 1) ^ 2 * beta * D)
    field_simp [hbeta, hb, hD]; dsimp only [D]; ring
  rw [Matrix.charpoly_fin_three_eq]; change X ^ 3 - C M.trace * X ^ 2 + C _ * X - C M.det = _
  rw [(viralJacobian3_viralEStar_trace_eq hbeta hb hden).2, hm2,
    viralJacobian3_viralEStar_det_neg_A3 hbeta hb hden]
  simp only [map_neg]; ring

/-- Positivity of `a₁` and `a₃` (`Tr < 0` and `Det < 0`) for `b > b_0` (`3.tex:58-60`). -/
theorem viral3A1_pos_and_viral3A3_pos {lam beta b delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) (hb : bCrit 1 beta delta < b) :
    0 < viral3A1 lam beta b delta ∧ 0 < viral3A3 lam beta b delta := by
  have hb1 : 0 < b - 1 := by have := one_lt_bCrit one_pos hbeta hdelta; linarith
  have hb_pos : 0 < b := by linarith
  have hbm1_lt : delta < beta * (b - 1) := by
    rw [bCrit_def, mul_one] at hb
    exact ((div_lt_iff₀ hbeta).mp (by linarith : delta / beta < b - 1)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · rw [viral3A1_def]; have : 0 < b + b * delta - 1 := by linarith [mul_pos hb_pos hdelta]
    exact div_pos (by positivity) (mul_pos hb1 hbeta)
  · rw [viral3A3_def, show 1 + delta / (beta * (1 - b)) =
      (beta * (b - 1) - delta) / (beta * (b - 1)) by
      field_simp [hbeta.ne', hb1.ne', show 1 - b ≠ 0 by linarith]; ring]
    exact mul_pos (mul_pos hdelta hlam) (div_pos (sub_pos.mpr hbm1_lt) (mul_pos hbeta hb1))

/-- Explicit value of `H(b_0)` (`3.tex:73`). -/
theorem viral3HurwitzH_at_bCrit {lam beta delta : ℝ}
    (hbeta : beta ≠ 0) (hdelta : delta ≠ 0) (hlam1 : 1 + lam ≠ 0) :
    viral3HurwitzH lam beta (bCrit 1 beta delta) delta =
      lam * (1 + delta + beta) * (1 + delta + lam + beta) := by
  simp only [viral3HurwitzH_def, viral3A1_def, viral3A2_def, viral3A3_def, bCrit_def, mul_one]
  rw [show 1 + delta / beta - 1 = delta / beta by ring,
    show 1 - (1 + delta / beta) = -delta / beta by ring,
    show delta / beta * beta + delta * lam = delta * (1 + lam) by field_simp [hbeta]]
  have hden2 : delta * (1 + lam) ≠ 0 := mul_ne_zero hdelta hlam1
  have hden3 : beta * (-delta / beta) ≠ 0 := by
    rw [show beta * (-delta / beta) = -delta by field_simp [hbeta]]; exact neg_ne_zero.mpr hdelta
  field_simp [hbeta, hdelta, hden2, hden3]; ring

theorem viral3HurwitzH_at_bCrit_pos {lam beta delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) :
    0 < viral3HurwitzH lam beta (bCrit 1 beta delta) delta := by
  rw [viral3HurwitzH_at_bCrit hbeta.ne' hdelta.ne' (by linarith)]; positivity

/-- Positivity of `(b - 1)^3 * β^2 * ((b - 1)*β + δ*λ)` for `b > b_0` (`3.tex:79`). -/
theorem viral3_denom_pos {lam beta b delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) (hb : bCrit 1 beta delta < b) :
    0 < (b - 1) ^ 3 * beta ^ 2 * ((b - 1) * beta + delta * lam) := by
  have hb1 : 0 < b - 1 := by have := one_lt_bCrit one_pos hbeta hdelta; linarith
  positivity

/-- Exact identity `H(b) = (δ * λ) * Φ(b) / ((b - 1)^3 * β^2 * ((b - 1)*β + δ*λ))`. -/
theorem viral3HurwitzH_eq_div {lam beta b delta : ℝ}
    (hbeta : beta ≠ 0) (hb : b - 1 ≠ 0) (hden : (b - 1) * beta + delta * lam ≠ 0) :
    viral3HurwitzH lam beta b delta =
      (delta * lam) * viral3Phi lam beta delta b /
        ((b - 1) ^ 3 * beta ^ 2 * ((b - 1) * beta + delta * lam)) := by
  have h1b : 1 - b ≠ 0 := fun h ↦ hb (by linarith)
  set D := (b - 1) * beta + delta * lam; have hD : D ≠ 0 := hden
  have hdenom : (b - 1) ^ 3 * beta ^ 2 * D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hb) (pow_ne_zero 2 hbeta)) hD
  change _ = _ / ((b - 1) ^ 3 * beta ^ 2 * D); rw [eq_div_iff hdenom]
  simp only [viral3HurwitzH_def, viral3A1_def, viral3A2_def, viral3A3_def, viral3Phi_def,
    viral3PhiB4_def, viral3PhiB3_def, viral3PhiB2_def, viral3PhiB1_def, viral3PhiB0_def]
  change ((beta * (b + b * delta - 1) + delta * lam) / ((b - 1) * beta) *
    (delta * lam * ((b - 1) * beta * (beta - 1 + delta + b * (1 - beta + delta)) +
      ((b - 1) ^ 2 * beta + b * delta ^ 2) * lam) / ((b - 1) ^ 2 * beta * D)) -
    delta * lam * (1 + delta / (beta * (1 - b)))) * ((b - 1) ^ 3 * beta ^ 2 * D) = _
  field_simp [hbeta, hb, h1b, hD]; dsimp only [D]; ring

theorem viral3HurwitzH_pos_iff_viral3Phi_pos {lam beta b delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) (hb : bCrit 1 beta delta < b) :
    0 < viral3HurwitzH lam beta b delta ↔ 0 < viral3Phi lam beta delta b := by
  have hb1 : 0 < b - 1 := by have := one_lt_bCrit one_pos hbeta hdelta; linarith
  have hden : 0 < (b - 1) * beta + delta * lam := by positivity
  rw [viral3HurwitzH_eq_div hbeta.ne' hb1.ne' hden.ne',
    div_pos_iff_of_pos_right (viral3_denom_pos hlam hbeta hdelta hb),
    mul_pos_iff_of_pos_left (mul_pos hdelta hlam)]

theorem viral3HurwitzH_neg_iff_viral3Phi_neg {lam beta b delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) (hb : bCrit 1 beta delta < b) :
    viral3HurwitzH lam beta b delta < 0 ↔ viral3Phi lam beta delta b < 0 := by
  have hb1 : 0 < b - 1 := by have := one_lt_bCrit one_pos hbeta hdelta; linarith
  have hden : 0 < (b - 1) * beta + delta * lam := by positivity
  rw [viral3HurwitzH_eq_div hbeta.ne' hb1.ne' hden.ne',
    div_lt_iff₀ (viral3_denom_pos hlam hbeta hdelta hb), zero_mul]
  exact ⟨fun h ↦ neg_of_mul_neg_right h (mul_pos hdelta hlam).le,
    fun h ↦ mul_neg_of_pos_of_neg (mul_pos hdelta hlam) h⟩

/-- **Discrepancy lemma for `3.tex:78-82`**: `3.tex` drops the positive prefactor `δ * λ`
when passing from `H(b)` to `Φ(b)`, so `H(b) ≠ Φ(b) / denom` whenever `δ * λ ≠ 1`. -/
theorem viral3HurwitzH_sub_viral3Phi_div {lam beta b delta : ℝ}
    (hbeta : beta ≠ 0) (hb : b - 1 ≠ 0) (hden : (b - 1) * beta + delta * lam ≠ 0) :
    viral3HurwitzH lam beta b delta -
        viral3Phi lam beta delta b /
          ((b - 1) ^ 3 * beta ^ 2 * ((b - 1) * beta + delta * lam)) =
      (delta * lam - 1) * viral3Phi lam beta delta b /
        ((b - 1) ^ 3 * beta ^ 2 * ((b - 1) * beta + delta * lam)) := by
  rw [viral3HurwitzH_eq_div hbeta hb hden]; ring

/-- Exact formula for `Φ(b_0)` (`3.tex:98`). -/
theorem viral3Phi_at_bCrit {lam beta delta : ℝ} (hbeta : beta ≠ 0) :
    viral3Phi lam beta delta (bCrit 1 beta delta) =
      delta ^ 3 * (1 + lam) * (1 + beta + delta) * (1 + beta + delta + lam) / beta := by
  simp only [viral3Phi_def, viral3PhiB4_def, viral3PhiB3_def, viral3PhiB2_def, viral3PhiB1_def,
    viral3PhiB0_def, bCrit_def, mul_one]; field_simp [hbeta]; ring

/-- Shifted polynomial expansion `Φ(b_0 + x) = ∑ B̃_j x^j` (`3.tex:130-137`). -/
theorem viral3Phi_shift_eq {lam beta delta : ℝ} (hbeta : beta ≠ 0) (x : ℝ) :
    viral3Phi lam beta delta (bCrit 1 beta delta + x) =
      viral3PhiShiftB4 beta * x ^ 4 + viral3PhiShiftB3 lam beta delta * x ^ 3 +
        viral3PhiShiftB2 lam beta delta * x ^ 2 + viral3PhiShiftB1 lam beta delta * x +
        viral3PhiShiftB0 lam beta delta := by
  simp only [viral3Phi_def, viral3PhiB4_def, viral3PhiB3_def, viral3PhiB2_def, viral3PhiB1_def,
    viral3PhiB0_def, viral3PhiShiftB4_def, viral3PhiShiftB3_def, viral3PhiShiftB2_def,
    viral3PhiShiftB1_def, viral3PhiShiftB0_def, bCrit_def, mul_one]; field_simp [hbeta]; ring

/-- **Tian11 Lemma 3.10 (`3.tex:102-107`)**: a monic real cubic has a purely imaginary root
`z = i ω` (`ω ≠ 0`) if and only if `0 < a₂` and `a₃ = a₁ * a₂`. -/
theorem cubic_has_pure_imag_roots_iff (a1 a2 a3 : ℝ) :
    (∃ z : ℂ, z.re = 0 ∧ z.im ≠ 0 ∧
        z ^ 3 + (a1 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a3 : ℂ) = 0) ↔
      0 < a2 ∧ a3 = a1 * a2 := by
  constructor
  · rintro ⟨z, hzre, hzim, hz⟩
    have hz2 : z ^ 2 = ((-(z.im ^ 2) : ℝ) : ℂ) := by apply Complex.ext <;> simp [sq, hzre]
    rw [pow_succ, hz2] at hz
    have hre : -a1 * z.im ^ 2 + a3 = 0 := by
      have := congrArg Complex.re hz
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re, hzre, zero_mul, mul_zero, sub_zero, add_zero] at this; linarith
    have him : z.im * (a2 - z.im ^ 2) = 0 := by
      have := congrArg Complex.im hz
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im, hzre, zero_mul, mul_zero, add_zero] at this; linarith
    have ha2 : a2 = z.im ^ 2 := by linarith [(mul_eq_zero.mp him).resolve_left hzim]
    exact ⟨ha2 ▸ sq_pos_iff.mpr hzim, by rw [ha2]; linarith⟩
  · rintro ⟨ha2, ha3⟩
    refine ⟨⟨0, Real.sqrt a2⟩, rfl, (Real.sqrt_pos.mpr ha2).ne', ?_⟩
    have hz2 : (⟨0, Real.sqrt a2⟩ : ℂ) ^ 2 = -(a2 : ℂ) := by
      apply Complex.ext <;> simp [sq, Real.mul_self_sqrt ha2.le]
    rw [pow_succ, hz2, ha3, Complex.ofReal_mul]; ring

/-- Explicit root factorization when `0 < a₂` and `a₃ = a₁ * a₂` (`3.tex:105-106`). -/
theorem cubic_roots_of_pure_imag {a1 a2 a3 : ℝ} (ha2 : 0 < a2) (ha3 : a3 = a1 * a2) (z : ℂ) :
    z ^ 3 + (a1 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a3 : ℂ) = 0 ↔
      z = -(a1 : ℂ) ∨ z = ⟨0, Real.sqrt a2⟩ ∨ z = ⟨0, -Real.sqrt a2⟩ := by
  have hprod : (⟨0, Real.sqrt a2⟩ : ℂ) * ⟨0, -Real.sqrt a2⟩ = (a2 : ℂ) := by
    apply Complex.ext <;> simp [Real.mul_self_sqrt ha2.le]
  have hsum : (⟨0, Real.sqrt a2⟩ : ℂ) + ⟨0, -Real.sqrt a2⟩ = 0 := by apply Complex.ext <;> simp
  have hfac : z ^ 3 + (a1 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a3 : ℂ) =
      (z + (a1 : ℂ)) * (z - ⟨0, Real.sqrt a2⟩) * (z - ⟨0, -Real.sqrt a2⟩) := by
    rw [ha3, Complex.ofReal_mul]
    calc z ^ 3 + (a1 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a1 : ℂ) * (a2 : ℂ)
        = (z + (a1 : ℂ)) * (z ^ 2 + (a2 : ℂ)) := by ring
      _ = (z + (a1 : ℂ)) * (z ^ 2 - (⟨0, Real.sqrt a2⟩ + ⟨0, -Real.sqrt a2⟩) * z +
            ⟨0, Real.sqrt a2⟩ * ⟨0, -Real.sqrt a2⟩) := by rw [hsum, hprod]; ring
      _ = (z + (a1 : ℂ)) * (z - ⟨0, Real.sqrt a2⟩) * (z - ⟨0, -Real.sqrt a2⟩) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero, sub_eq_zero]; tauto

/-- **Counterexample to `a₁ * a₃ > 0` in Tian11 Lemma 3.10 (`3.tex:102-107`)**:
`λ^3 + λ = 0` (`a₁ = 0, a₂ = 1, a₃ = 0`) has pure imaginary roots `± i`, yet `a₁ * a₃ = 0`. -/
theorem tian11_lem3_10_counterexample :
    let a1 : ℝ := 0; let a2 : ℝ := 1; let a3 : ℝ := 0
    0 < a2 ∧ a3 = a1 * a2 ∧
      (Complex.I ^ 3 + (a1 : ℂ) * Complex.I ^ 2 + (a2 : ℂ) * Complex.I + (a3 : ℂ) = 0) ∧
      ((-Complex.I) ^ 3 + (a1 : ℂ) * (-Complex.I) ^ 2 + (a2 : ℂ) * (-Complex.I) + (a3 : ℂ) = 0) ∧
      ¬ (0 < a1 * a3) := by
  refine ⟨one_pos, by ring, ?_, ?_, by norm_num⟩ <;> simp [pow_succ]

/-- Sharp repair of Tian11 Lemma 3.10 (`3.tex:102-107`): adding `a₁ ≠ 0` yields `0 < a₁ * a₃`. -/
theorem cubic_pure_imag_a1_mul_a3_pos {a1 a2 a3 : ℝ} (ha2 : 0 < a2) (ha3 : a3 = a1 * a2)
    (ha1 : a1 ≠ 0) : 0 < a1 * a3 := by
  rw [ha3, show a1 * (a1 * a2) = a1 ^ 2 * a2 by ring]; exact mul_pos (sq_pos_iff.mpr ha1) ha2

/-! ### 6. Uniqueness of `b_H`, Stability of `E_*`, and Figure `f:bif11T` Witness -/

/-- Algebraic core of Lemma `l:bH`: `0 ≤ B̃_3` forces `0 < B̃_2`. -/
theorem viral3_shift_B2_pos_of_B3_nonneg {lam beta delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hB3 : 0 ≤ viral3PhiShiftB3 lam beta delta) :
    0 < viral3PhiShiftB2 lam beta delta := by
  rw [viral3PhiShiftB3_def] at hB3
  have hfac := nonneg_of_mul_nonneg_right hB3 (sq_pos_of_pos hbeta)
  let U : ℝ := delta * (delta - 1) + lam + 1
  let Q : ℝ := delta * (delta + 3) * lam + 3 * delta * (delta + 1) + lam ^ 2 + 4 * lam + 3
  have hbd_sq : (beta * (delta + 1)) ^ 2 ≤ U ^ 2 := by
    have : beta * (delta + 1) ≤ U := by dsimp only [U]; linarith
    have : 0 < beta * (delta + 1) := by positivity
    nlinarith
  have hgap : (delta + 1) ^ 2 * Q - U ^ 2 =
      2 * delta ^ 4 + 11 * delta ^ 3 + 9 * delta ^ 2 + 11 * delta + 2 +
        lam ^ 2 * (delta ^ 2 + 2 * delta) +
        lam * (delta ^ 4 + 5 * delta ^ 3 + 9 * delta ^ 2 + 13 * delta + 2) := by
    dsimp only [U, Q]; ring
  have hgap_pos : 0 < (delta + 1) ^ 2 * Q - U ^ 2 := by rw [hgap]; positivity
  have hmul_pos : 0 < (delta + 1) ^ 2 * (-beta ^ 2 + Q) := by
    have : (delta + 1) ^ 2 * (-beta ^ 2 + Q) =
        ((delta + 1) ^ 2 * Q - U ^ 2) + (U ^ 2 - (beta * (delta + 1)) ^ 2) := by ring
    linarith
  have hQ_pos : 0 < -beta ^ 2 + Q := pos_of_mul_pos_right hmul_pos (by positivity)
  rw [viral3PhiShiftB2_def]
  exact mul_pos (mul_pos hbeta hdelta) (by dsimp only [Q] at hQ_pos; linarith)

/-- Impossibility of `B̃_2 < 0 ∧ 0 < B̃_3` (`3.tex:138-145`). -/
theorem viral3_shift_B2_neg_B3_pos_impossible {lam beta delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) :
    ¬ (viral3PhiShiftB2 lam beta delta < 0 ∧ 0 < viral3PhiShiftB3 lam beta delta) := fun ⟨h2, h3⟩ ↦
  absurd (viral3_shift_B2_pos_of_B3_nonneg hlam hbeta hdelta h3.le) (not_lt.mpr h2.le)

private noncomputable def viral3PhiShiftNegPoly (lam beta delta : ℝ) : ℝ[X] :=
  C (-viral3PhiShiftB4 beta) * X ^ 4 + C (-viral3PhiShiftB3 lam beta delta) * X ^ 3 +
    C (-viral3PhiShiftB2 lam beta delta) * X ^ 2 + C (-viral3PhiShiftB1 lam beta delta) * X +
    C (-viral3PhiShiftB0 lam beta delta)

private lemma viral3PhiShiftNegPoly_eval {lam beta delta : ℝ} (hbeta : beta ≠ 0) (x : ℝ) :
    (viral3PhiShiftNegPoly lam beta delta).eval x =
      -viral3Phi lam beta delta (bCrit 1 beta delta + x) := by
  rw [viral3Phi_shift_eq hbeta]
  simp only [viral3PhiShiftNegPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]; ring

private lemma quartic_hasSingleSignChange (c0 c1 c2 c3 c4 : ℝ) (hc0 : c0 < 0) (hc4 : 0 < c4)
    {k : ℕ} (hk0 : 0 < k) (hk4 : k ≤ 4)
    (hlo : (1 < k → c1 ≤ 0) ∧ (2 < k → c2 ≤ 0) ∧ (3 < k → c3 ≤ 0))
    (hhi : (k ≤ 1 → 0 ≤ c1) ∧ (k ≤ 2 → 0 ≤ c2) ∧ (k ≤ 3 → 0 ≤ c3)) :
    (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).HasSingleSignChange k := by
  have hcf (j : ℕ) : (C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0).coeff j =
      match j with | 0 => c0 | 1 => c1 | 2 => c2 | 3 => c3 | 4 => c4 | _ + 5 => 0 := by
    rcases j with _ | _ | _ | _ | _ | j <;> simp [coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  refine (Polynomial.hasSingleSignChange_iff _ k).mpr ⟨?_, ⟨0, hk0, by rw [hcf]; exact hc0⟩,
    ?_, ⟨4, hk4, by rw [hcf]; exact hc4⟩⟩
  · intro j hj; rw [hcf]; rcases j with _ | _ | _ | _ | _ | j <;>
      [exact hc0.le; exact hlo.1 (by omega); exact hlo.2.1 (by omega);
        exact hlo.2.2 (by omega); omega; omega]
  · intro j hj; rw [hcf]; rcases j with _ | _ | _ | _ | _ | j <;>
      [omega; exact hhi.1 (by omega); exact hhi.2.1 (by omega); exact hhi.2.2 (by omega);
        exact hc4.le; exact le_rfl]

private lemma viral3PhiShiftNegPoly_hasSingleSignChange {lam beta delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) :
    ∃ k : ℕ, (viral3PhiShiftNegPoly lam beta delta).HasSingleSignChange k := by
  have hB0 : 0 < viral3PhiShiftB0 lam beta delta := by rw [viral3PhiShiftB0_def]; positivity
  have hB1 : 0 < viral3PhiShiftB1 lam beta delta := by rw [viral3PhiShiftB1_def]; positivity
  have hB4 : viral3PhiShiftB4 beta < 0 := by rw [viral3PhiShiftB4_def, neg_lt_zero]; positivity
  by_cases hB3 : 0 ≤ viral3PhiShiftB3 lam beta delta
  · have hB2 := viral3_shift_B2_pos_of_B3_nonneg hlam hbeta hdelta hB3
    exact ⟨4, quartic_hasSingleSignChange _ _ _ _ _ (by linarith) (by linarith) (by omega)
      (by omega) ⟨fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩⟩
  · push Not at hB3; by_cases hB2 : 0 ≤ viral3PhiShiftB2 lam beta delta
    · exact ⟨3, quartic_hasSingleSignChange _ _ _ _ _ (by linarith) (by linarith) (by omega)
        (by omega) ⟨fun _ ↦ by linarith, fun _ ↦ by linarith, fun _ ↦ by omega⟩
        ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by linarith⟩⟩
    · push Not at hB2
      exact ⟨2, quartic_hasSingleSignChange _ _ _ _ _ (by linarith) (by linarith) (by omega)
        (by omega) ⟨fun _ ↦ by linarith, fun _ ↦ by omega, fun _ ↦ by omega⟩
        ⟨fun _ ↦ by omega, fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩

/-- **Lemma `l:bH` (`3.tex:125-127`)**: `Φ(b)` has a unique real root `b_H > b_0`. -/
theorem viral3Phi_existsUnique_root_gt_bCrit {lam beta delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) :
    ∃! b_H : ℝ, bCrit 1 beta delta < b_H ∧ viral3Phi lam beta delta b_H = 0 := by
  obtain ⟨k, hp⟩ := viral3PhiShiftNegPoly_hasSingleSignChange hlam hbeta hdelta
  obtain ⟨x_H, ⟨hx0, hx_root⟩, hx_uniq⟩ := hp.existsUnique_pos_root
  refine ⟨bCrit 1 beta delta + x_H, ⟨by linarith, ?_⟩, ?_⟩
  · have := viral3PhiShiftNegPoly_eval (lam := lam) (delta := delta) hbeta.ne' x_H; linarith
  · rintro b_H ⟨hb_gt, hb_root⟩
    have hx_sub := hx_uniq (b_H - bCrit 1 beta delta) ⟨by linarith, by
      have := viral3PhiShiftNegPoly_eval (lam := lam) (delta := delta) hbeta.ne'
        (b_H - bCrit 1 beta delta)
      rw [add_sub_cancel] at this; linarith⟩
    linarith

/-- Existence of a real root of `Φ(b)` strictly below `b_0` (`3.tex:98-99`, Tian11 Lem. 3.8). -/
theorem viral3Phi_exists_root_lt_bCrit {lam beta delta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta) :
    ∃ b < bCrit 1 beta delta, viral3Phi lam beta delta b = 0 := by
  set b3 := viral3PhiShiftB3 lam beta delta; set b2 := viral3PhiShiftB2 lam beta delta
  set b1 := viral3PhiShiftB1 lam beta delta; set b0 := viral3PhiShiftB0 lam beta delta
  let R : ℝ := 1 + (|b3| + |b2| + |b1| + |b0|) / beta ^ 3
  have ha : 0 < beta ^ 3 := pow_pos hbeta 3
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [div_nonneg (by positivity :
    0 ≤ |b3| + |b2| + |b1| + |b0|) ha.le]
  have hphi0 : 0 < viral3Phi lam beta delta (bCrit 1 beta delta) := by
    rw [viral3Phi_at_bCrit hbeta.ne']; positivity
  have hphiR : viral3Phi lam beta delta (bCrit 1 beta delta - R) < 0 := by
    rw [sub_eq_add_neg, viral3Phi_shift_eq hbeta.ne', viral3PhiShiftB4_def]
    have hlt : (|b3| + |b2| + |b1| + |b0|) * R ^ 3 < beta ^ 3 * R ^ 4 := by
      have : |b3| + |b2| + |b1| + |b0| < beta ^ 3 * R := by dsimp [R]; field_simp [ha.ne']; linarith
      nlinarith [pow_pos (zero_lt_one.trans_le hR1) 3]
    have hR3 : 0 ≤ R ^ 3 := by positivity
    have h3 : -b3 * R ^ 3 ≤ |b3| * R ^ 3 := mul_le_mul_of_nonneg_right (neg_le_abs b3) hR3
    have h2 : b2 * R ^ 2 ≤ |b2| * R ^ 3 := (mul_le_mul_of_nonneg_right (le_abs_self b2)
      (sq_nonneg R)).trans (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg b2))
    have h1 : -b1 * R ≤ |b1| * R ^ 3 := (mul_le_mul_of_nonneg_right (neg_le_abs b1)
      (by linarith)).trans (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg b1))
    have h0 : b0 ≤ |b0| * R ^ 3 :=
      (le_abs_self b0).trans (le_mul_of_one_le_right (abs_nonneg b0) (by nlinarith))
    nlinarith
  have hcont : Continuous (fun b ↦ viral3Phi lam beta delta b) := by
    simp only [viral3Phi_def]; fun_prop
  obtain ⟨b, hb, hr⟩ := intermediate_value_Icc (by linarith : bCrit 1 beta delta - R ≤
    bCrit 1 beta delta) hcont.continuousOn ⟨hphiR.le, hphi0.le⟩
  exact ⟨b, lt_of_le_of_ne hb.2 fun h ↦ by rw [h] at hr; linarith, hr⟩

/-- Sign characterization of `Φ(b)` on `[b_0, ∞)` (`3.tex:125-147`): `0 < Φ(b) ↔ b < b_H`. -/
theorem viral3Phi_pos_iff_lt_root {lam beta delta b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0)
    (hb : bCrit 1 beta delta ≤ b) :
    0 < viral3Phi lam beta delta b ↔ b < b_H := by
  rcases hb.eq_or_lt with rfl | hlt
  · have hpos : 0 < viral3Phi lam beta delta (bCrit 1 beta delta) := by
      rw [viral3Phi_at_bCrit hbeta.ne']; positivity
    exact ⟨fun _ ↦ hbH0, fun _ ↦ hpos⟩
  · obtain ⟨k, hp⟩ := viral3PhiShiftNegPoly_hasSingleSignChange hlam hbeta hdelta
    have hr : (viral3PhiShiftNegPoly lam beta delta).eval (b_H - bCrit 1 beta delta) = 0 := by
      rw [viral3PhiShiftNegPoly_eval hbeta.ne', add_sub_cancel, hbH, neg_zero]
    have hiff := hp.eval_neg_iff_lt_root (sub_pos.mpr hbH0) hr (sub_pos.mpr hlt)
    rw [viral3PhiShiftNegPoly_eval hbeta.ne', add_sub_cancel, neg_lt_zero] at hiff
    rw [hiff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Sign characterization of `Φ(b)` on `[b_0, ∞)` (`3.tex:125-147`): `Φ(b) < 0 ↔ b_H < b`. -/
theorem viral3Phi_neg_iff_root_lt {lam beta delta b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0)
    (hb : bCrit 1 beta delta ≤ b) :
    viral3Phi lam beta delta b < 0 ↔ b_H < b := by
  rcases hb.eq_or_lt with rfl | hlt
  · have hpos : 0 < viral3Phi lam beta delta (bCrit 1 beta delta) := by
      rw [viral3Phi_at_bCrit hbeta.ne']; positivity
    exact ⟨fun h ↦ absurd h (not_lt.mpr hpos.le), fun h ↦ absurd (hbH0.trans h) (lt_irrefl _)⟩
  · obtain ⟨k, hp⟩ := viral3PhiShiftNegPoly_hasSingleSignChange hlam hbeta hdelta
    have hr : (viral3PhiShiftNegPoly lam beta delta).eval (b_H - bCrit 1 beta delta) = 0 := by
      rw [viral3PhiShiftNegPoly_eval hbeta.ne', add_sub_cancel, hbH, neg_zero]
    have hiff := hp.eval_pos_iff_root_lt (sub_pos.mpr hbH0) hr (sub_pos.mpr hlt)
    rw [viral3PhiShiftNegPoly_eval hbeta.ne', add_sub_cancel, neg_pos] at hiff
    rw [hiff]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact Hurwitz stability interval `(b_0, b_H)` for `viralJacobian3` at `E_*` (`K = γ = 1`). -/
theorem isHurwitzStable_viralJacobian3_viralEStar_iff {lam beta delta b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0)
    (hb1 : 1 < b) :
    (viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)).IsHurwitzStable ↔
      b ∈ Ioo (bCrit 1 beta delta) b_H := by
  have hb_sub : b - 1 ≠ 0 := by linarith
  have hden : (b - 1) * beta + delta * lam ≠ 0 := by positivity
  rw [Matrix.isHurwitzStable_fin_three_iff_of_charpoly
    (viralJacobian3_viralEStar_charpoly hbeta.ne' hb_sub hden)]
  constructor
  · rintro ⟨_, _, ha3, hH⟩
    have hb0_lt : bCrit 1 beta delta < b := by
      rw [viral3A3_def] at ha3
      have hfac := pos_of_mul_pos_right ha3 (by positivity : 0 ≤ delta * lam)
      rw [show 1 + delta / (beta * (1 - b)) = (beta * (b - 1) - delta) / (beta * (b - 1)) by
        field_simp [hbeta.ne', hb_sub, show 1 - b ≠ 0 by linarith]; ring] at hfac
      have hnum := (div_pos_iff_of_pos_right (mul_pos hbeta (by linarith))).mp hfac
      have hdiv : delta / beta < b - 1 := (div_lt_iff₀ hbeta).mpr (by linarith)
      rw [bCrit_def, mul_one]; linarith
    have hH_pos : 0 < viral3HurwitzH lam beta b delta := by rw [viral3HurwitzH_def]; linarith
    exact ⟨hb0_lt, (viral3Phi_pos_iff_lt_root hlam hbeta hdelta hbH0 hbH hb0_lt.le).mp
      ((viral3HurwitzH_pos_iff_viral3Phi_pos hlam hbeta hdelta hb0_lt).mp hH_pos)⟩
  · rintro ⟨hb0_lt, hbH_lt⟩
    obtain ⟨ha1, ha3⟩ := viral3A1_pos_and_viral3A3_pos hlam hbeta hdelta hb0_lt
    have hH := (viral3HurwitzH_pos_iff_viral3Phi_pos hlam hbeta hdelta hb0_lt).mpr
      ((viral3Phi_pos_iff_lt_root hlam hbeta hdelta hbH0 hbH hb0_lt.le).mpr hbH_lt)
    rw [viral3HurwitzH_def] at hH; exact ⟨ha1, by nlinarith, ha3, by linarith⟩

/-- Local asymptotic stability of `E_*` for `b ∈ (b_0, b_H)` with `K = γ = 1` (`3.tex:99`). -/
theorem isLocallyAsymptoticallyStable_viralEStar_of_mem_Ioo {lam beta delta b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0)
    (hb : b ∈ Ioo (bCrit 1 beta delta) b_H) :
    ODE.IsLocallyAsymptoticallyStable (viralField3 lam 1 beta 1 b delta)
      (viralEStar lam 1 beta 1 b delta) := by
  have hb1 : 1 < b := (one_lt_bCrit one_pos hbeta hdelta).trans hb.1
  exact isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    (viralField3_viralEStar one_ne_zero hbeta.ne' (by linarith) (by positivity))
    (hasFDerivAt_viralField3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta))
    ((isHurwitzStable_viralJacobian3_viralEStar_iff hlam hbeta hdelta hbH0 hbH hb1).mpr hb)

/-- Local asymptotic stability of `E_*` for general `K > 0, γ > 0` on `(b_0, b_H)`. -/
theorem isLocallyAsymptoticallyStable_viralEStar_rescaled_of_mem_Ioo
    {lam K beta gamma delta b_H b : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hbH0 : bCrit K beta delta < b_H)
    (hbH : viral3Phi (lam / gamma) (beta * K / gamma) (delta / gamma) b_H = 0)
    (hb : b ∈ Ioo (bCrit K beta delta) b_H) :
    ODE.IsLocallyAsymptoticallyStable (viralField3 lam K beta gamma b delta)
      (viralEStar lam K beta gamma b delta) := by
  set lam' := lam / gamma; set beta' := beta * K / gamma; set delta' := delta / gamma
  have hlam' : 0 < lam' := div_pos hlam hgamma; have hbeta' : 0 < beta' := by positivity
  have hdelta' : 0 < delta' := div_pos hdelta hgamma
  obtain ⟨_, hbCrit_eq, _, _, hE_eq, hJ_eq⟩ :=
    viral3_rescaled_quantities hK hgamma (viralEStar lam' 1 beta' 1 b delta')
  have hb1 : 1 < b := (one_lt_bCrit one_pos hbeta' hdelta').trans (hbCrit_eq ▸ hb).1
  have hJ'_hurw := (isHurwitzStable_viralJacobian3_viralEStar_iff hlam' hbeta' hdelta'
    (hbCrit_eq ▸ hbH0) hbH hb1).mpr (hbCrit_eq ▸ hb)
  have hKE : K • viralEStar lam' 1 beta' 1 b delta' = viralEStar lam K beta gamma b delta := by
    rw [← hE_eq, smul_smul, mul_inv_cancel₀ hK.ne', one_smul]
  have hJ_hurw : (viralJacobian3 lam K beta gamma b delta
      (viralEStar lam K beta gamma b delta)).IsHurwitzStable := by
    rw [← hKE, hJ_eq]; exact (Matrix.isHurwitzStable_smul_iff hgamma _).mpr hJ'_hurw
  exact isLocallyAsymptoticallyStable_of_hasFDerivAt_matrix_isHurwitzStable
    (viralField3_viralEStar hK.ne' hbeta.ne' (by linarith) (by positivity))
    (hasFDerivAt_viralField3 lam K beta gamma b delta (viralEStar lam K beta gamma b delta))
    hJ_hurw

private lemma viralJacobian3_viralEStar_exists_re_pos_of_bH_lt {lam beta delta b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0) (hb : b_H < b) :
    ∃ μ : ℂ, aeval μ
        (viralJacobian3 lam 1 beta 1 b delta (viralEStar lam 1 beta 1 b delta)).charpoly = 0 ∧
      0 < μ.re := by
  have hb0_lt : bCrit 1 beta delta < b := hbH0.trans hb
  have hb1 : 1 < b := (one_lt_bCrit one_pos hbeta hdelta).trans hb0_lt
  have hH_neg := (viral3HurwitzH_neg_iff_viral3Phi_neg hlam hbeta hdelta hb0_lt).mpr
    ((viral3Phi_neg_iff_root_lt hlam hbeta hdelta hbH0 hbH hb0_lt.le).mpr hb)
  obtain ⟨ha1, ha3⟩ := viral3A1_pos_and_viral3A3_pos hlam hbeta hdelta hb0_lt
  set a1 := viral3A1 lam beta b delta; set a2 := viral3A2 lam beta b delta
  set a3 := viral3A3 lam beta b delta
  have hnot_re : ¬ ∀ z : ℂ,
      z ^ 3 + (a1 : ℂ) * z ^ 2 + (a2 : ℂ) * z + (a3 : ℂ) = 0 → z.re < 0 := by
    rw [Polynomial.forall_re_neg_of_cubic_iff]
    rintro ⟨_, _, _, hprod⟩; rw [viral3HurwitzH_def] at hH_neg; linarith
  push Not at hnot_re; obtain ⟨μ, hμ_eq, hμ_nn⟩ := hnot_re
  have hμ_pos : 0 < μ.re := lt_of_le_of_ne hμ_nn fun h0 ↦ by
    by_cases him : μ.im = 0
    · rw [show μ = 0 from Complex.ext h0.symm him] at hμ_eq
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, zero_add, Complex.ofReal_eq_zero] at hμ_eq; linarith
    · obtain ⟨_, ha3_eq⟩ := (cubic_has_pure_imag_roots_iff a1 a2 a3).mp ⟨μ, h0.symm, him, hμ_eq⟩
      rw [viral3HurwitzH_def] at hH_neg; linarith
  refine ⟨μ, ?_, hμ_pos⟩
  rw [viralJacobian3_viralEStar_charpoly hbeta.ne' (by linarith) (by positivity)]
  simpa [map_add, map_mul, map_pow, aeval_X, aeval_C] using hμ_eq

/-- `E_*` is not Lyapunov stable on `ℝ^3` when `b > b_H` (`K = γ = 1`). -/
theorem not_isLyapunovStable_viralEStar_of_bH_lt {lam beta delta b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0) (hb : b_H < b) :
    ¬ ODE.IsLyapunovStable (viralField3 lam 1 beta 1 b delta)
      (viralEStar lam 1 beta 1 b delta) :=
  have hb1 : 1 < b := (one_lt_bCrit one_pos hbeta hdelta).trans (hbH0.trans hb)
  ODE.not_isLyapunovStable_of_contDiffAt_matrix_exists_charpoly_re_pos
    (viralField3_viralEStar one_ne_zero hbeta.ne' (by linarith) (by positivity))
    (viralField3_contDiffAt_one lam 1 beta 1 b delta _)
    (hasFDerivAt_viralField3 lam 1 beta 1 b delta _)
    (viralJacobian3_viralEStar_exists_re_pos_of_bH_lt hlam hbeta hdelta hbH0 hbH hb)

/-- `E_*` is unstable on `viralDomain3` when `b > b_H` (`K = γ = 1`, `3.tex:125-147`). -/
theorem isLocalUnstableOn_viralEStar_viralDomain3_of_bH_lt {lam beta delta b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0) (hb : b_H < b) :
    ODE.IsLocalUnstableOn (viralField3 lam 1 beta 1 b delta)
      (viralDomain3 1 1 b delta) (viralEStar lam 1 beta 1 b delta) := by
  have hb0_lt := hbH0.trans hb
  have hR0 := (one_lt_basicReprNumber_iff one_pos hbeta hdelta).mpr hb0_lt
  have hb1 : 1 < b := (one_lt_bCrit one_pos hbeta hdelta).trans hb0_lt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (viralEStar_mem_nhds_viralDomain3 hlam one_pos hbeta one_pos hdelta hR0)
  exact (isLocalUnstableOn_of_not_isLyapunovStable_of_isOpen isOpen_ball (Metric.mem_ball_self hr)
    (viralField3_viralEStar one_ne_zero hbeta.ne' (by linarith) (by positivity))
    (not_isLyapunovStable_viralEStar_of_bH_lt hlam hbeta hdelta hbH0 hbH hb)).mono_domain hball

/-- `E_*` is unstable on `posOrthant3` when `b > b_H` (`K = γ = 1`). -/
theorem isLocalUnstableOn_viralEStar_posOrthant3_of_bH_lt {lam beta delta b_H b : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hdelta : 0 < delta)
    (hbH0 : bCrit 1 beta delta < b_H) (hbH : viral3Phi lam beta delta b_H = 0) (hb : b_H < b) :
    ODE.IsLocalUnstableOn (viralField3 lam 1 beta 1 b delta)
      posOrthant3 (viralEStar lam 1 beta 1 b delta) :=
  have hR0 := (one_lt_basicReprNumber_iff one_pos hbeta hdelta).mpr (hbH0.trans hb)
  have hb1 : 1 < b := (one_lt_bCrit one_pos hbeta hdelta).trans (hbH0.trans hb)
  isLocalUnstableOn_of_not_isLyapunovStable_of_isOpen isOpen_posOrthant3
    ((viralEStar_mem_posOrthant3_iff hlam one_pos hbeta one_pos hdelta).mpr hR0)
    (viralField3_viralEStar one_ne_zero hbeta.ne' (by linarith) (by positivity))
    (not_isLyapunovStable_viralEStar_of_bH_lt hlam hbeta hdelta hbH0 hbH hb)

/-- `E_*` is unstable on `viralDomain3`, `posOrthant3`, and `ℝ^3` for general `K > 0, γ > 0`
when `b > b_H` (`3.tex:43, 125-147`). -/
theorem isLocalUnstableOn_viralEStar_viralDomain3_rescaled_of_bH_lt
    {lam K beta gamma delta b_H b : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hbH0 : bCrit K beta delta < b_H)
    (hbH : viral3Phi (lam / gamma) (beta * K / gamma) (delta / gamma) b_H = 0)
    (hb : b_H < b) :
    ODE.IsLocalUnstableOn (viralField3 lam K beta gamma b delta)
      (viralDomain3 K gamma b delta) (viralEStar lam K beta gamma b delta) ∧
      ODE.IsLocalUnstableOn (viralField3 lam K beta gamma b delta)
        posOrthant3 (viralEStar lam K beta gamma b delta) ∧
      ¬ ODE.IsLyapunovStable (viralField3 lam K beta gamma b delta)
        (viralEStar lam K beta gamma b delta) := by
  set lam' := lam / gamma; set beta' := beta * K / gamma; set delta' := delta / gamma
  have hlam' : 0 < lam' := div_pos hlam hgamma; have hbeta' : 0 < beta' := by positivity
  have hdelta' : 0 < delta' := div_pos hdelta hgamma
  obtain ⟨_, hbCrit_eq, _, _, hE_eq, _⟩ := viral3_rescaled_quantities hK hgamma 0
  have hbH0' : bCrit 1 beta' delta' < b_H := hbCrit_eq ▸ hbH0
  have hdom : ODE.IsLocalUnstableOn (viralField3 lam K beta gamma b delta)
      (viralDomain3 K gamma b delta) (viralEStar lam K beta gamma b delta) := by
    refine isLocalUnstableOn_viralField3_of_rescaled hK hgamma ?_
    rw [viralDomain3_image_inv_smul hK hgamma, hE_eq]
    exact isLocalUnstableOn_viralEStar_viralDomain3_of_bH_lt hlam' hbeta' hdelta' hbH0' hbH hb
  have hpos : ODE.IsLocalUnstableOn (viralField3 lam K beta gamma b delta)
      posOrthant3 (viralEStar lam K beta gamma b delta) := by
    refine isLocalUnstableOn_viralField3_of_rescaled hK hgamma ?_
    rw [posOrthant3_image_inv_smul hK, hE_eq]
    exact isLocalUnstableOn_viralEStar_posOrthant3_of_bH_lt hlam' hbeta' hdelta' hbH0' hbH hb
  exact ⟨hdom, hpos, not_isLyapunovStable_of_unstable hdom⟩

/-- **Figure `f:bif11T` numerical witness (`3.tex:151-170`)**: for
`λ = 0.36, β = 0.11, δ = 0.44, K = γ = 1`, we have `b_0 = 5`, `27.76 < b_H < 27.77`, `E_*` is
locally asymptotically stable at `b = 10`, and unstable at `b = 28`. -/
theorem bif11T_witness :
    let lam : ℝ := 36 / 100; let beta : ℝ := 11 / 100; let delta : ℝ := 44 / 100
    bCrit 1 beta delta = 5 ∧
      ∃ b_H : ℝ, bCrit 1 beta delta < b_H ∧ viral3Phi lam beta delta b_H = 0 ∧
        (2776 / 100 < b_H ∧ b_H < 2777 / 100) ∧
        ODE.IsLocallyAsymptoticallyStable (viralField3 lam 1 beta 1 10 delta)
          (viralEStar lam 1 beta 1 10 delta) ∧
        ODE.IsLocalUnstableOn (viralField3 lam 1 beta 1 28 delta)
          (viralDomain3 1 1 28 delta) (viralEStar lam 1 beta 1 28 delta) ∧
        ODE.IsLocalUnstableOn (viralField3 lam 1 beta 1 28 delta)
          posOrthant3 (viralEStar lam 1 beta 1 28 delta) ∧
        ¬ ODE.IsLyapunovStable (viralField3 lam 1 beta 1 28 delta)
          (viralEStar lam 1 beta 1 28 delta) := by
  intro lam beta delta
  have hlam : 0 < lam := by norm_num [lam]
  have hbeta : 0 < beta := by norm_num [beta]
  have hdelta : 0 < delta := by norm_num [delta]
  have hb0 : bCrit 1 beta delta = 5 := by norm_num [bCrit_def, beta, delta]
  obtain ⟨b_H, ⟨hbH0, hbH⟩, _⟩ := viral3Phi_existsUnique_root_gt_bCrit hlam hbeta hdelta
  have hpos : 0 < viral3Phi lam beta delta (2776 / 100) := by
    norm_num [lam, beta, delta, viral3Phi_def, viral3PhiB4_def, viral3PhiB3_def,
      viral3PhiB2_def, viral3PhiB1_def, viral3PhiB0_def]
  have hneg : viral3Phi lam beta delta (2777 / 100) < 0 := by
    norm_num [lam, beta, delta, viral3Phi_def, viral3PhiB4_def, viral3PhiB3_def,
      viral3PhiB2_def, viral3PhiB1_def, viral3PhiB0_def]
  have hlo : (2776 / 100 : ℝ) < b_H :=
    (viral3Phi_pos_iff_lt_root hlam hbeta hdelta hbH0 hbH (by rw [hb0]; norm_num)).mp hpos
  have hhi : b_H < (2777 / 100 : ℝ) :=
    (viral3Phi_neg_iff_root_lt hlam hbeta hdelta hbH0 hbH (by rw [hb0]; norm_num)).mp hneg
  exact ⟨hb0, b_H, hbH0, hbH, ⟨hlo, hhi⟩,
    isLocallyAsymptoticallyStable_viralEStar_of_mem_Ioo hlam hbeta hdelta hbH0 hbH
      ⟨by rw [hb0]; norm_num, by linarith⟩,
    isLocalUnstableOn_viralEStar_viralDomain3_of_bH_lt hlam hbeta hdelta hbH0 hbH (by linarith),
    isLocalUnstableOn_viralEStar_posOrthant3_of_bH_lt hlam hbeta hdelta hbH0 hbH (by linarith),
    not_isLyapunovStable_viralEStar_of_bH_lt hlam hbeta hdelta hbH0 hbH (by linarith)⟩

end Papers.arxiv_2210_00401
