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

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Four-Dimensional Domain Invariance, Boundedness, and Boundary Equilibria (`arxiv:2210.00401`)

Formalization of orthant invariance and rescaling (`int.tex:41-47`), domain invariance and
eventual boundedness (`Ch1.tex:11-95`), and boundary equilibrium classification (`Viro_teo_413`,
`bd.tex:1-36`) for Adenane–Avila-Vales–Avram–Halanay–Pérez (`arXiv:2210.00401`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- Orthant invariance and rescaling: `nonnegOrthant4_local_positivelyInvariant`,
  `nonnegOrthant4_positivelyInvariant`, `viroField_smul_eq`, `viroField_rescaled_deriv`.
- Domain invariance, repairs, and eventual boundedness: `viroDomain_one_positivelyInvariant`,
  `viroDomain_zero_not_positivelyInvariant_counterexample`,
  `viroDomain_zero_positivelyInvariant_of_le`, `viroDomain0Repaired`,
  `viroDomain0Repaired_positivelyInvariant`, `eventually_le_viroBounds_of_globalForwardODESol`,
  and `limsup_*_le_of_viroField`.
- Boundary equilibria (`Viro_teo_413`): `viroField_viroE0`, `viroField_viroEK`,
  `viroField_viroEStar`, `viroField_viroEN_zero`, `viroField_viroEN_one`,
  `viroField_eq_zero_of_zero_or_three`, `viroEN_mem_not_nonnegOrthant4`,
  `viroEStar_pos_bounds`, `viroEStar_mem_viroDomain_one`, `viroEStar_mem_viroDomain0Repaired`.

## Formalization notes

- **Domain invariance (`Ch1.tex:14-25`, `eps = 0`)**: `viroDomain ... 0` fails positive
  invariance when `rho * betaY * K > c` (`viroDomain_zero_not_positivelyInvariant_counterexample`);
  repaired either by assuming `rho * betaY * K ≤ c` (`viroDomain_zero_positivelyInvariant_of_le`)
  or by using `y + z / rho ≤ beta * b * gamma * K ^ 2 / (delta * min gamma c)`
  (`viroDomain0Repaired`).
-/


public section

open Filter Matrix Metric Polynomial Set Topology
open scoped NNReal

namespace Papers.arxiv_2210_00401

private lemma fin4_eq_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma nonneg_vec4 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) : ∀ i : Fin 4, 0 ≤ ![a, b, c, d] i := by
  intro i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exacts [ha, hb, hc, hd]

/-! ### 1. Orthant Invariance and Rescaling (`int.tex:41-47`) -/

/-- `nonnegOrthant4` is locally positively invariant under `viroField` for all `eps : ℕ`. -/
theorem nonnegOrthant4_local_positivelyInvariant
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) {T : ℝ} {u : ℝ → Fin 4 → ℝ}
    (hu : ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ (u 0) T u) (hu0 : u 0 ∈ nonnegOrthant4) :
    ∀ t ∈ Icc 0 T, u t ∈ nonnegOrthant4 := by
  simp only [mem_nonnegOrthant4_iff]
  refine mem_nonnegOrthant_of_inward_fin
    (contDiff_one_viroField lam K beta rho betaY gamma b delta betaV c eps)
    hu.nonneg hu.continuousOn (fun t ht ↦ hu.hasDerivWithinAt_Ici ht)
    (mem_nonnegOrthant4_iff.mp hu0) fun y hy i hzi ↦ ?_
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · simp only [viroField_apply_zero, hzi, mul_zero, zero_mul, sub_zero, le_refl]
  · simp only [viroField_apply_one, hzi, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg (mul_nonneg hbeta (hy 0)) (hy 2)
  · simp only [viroField_apply_two, hzi, mul_zero, zero_mul, sub_zero]
    exact mul_nonneg (mul_nonneg hb hgamma) (hy 1)
  · simp only [viroField_apply_three, hzi, zero_mul, le_refl]

/-- `nonnegOrthant4` is positively invariant under `viroField` (`int.tex:41-45`). -/
theorem nonnegOrthant4_positivelyInvariant
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) :
    ODE.IsPositivelyInvariant (viroField lam K beta rho betaY gamma b delta betaV c eps)
      nonnegOrthant4 := by
  rw [ODE.isPositivelyInvariant_iff]
  intro u hu hu0 t ht
  exact nonnegOrthant4_local_positivelyInvariant hbeta hgamma hb
    (by simpa only [hu.apply_zero] using hu.restrict_Icc ht) hu0 t ⟨ht, le_rfl⟩

/-- Algebraic rescaling `(x, y, v, z) = K (x̃, ỹ, ṽ, z̃)` and time-scale `γ` (`int.tex:47`). -/
theorem viroField_smul_eq (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ)
    (hK : K ≠ 0) (hgamma : gamma ≠ 0) (u : Fin 4 → ℝ) :
    viroField lam K beta rho betaY gamma b delta betaV c eps (K • u) =
      (K * gamma) • viroField (lam / gamma) 1 (beta * K / gamma) rho
        (betaY * K / gamma) 1 b (delta / gamma) (betaV * K / gamma)
        (c * K ^ eps / gamma) eps u := by
  ext i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [viroField_apply_zero, viroField_apply_one, viroField_apply_two,
      viroField_apply_three, Pi.smul_apply, smul_eq_mul, mul_pow]
  · field_simp [hK, hgamma]
  · field_simp [hgamma]
  · field_simp [hgamma]
  · field_simp [hgamma]

/-- Rescaled ODE trajectories: `ũ` solving the `(K = 1, γ = 1)` system gives `K • ũ (γ * t)`. -/
theorem viroField_rescaled_deriv
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hK : 0 < K) (hgamma : 0 < gamma) {uTilde : ℝ → Fin 4 → ℝ} {u₀Tilde : Fin 4 → ℝ}
    (hu : ODE.IsGlobalForwardODESol
      (viroField (lam / gamma) 1 (beta * K / gamma) rho (betaY * K / gamma)
        1 b (delta / gamma) (betaV * K / gamma) (c * K ^ eps / gamma) eps)
      univ u₀Tilde uTilde) :
    ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ (K • u₀Tilde) (fun t ↦ K • uTilde (gamma * t)) := by
  refine ⟨by simp [hu.apply_zero], fun _ _ ↦ mem_univ _, fun t ht ↦ ?_⟩
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ gamma * s) gamma (Ici 0) t := by
    simpa using (((hasDerivAt_id t).const_mul gamma).hasDerivWithinAt (s := Ici 0))
  have hcomp := ((hu.hasDerivWithinAt (mul_nonneg hgamma.le ht)).scomp t hlin
    (fun s (hs : 0 ≤ s) ↦ mul_nonneg hgamma.le hs)).const_smul K
  rwa [smul_smul, ← viroField_smul_eq _ _ _ _ _ _ _ _ _ _ _ hK.ne' hgamma.ne'] at hcomp

/-! ### 2. Boundedness, Domain Invariance, and Repaired `ε = 0` Domain (`Ch1.tex:11-95`) -/

private lemma locallyLipschitzOn_viroField
    (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) :
    LocallyLipschitzOn univ (viroField lam K beta rho betaY gamma b delta betaV c eps) :=
  fun x _ ↦
    let ⟨L, t, ht, hL⟩ := ((contDiff_one_viroField lam K beta rho betaY gamma b delta
      betaV c eps).contDiffAt (x := x)).exists_lipschitzOnWith
    ⟨L, t, nhdsWithin_le_nhds ht, hL⟩

private lemma hasDerivWithinAt_coord {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Ω : Set (Fin n → ℝ)} {u : ℝ → Fin n → ℝ} {T : ℝ}
    (hu : ODE.IsLocalForwardODESol f Ω (u 0) T u) (i : Fin n) {s : ℝ} (hs : s ∈ Ico 0 T) :
    HasDerivWithinAt (fun t ↦ u t i) (f (u s) i) (Ici s) s :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    |>.comp_hasDerivWithinAt s (hu.hasDerivWithinAt_Ici hs)

private lemma hasDerivWithinAt_coord_global {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {Ω : Set (Fin n → ℝ)} {u : ℝ → Fin n → ℝ} {u₀ : Fin n → ℝ}
    (hu : ODE.IsGlobalForwardODESol f Ω u₀ u) (i : Fin n) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun t ↦ u t i) (f (u s) i) (Ici s) s :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    |>.comp_hasDerivWithinAt s (hu.hasDerivWithinAt_Ici hs)

private lemma add_zero_one_le_of_localODESol
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbetaY : 0 ≤ betaY) (hgamma : 0 ≤ gamma)
    {T : ℝ} {u : ℝ → Fin 4 → ℝ}
    (hu : ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ (u 0) T u) (hnn : ∀ t ∈ Icc 0 T, u t ∈ nonnegOrthant4) (h0 : u 0 0 + u 0 1 ≤ K) :
    ∀ t ∈ Icc 0 T, u t 0 + u t 1 ≤ K := fun t ht ↦ by
  refine le_of_hasDerivWithinAt_nonpos_of_ge (V := fun s ↦ u s 0 + u s 1) (M := 0)
    (((continuous_apply 0).comp_continuousOn hu.continuousOn).add
      ((continuous_apply 1).comp_continuousOn hu.continuousOn))
    (fun s hs ↦ (hasDerivWithinAt_coord hu 0 hs).add (hasDerivWithinAt_coord hu 1 hs))
    h0 (fun s hs hge ↦ ?_) ht
  have hsnn := mem_nonnegOrthant4_iff.mp (hnn s (Ico_subset_Icc_self hs))
  have h1 : lam * u s 0 * (1 - (u s 0 + u s 1) / K) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam (hsnn 0))
      (sub_nonpos.mpr ((one_le_div hK).mpr hge))
  simp only [viroField_apply_zero, viroField_apply_one, zero_mul]
  linarith [mul_nonneg hgamma (hsnn 1), mul_nonneg (mul_nonneg hbetaY (hsnn 1)) (hsnn 3)]

private lemma two_le_of_localODESol
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hbeta : 0 ≤ beta) (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV)
    {T : ℝ} {u : ℝ → Fin 4 → ℝ}
    (hu : ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ (u 0) T u) (hnn : ∀ t ∈ Icc 0 T, u t ∈ nonnegOrthant4)
    (hy : ∀ t ∈ Icc 0 T, u t 1 ≤ K) (h0 : u 0 2 ≤ b * gamma * K / delta) :
    ∀ t ∈ Icc 0 T, u t 2 ≤ b * gamma * K / delta := fun t ht ↦ by
  refine le_of_hasDerivWithinAt_nonpos_of_ge (V := fun s ↦ u s 2) (M := 0)
    ((continuous_apply 2).comp_continuousOn hu.continuousOn)
    (fun s hs ↦ hasDerivWithinAt_coord hu 2 hs) h0 (fun s hs hge ↦ ?_) ht
  have hsnn := mem_nonnegOrthant4_iff.mp (hnn s (Ico_subset_Icc_self hs))
  simp only [viroField_apply_two, zero_mul]
  linarith [mul_le_mul_of_nonneg_left (hy s (Ico_subset_Icc_self hs)) (mul_nonneg hb hgamma),
    mul_nonneg (mul_nonneg hbeta (hsnn 0)) (hsnn 2),
    mul_nonneg (mul_nonneg hbetaV (hsnn 2)) (hsnn 3), (div_le_iff₀ hdelta).mp hge]

private def viroBox0 (rho b gamma delta K B : ℝ) : Set (Fin 4 → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta ∧ u 1 + u 3 / rho ≤ B}

private lemma isCompact_viroBox0 (rho b gamma delta K B : ℝ) (hrho : 0 < rho) :
    IsCompact (viroBox0 rho b gamma delta K B) := by
  let Bmax : ℝ := max K (max (b * gamma * K / delta) (rho * B))
  refine (isCompact_univ_pi fun _ : Fin 4 ↦ isCompact_Icc (a := (0 : ℝ)) (b := Bmax))
    |>.of_isClosed_subset ?_ fun u hu i _ ↦ ⟨hu.1 i, ?_⟩
  · have heq : viroBox0 rho b gamma delta K B = (⋂ i : Fin 4, {u : Fin 4 → ℝ | 0 ≤ u i}) ∩
        ({u | u 0 + u 1 ≤ K} ∩ ({u | u 2 ≤ b * gamma * K / delta} ∩
          {u | u 1 + u 3 / rho ≤ B})) := by ext u; simp [viroBox0]
    rw [heq]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_le (by fun_prop) continuous_const).inter
        ((isClosed_le (continuous_apply (2 : Fin 4)) continuous_const).inter
          (isClosed_le (by fun_prop) continuous_const)))
  · fin_cases i
    · exact (by linarith [hu.1 1, hu.2.1] : u 0 ≤ K).trans (le_max_left _ _)
    · exact (by linarith [hu.1 0, hu.2.1] : u 1 ≤ K).trans (le_max_left _ _)
    · exact hu.2.2.1.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hz : u 3 ≤ rho * B := by
        calc u 3 = rho * (u 3 / rho) := by field_simp [hrho.ne']
          _ ≤ rho * B := mul_le_mul_of_nonneg_left (by linarith [hu.1 1, hu.2.2.2]) hrho.le
      exact hz.trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma viroBox0_local_positivelyInvariant
    {lam K beta rho betaY gamma b delta betaV c B : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 < rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hB : beta * b * gamma * K ^ 2 / (delta * min gamma c) ≤ B)
    {T : ℝ} {u : ℝ → Fin 4 → ℝ}
    (hu : ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 0)
      univ (u 0) T u) (hu0 : u 0 ∈ viroBox0 rho b gamma delta K B) :
    ∀ t ∈ Icc 0 T, u t ∈ viroBox0 rho b gamma delta K B := by
  have hnn := nonnegOrthant4_local_positivelyInvariant hbeta hgamma.le hb hu
    (mem_nonnegOrthant4_iff.mpr hu0.1)
  have hxy := add_zero_one_le_of_localODESol hlam hK hbetaY hgamma.le hu hnn hu0.2.1
  have hx : ∀ t ∈ Icc 0 T, u t 0 ≤ K := fun t ht ↦ by
    linarith [mem_nonnegOrthant4_iff.mp (hnn t ht) 1, hxy t ht]
  have hy : ∀ t ∈ Icc 0 T, u t 1 ≤ K := fun t ht ↦ by
    linarith [mem_nonnegOrthant4_iff.mp (hnn t ht) 0, hxy t ht]
  have hv := two_le_of_localODESol hbeta hgamma.le hb hdelta hbetaV hu hnn hy hu0.2.2.1
  have hσ : 0 < min gamma c := lt_min hgamma hc
  have hw : ∀ t ∈ Icc 0 T, u t 1 + u t 3 / rho ≤ B := fun t ht ↦ by
    refine le_of_hasDerivWithinAt_nonpos_of_ge (V := fun s ↦ u s 1 + u s 3 / rho) (M := 0)
      (((continuous_apply 1).comp_continuousOn hu.continuousOn).add
        (((continuous_apply 3).comp_continuousOn hu.continuousOn).div_const rho))
      (fun s hs ↦ (hasDerivWithinAt_coord hu 1 hs).add
        ((hasDerivWithinAt_coord hu 3 hs).div_const rho))
      hu0.2.2.2 (fun s hs hge ↦ ?_) ht
    have hs_icc := Ico_subset_Icc_self hs
    have hsnn := mem_nonnegOrthant4_iff.mp (hnn s hs_icc)
    have hbv : beta * u s 0 * u s 2 ≤ beta * b * gamma * K ^ 2 / delta :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (hx s hs_icc) hbeta) (hv s hs_icc) (hsnn 2)
        (mul_nonneg hbeta hK.le)).trans_eq (by ring)
    have hlin : min gamma c * (u s 1 + u s 3 / rho) ≤ gamma * u s 1 + c * (u s 3 / rho) := by
      linarith [mul_le_mul_of_nonneg_right (min_le_left gamma c) (hsnn 1),
        mul_le_mul_of_nonneg_right (min_le_right gamma c) (div_nonneg (hsnn 3) hrho.le)]
    have hbound : beta * b * gamma * K ^ 2 / delta ≤ min gamma c * B := by
      rw [show beta * b * gamma * K ^ 2 / delta = min gamma c * (beta * b * gamma * K ^ 2 /
          (delta * min gamma c)) by field_simp [hdelta.ne', hσ.ne']]
      exact mul_le_mul_of_nonneg_left hB hσ.le
    have hcalc : viroField lam K beta rho betaY gamma b delta betaV c 0 (u s) 1 +
        viroField lam K beta rho betaY gamma b delta betaV c 0 (u s) 3 / rho =
        beta * u s 0 * u s 2 - (gamma * u s 1 + c * (u s 3 / rho)) := by
      simp only [viroField_apply_one, viroField_apply_three, pow_zero, mul_one]
      field_simp [hrho.ne']; ring
    rw [hcalc, zero_mul]; linarith [mul_le_mul_of_nonneg_left hge hσ.le]
  exact fun t ht ↦ ⟨mem_nonnegOrthant4_iff.mp (hnn t ht), hxy t ht, hv t ht, hw t ht⟩

/-- For `eps = 1`, `viroDomain ... 1` is locally positively invariant (`Ch1.tex:14-25`). -/
theorem viroDomain_one_local_positivelyInvariant
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    {T : ℝ} {u : ℝ → Fin 4 → ℝ}
    (hu : ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 1)
      univ (u 0) T u) (hu0 : u 0 ∈ viroDomain beta rho betaY gamma b delta K c 1) :
    ∀ t ∈ Icc 0 T, u t ∈ viroDomain beta rho betaY gamma b delta K c 1 := by
  rw [mem_viroDomain_iff] at hu0
  have hnn := nonnegOrthant4_local_positivelyInvariant hbeta hgamma hb hu
    (mem_nonnegOrthant4_iff.mpr hu0.1)
  have hxy := add_zero_one_le_of_localODESol hlam hK hbetaY hgamma hu hnn hu0.2.1
  have hy : ∀ t ∈ Icc 0 T, u t 1 ≤ K := fun t ht ↦ by
    linarith [mem_nonnegOrthant4_iff.mp (hnn t ht) 0, hxy t ht]
  have hv := two_le_of_localODESol hbeta hgamma hb hdelta hbetaV hu hnn hy hu0.2.2.1
  have hz : ∀ t ∈ Icc 0 T, u t 3 ≤ rho * betaY * K / c := fun t ht ↦ by
    refine le_of_hasDerivWithinAt_nonpos_of_ge (V := fun s ↦ u s 3) (M := 0)
      ((continuous_apply 3).comp_continuousOn hu.continuousOn)
      (fun s hs ↦ hasDerivWithinAt_coord hu 3 hs)
      (by simpa only [viroZeta_one] using hu0.2.2.2) (fun s hs hge ↦ ?_) ht
    have hsnn := mem_nonnegOrthant4_iff.mp (hnn s (Ico_subset_Icc_self hs))
    have h1 := mul_le_mul_of_nonneg_left (hy s (Ico_subset_Icc_self hs)) (mul_nonneg hrho hbetaY)
    have h2 : rho * betaY * K ≤ u s 3 * c := (div_le_iff₀ hc).mp hge
    simp only [viroField_apply_three, pow_one, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hsnn 3) (by linarith)
  exact fun t ht ↦ mem_viroDomain_iff.mpr ⟨mem_nonnegOrthant4_iff.mp (hnn t ht),
    hxy t ht, hv t ht, by simpa only [viroZeta_one] using hz t ht⟩

/-- For `eps = 1`, `viroDomain ... 1` is positively invariant (`Ch1.tex:14-25`). -/
theorem viroDomain_one_positivelyInvariant
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c) :
    ODE.IsPositivelyInvariant (viroField lam K beta rho betaY gamma b delta betaV c 1)
      (viroDomain beta rho betaY gamma b delta K c 1) := by
  rw [ODE.isPositivelyInvariant_iff]; intro u hu hu0 t ht
  exact viroDomain_one_local_positivelyInvariant hlam hK hbeta hrho hbetaY hgamma hb hdelta
    hbetaV hc (by simpa only [hu.apply_zero] using hu.restrict_Icc ht) hu0 t ⟨ht, le_rfl⟩

/-- Global existence and uniqueness inside `viroDomain ... 1` (`Ch1.tex:14-25`). -/
theorem exists_globalForwardODESol_viroDomain_one
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    {u₀ : Fin 4 → ℝ} (hu₀ : u₀ ∈ viroDomain beta rho betaY gamma b delta K c 1) :
    ∃ u : ℝ → Fin 4 → ℝ,
      ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 1)
        (viroDomain beta rho betaY gamma b delta K c 1) u₀ u ∧
      ∀ y : ℝ → Fin 4 → ℝ,
        ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 1)
          (viroDomain beta rho betaY gamma b delta K c 1) u₀ y → EqOn y u (Ici 0) := by
  obtain ⟨u, hu, huD, huniq⟩ := ODE.existsUnique_globalForwardODESol_of_compact_trap
    isOpen_univ (locallyLipschitzOn_viroField lam K beta rho betaY gamma b delta betaV c 1)
    (isCompact_viroDomain beta rho betaY gamma b delta K c 1) (subset_univ _) hu₀
    fun T _ x hx t ht ↦ viroDomain_one_local_positivelyInvariant hlam hK hbeta hrho hbetaY hgamma
      hb hdelta hbetaV hc (by simpa only [hx.apply_zero] using hx)
      (hx.apply_zero.symm ▸ hu₀) t ht
  exact ⟨u, ⟨hu.apply_zero, huD, fun t ht ↦ hu.hasDerivWithinAt ht⟩,
    fun y hy ↦ huniq y ⟨hy.apply_zero, fun _ _ ↦ mem_univ _, fun t ht ↦ hy.hasDerivWithinAt ht⟩⟩

/-- Repaired epidemiological domain `\widetilde{Ω}_0` for `eps = 0`, replacing the `z` bound by
`y + z / rho ≤ beta * b * gamma * K ^ 2 / (delta * min gamma c)`. -/
def viroDomain0Repaired (beta rho gamma b delta K c : ℝ) : Set (Fin 4 → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta ∧
    u 1 + u 3 / rho ≤ beta * b * gamma * K ^ 2 / (delta * min gamma c)}

theorem viroDomain0Repaired_def (beta rho gamma b delta K c : ℝ) :
    viroDomain0Repaired beta rho gamma b delta K c =
      {u : Fin 4 → ℝ | (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta ∧
        u 1 + u 3 / rho ≤ beta * b * gamma * K ^ 2 / (delta * min gamma c)} := by rfl

@[simp] theorem mem_viroDomain0Repaired_iff {beta rho gamma b delta K c : ℝ} {u : Fin 4 → ℝ} :
    u ∈ viroDomain0Repaired beta rho gamma b delta K c ↔
      (∀ i, 0 ≤ u i) ∧ u 0 + u 1 ≤ K ∧ u 2 ≤ b * gamma * K / delta ∧
        u 1 + u 3 / rho ≤ beta * b * gamma * K ^ 2 / (delta * min gamma c) := by rfl

theorem viroDomain0Repaired_subset_nonnegOrthant4 {beta rho gamma b delta K c : ℝ} :
    viroDomain0Repaired beta rho gamma b delta K c ⊆ nonnegOrthant4 := fun _ hu ↦
  mem_nonnegOrthant4_iff.mpr (mem_viroDomain0Repaired_iff.mp hu).1

theorem viroDomain0Repaired_subset_viroDomain {beta rho betaY gamma b delta K c : ℝ}
    (hrho : 0 < rho) :
    viroDomain0Repaired beta rho gamma b delta K c ⊆
      viroDomain beta rho betaY gamma b delta K c 0 := by
  intro u hu; rw [mem_viroDomain0Repaired_iff] at hu
  refine mem_viroDomain_iff.mpr ⟨hu.1, hu.2.1, hu.2.2.1, ?_⟩
  rw [viroZeta_zero]
  calc u 3 = rho * (u 3 / rho) := by field_simp [hrho.ne']
    _ ≤ rho * (beta * b * gamma * K ^ 2 / (delta * min gamma c)) :=
        mul_le_mul_of_nonneg_left (by linarith [hu.1 1, hu.2.2.2]) hrho.le
    _ = rho * beta * b * gamma * K ^ 2 / (delta * min gamma c) := by ring

theorem isCompact_viroDomain0Repaired (beta rho gamma b delta K c : ℝ) (hrho : 0 < rho) :
    IsCompact (viroDomain0Repaired beta rho gamma b delta K c) := by
  simpa only [viroDomain0Repaired_def, viroBox0] using
    isCompact_viroBox0 rho b gamma delta K (beta * b * gamma * K ^ 2 / (delta * min gamma c)) hrho

/-- Sharp repair 2 (`Ch1.tex:14-25`, `eps = 0`): `viroDomain0Repaired` is locally positively
invariant unconditionally on `rho * betaY * K` vs `c`. -/
theorem viroDomain0Repaired_local_positivelyInvariant
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 < rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    {T : ℝ} {u : ℝ → Fin 4 → ℝ}
    (hu : ODE.IsLocalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 0)
      univ (u 0) T u) (hu0 : u 0 ∈ viroDomain0Repaired beta rho gamma b delta K c) :
    ∀ t ∈ Icc 0 T, u t ∈ viroDomain0Repaired beta rho gamma b delta K c := by
  simpa only [viroDomain0Repaired_def, viroBox0] using viroBox0_local_positivelyInvariant
    hlam hK hbeta hrho hbetaY hgamma hb hdelta hbetaV hc le_rfl hu
    (mem_viroDomain0Repaired_iff.mp hu0)

/-- Positive invariance of `viroDomain0Repaired` for `eps = 0` (`Ch1.tex:14-25`). -/
theorem viroDomain0Repaired_positivelyInvariant
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 < rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c) :
    ODE.IsPositivelyInvariant (viroField lam K beta rho betaY gamma b delta betaV c 0)
      (viroDomain0Repaired beta rho gamma b delta K c) := by
  rw [ODE.isPositivelyInvariant_iff]; intro u hu hu0 t ht
  exact viroDomain0Repaired_local_positivelyInvariant hlam hK hbeta hrho hbetaY hgamma hb hdelta
    hbetaV hc (by simpa only [hu.apply_zero] using hu.restrict_Icc ht) hu0 t ⟨ht, le_rfl⟩

/-- Sharp repair 1 (`Ch1.tex:14-25`, `eps = 0`): if `rho * betaY * K ≤ c`, `viroDomain ... 0`
is positively invariant. -/
theorem viroDomain_zero_positivelyInvariant_of_le
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 ≤ lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 ≤ gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV)
    (hle : rho * betaY * K ≤ c) :
    ODE.IsPositivelyInvariant (viroField lam K beta rho betaY gamma b delta betaV c 0)
      (viroDomain beta rho betaY gamma b delta K c 0) := by
  rw [ODE.isPositivelyInvariant_iff]; intro u hu hu0 t ht; rw [mem_viroDomain_iff] at hu0 ⊢
  have hloc : ODE.IsLocalForwardODESol
      (viroField lam K beta rho betaY gamma b delta betaV c 0) univ (u 0) t u := by
    simpa only [hu.apply_zero] using hu.restrict_Icc ht
  have hnn := nonnegOrthant4_local_positivelyInvariant hbeta hgamma hb hloc
    (mem_nonnegOrthant4_iff.mpr hu0.1)
  have hxy := add_zero_one_le_of_localODESol hlam hK hbetaY hgamma hloc hnn hu0.2.1
  have hy : ∀ s ∈ Icc 0 t, u s 1 ≤ K := fun s hs ↦ by
    linarith [mem_nonnegOrthant4_iff.mp (hnn s hs) 0, hxy s hs]
  have hv := two_le_of_localODESol hbeta hgamma hb hdelta hbetaV hloc hnn hy hu0.2.2.1
  have hz : ∀ s ∈ Icc 0 t, u s 3 ≤ viroZeta beta rho betaY gamma b delta K c 0 := fun s hs ↦ by
    refine le_of_hasDerivWithinAt_nonpos_of_ge (V := fun r ↦ u r 3) (M := 0)
      ((continuous_apply 3).comp_continuousOn hloc.continuousOn)
      (fun r hr ↦ hasDerivWithinAt_coord hloc 3 hr) hu0.2.2.2 (fun r hr _ ↦ ?_) hs
    have hrnn := mem_nonnegOrthant4_iff.mp (hnn r (Ico_subset_Icc_self hr))
    have h1 := mul_le_mul_of_nonneg_left (hy r (Ico_subset_Icc_self hr)) (mul_nonneg hrho hbetaY)
    simp only [viroField_apply_three, pow_zero, mul_one, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hrnn 3) (by linarith)
  exact ⟨mem_nonnegOrthant4_iff.mp (hnn t ⟨ht, le_rfl⟩), hxy t ⟨ht, le_rfl⟩,
    hv t ⟨ht, le_rfl⟩, hz t ⟨ht, le_rfl⟩⟩

/-- **Counterexample for `Ch1.tex:14-25` (`eps = 0`)**: when `c < rho * betaY * K`, the trajectory
from `![0, K, 0, viroZeta ... 0] ∈ viroDomain ... 0` exits `viroDomain ... 0` at some `t > 0`. -/
theorem viroDomain_zero_not_positivelyInvariant_counterexample
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 < rho) (hbetaY : 0 < betaY)
    (hgamma : 0 < gamma) (hb : 0 < b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    (hgt : c < rho * betaY * K) :
    let ζ0 := viroZeta beta rho betaY gamma b delta K c 0
    let u₀ : Fin 4 → ℝ := ![0, K, 0, ζ0]
    u₀ ∈ viroDomain beta rho betaY gamma b delta K c 0 ∧
      0 < viroField lam K beta rho betaY gamma b delta betaV c 0 u₀ 3 ∧
      (∃ u : ℝ → Fin 4 → ℝ,
        ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 0)
          univ u₀ u ∧
        (∀ t ≥ 0, u t ∈ nonnegOrthant4 ∧ u t 0 + u t 1 ≤ K ∧ u t 2 ≤ b * gamma * K / delta ∧
          u t 3 ≤ rho * K + ζ0) ∧
        ∃ t > 0, ζ0 < u t 3 ∧ u t ∉ viroDomain beta rho betaY gamma b delta K c 0) ∧
      ¬ ODE.IsPositivelyInvariant (viroField lam K beta rho betaY gamma b delta betaV c 0)
        (viroDomain beta rho betaY gamma b delta K c 0) := by
  intro ζ0 u₀
  have hσ : 0 < min gamma c := lt_min hgamma hc
  have hζ0_pos : 0 < ζ0 := by dsimp only [ζ0]; rw [viroZeta_zero]; positivity
  have hu₀_mem : u₀ ∈ viroDomain beta rho betaY gamma b delta K c 0 :=
    mem_viroDomain_iff.mpr ⟨nonneg_vec4 le_rfl hK.le le_rfl hζ0_pos.le,
      by simp [u₀], by simp only [u₀, Matrix.cons_val]; positivity, by simp [u₀, ζ0]⟩
  have hderiv_pos : 0 < viroField lam K beta rho betaY gamma b delta betaV c 0 u₀ 3 := by
    simp only [viroField_apply_three, u₀, Matrix.cons_val, pow_zero, mul_one]
    exact mul_pos hζ0_pos (sub_pos.mpr hgt)
  let B : ℝ := K + beta * b * gamma * K ^ 2 / (delta * min gamma c)
  have hu₀_trap : u₀ ∈ viroBox0 rho b gamma delta K B := by
    refine ⟨(mem_viroDomain_iff.mp hu₀_mem).1, by simp [u₀],
      by simp only [u₀, Matrix.cons_val]; positivity, ?_⟩
    simp only [u₀, Matrix.cons_val_one, Matrix.cons_val, B, ζ0, viroZeta_zero]
    have heq : rho * beta * b * gamma * K ^ 2 / (delta * min gamma c) / rho =
        beta * b * gamma * K ^ 2 / (delta * min gamma c) := by field_simp [hrho.ne']
    linarith
  obtain ⟨u, hu, hu_trap⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_viroField lam K beta rho betaY gamma b delta betaV c 0)
    (isCompact_viroBox0 rho b gamma delta K B hrho) (subset_univ _) hu₀_trap
    fun T _ x hx t ht ↦ viroBox0_local_positivelyInvariant hlam.le hK hbeta.le hrho hbetaY.le
      hgamma hb.le hdelta hbetaV hc (by dsimp only [B]; linarith)
      (by simpa only [hx.apply_zero] using hx) (hx.apply_zero.symm ▸ hu₀_trap) t ht
  have hu_bounds : ∀ t ≥ 0, u t ∈ nonnegOrthant4 ∧ u t 0 + u t 1 ≤ K ∧
      u t 2 ≤ b * gamma * K / delta ∧ u t 3 ≤ rho * K + ζ0 := fun t ht ↦ by
    have hmem := hu_trap t ht
    have hz : u t 3 ≤ rho * K + ζ0 := by
      calc u t 3 = rho * (u t 3 / rho) := by field_simp [hrho.ne']
        _ ≤ rho * B := mul_le_mul_of_nonneg_left (by linarith [hmem.1 1, hmem.2.2.2]) hrho.le
        _ = rho * K + ζ0 := by dsimp only [B, ζ0]; rw [viroZeta_zero]; field_simp [hrho.ne']
    exact ⟨mem_nonnegOrthant4_iff.mpr hmem.1, hmem.2.1, hmem.2.2.1, hz⟩
  have hderiv3 : HasDerivWithinAt (fun t ↦ u t 3)
      (viroField lam K beta rho betaY gamma b delta betaV c 0 u₀ 3) (Ici 0) 0 := by
    simpa only [hu.apply_zero] using hasDerivWithinAt_coord_global hu 3 le_rfl
  set d0 := viroField lam K beta rho betaY gamma b delta betaV c 0 u₀ 3
  have hl := Asymptotics.isLittleO_iff.mp hderiv3.isLittleO (half_pos hderiv_pos)
  rw [eventually_nhdsWithin_iff] at hl
  obtain ⟨r, hr, hr_bound⟩ := Metric.mem_nhds_iff.mp hl
  let t1 : ℝ := r / 2; have ht1_pos : 0 < t1 := half_pos hr
  have hbound := hr_bound (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht1_pos]; exact half_lt_self hr)
    ht1_pos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_pos ht1_pos, smul_eq_mul,
    hu.apply_zero] at hbound
  have h_gt : ζ0 < u t1 3 := by
    have h1 := (abs_le.mp hbound).1; have h2 : u₀ 3 = ζ0 := by simp [u₀]
    linarith [mul_pos hderiv_pos ht1_pos]
  have hnot_mem : u t1 ∉ viroDomain beta rho betaY gamma b delta K c 0 := fun hm ↦
    not_lt_of_ge (mem_viroDomain_iff.mp hm).2.2.2 h_gt
  refine ⟨hu₀_mem, hderiv_pos, ⟨u, hu, hu_bounds, t1, ht1_pos, h_gt, hnot_mem⟩, fun hinv ↦ ?_⟩
  exact hnot_mem ((ODE.isPositivelyInvariant_iff.mp hinv) u
    (by simpa only [hu.apply_zero] using hu) (by simpa only [hu.apply_zero] using hu₀_mem)
    t1 ht1_pos.le)

private lemma eventually_le_of_deriv_le_neg_above
    {V V' : ℝ → ℝ} {t₀ B c₀ : ℝ} (hc₀ : 0 < c₀) (hV : ContinuousOn V (Ici t₀))
    (hVd : ∀ s ≥ t₀, HasDerivWithinAt V (V' s) (Ici s) s)
    (hdec : ∀ s ≥ t₀, B ≤ V s → V' s ≤ -c₀) : ∀ᶠ t in atTop, V t ≤ B := by
  by_cases hhit : ∃ t₁ ≥ t₀, V t₁ ≤ B
  · obtain ⟨t₁, ht₁, hVt₁⟩ := hhit
    exact eventually_atTop.mpr ⟨t₁, fun t ht ↦ le_of_hasDerivWithinAt_nonpos_of_ge (V := V)
      (V' := V') (M := 0) (hV.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht₁)))
      (fun s hs ↦ hVd s (ht₁.trans hs.1)) hVt₁
      (fun s hs hge ↦ by linarith [hdec s (ht₁.trans hs.1) hge]) ⟨ht, le_rfl⟩⟩
  · exfalso; push Not at hhit
    let t₁ : ℝ := t₀ + (V t₀ - B) / c₀ + 1
    have hpos : 0 < (V t₀ - B) / c₀ := div_pos (sub_pos.mpr (hhit t₀ le_rfl)) hc₀
    have ht₀₁ : t₀ ≤ t₁ := by dsimp only [t₁]; linarith
    have hW_le := le_of_hasDerivWithinAt_nonpos_of_ge (V := fun s ↦ V s + c₀ * s)
      (V' := fun s ↦ V' s + c₀) (M := 0)
      ((hV.mono Icc_subset_Ici_self).add (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ by
        simpa using (hVd s hs.1).fun_add
          (((hasDerivAt_id s).const_mul c₀).hasDerivWithinAt (s := Ici s)))
      le_rfl (fun s hs _ ↦ by linarith [hdec s hs.1 (hhit s hs.1).le]) ⟨ht₀₁, le_rfl⟩
    have hcalc : c₀ * (t₁ - t₀) = V t₀ - B + c₀ := by
      dsimp only [t₁]; field_simp [hc₀.ne']; ring
    linarith [hhit t₁ ht₀₁]

/-- Eventual bound `x + y ≤ K + ε` for every nonnegative global solution (`Ch1.tex:59-64`). -/
theorem eventually_add_le_K_of_viroField
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hlam : 0 < lam) (hK : 0 < K) (hbetaY : 0 ≤ betaY) (hgamma : 0 < gamma)
    {u : ℝ → Fin 4 → ℝ} {u₀ : Fin 4 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ u₀ u) (hnn : ∀ t ≥ 0, u t ∈ nonnegOrthant4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, u t 0 + u t 1 ≤ K + ε := by
  let m : ℝ := min (lam * ε / K) gamma
  have hm : 0 < m := lt_min (by positivity) hgamma
  refine eventually_le_of_deriv_le_neg_above (c₀ := m * (K + ε)) (by positivity)
    (((continuous_apply 0).comp_continuousOn hu.continuousOn).add
      ((continuous_apply 1).comp_continuousOn hu.continuousOn))
    (fun s hs ↦ (hasDerivWithinAt_coord_global hu 0 hs).add
      (hasDerivWithinAt_coord_global hu 1 hs)) fun s hs hge ↦ ?_
  have hsnn := mem_nonnegOrthant4_iff.mp (hnn s hs)
  have hsub : 1 - (u s 0 + u s 1) / K ≤ -(ε / K) := by
    have h1 : (K + ε) / K ≤ (u s 0 + u s 1) / K := div_le_div_of_nonneg_right hge hK.le
    have h2 : (K + ε) / K = 1 + ε / K := by field_simp [hK.ne']
    linarith
  have h1 : lam * u s 0 * (1 - (u s 0 + u s 1) / K) ≤ -(lam * ε / K) * u s 0 := by
    have h0 := mul_le_mul_of_nonneg_left hsub (mul_nonneg hlam.le (hsnn 0))
    linarith [show lam * u s 0 * -(ε / K) = -(lam * ε / K) * u s 0 by ring]
  have h2 : -(lam * ε / K) * u s 0 - gamma * u s 1 ≤ -m * (u s 0 + u s 1) := by
    linarith [mul_le_mul_of_nonneg_right (min_le_left (lam * ε / K) gamma) (hsnn 0),
      mul_le_mul_of_nonneg_right (min_le_right (lam * ε / K) gamma) (hsnn 1)]
  have h3 : -m * (u s 0 + u s 1) ≤ -(m * (K + ε)) := by nlinarith [hm.le]
  simp only [viroField_apply_zero, viroField_apply_one]
  linarith [mul_nonneg (mul_nonneg hbetaY (hsnn 1)) (hsnn 3)]

/-- Eventual bound `v ≤ b * gamma * K / delta + ε` (`Ch1.tex:64-66`). -/
theorem eventually_v_le_of_viroField
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV)
    {u : ℝ → Fin 4 → ℝ} {u₀ : Fin 4 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ u₀ u) (hnn : ∀ t ≥ 0, u t ∈ nonnegOrthant4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, u t 2 ≤ b * gamma * K / delta + ε := by
  let ε₁ : ℝ := delta * ε / (2 * (b * gamma + 1))
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp
    (eventually_add_le_K_of_viroField hlam hK hbetaY hgamma hu hnn (by positivity : 0 < ε₁))
  refine eventually_le_of_deriv_le_neg_above (t₀ := max t₁ 0) (c₀ := delta * ε / 2)
    (by positivity) ((continuous_apply 2).comp_continuousOn
      (hu.continuousOn.mono (Ici_subset_Ici.mpr (le_max_right _ _))))
    (fun s hs ↦ hasDerivWithinAt_coord_global hu 2 ((le_max_right _ _).trans hs))
    fun s hs hge ↦ ?_
  have hsnn := mem_nonnegOrthant4_iff.mp (hnn s ((le_max_right _ _).trans hs))
  have hy : u s 1 ≤ K + ε₁ := by linarith [ht₁ s ((le_max_left _ _).trans hs), hsnn 0]
  have hbg : b * gamma * ε₁ ≤ delta * ε / 2 := by
    calc b * gamma * ε₁ ≤ (b * gamma + 1) * ε₁ := by gcongr; linarith
      _ = delta * ε / 2 := by
        dsimp only [ε₁]; field_simp [show b * gamma + 1 ≠ 0 by positivity]
  have hdv : b * gamma * K + delta * ε ≤ delta * u s 2 := by
    have h1 := mul_le_mul_of_nonneg_left hge hdelta.le
    have h2 : delta * (b * gamma * K / delta + ε) = b * gamma * K + delta * ε := by
      field_simp [hdelta.ne']
    linarith
  simp only [viroField_apply_two]
  linarith [mul_le_mul_of_nonneg_left hy (mul_nonneg hb hgamma.le),
    mul_nonneg (mul_nonneg hbeta (hsnn 0)) (hsnn 2),
    mul_nonneg (mul_nonneg hbetaV (hsnn 2)) (hsnn 3)]

/-- Eventual bound on `z` for `eps = 0` (`Ch1.tex:67-86`). -/
theorem eventually_z_le_epsZero_of_viroField
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 < rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    {u : ℝ → Fin 4 → ℝ} {u₀ : Fin 4 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 0)
      univ u₀ u) (hnn : ∀ t ≥ 0, u t ∈ nonnegOrthant4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, u t 3 ≤ viroZeta beta rho betaY gamma b delta K c 0 + ε := by
  let σ : ℝ := min gamma c; have hσ : 0 < σ := lt_min hgamma hc
  let M₀ : ℝ := beta * (b * gamma * K / delta) + beta * K + beta + 1
  have hM₀ : 0 < M₀ := by positivity
  let ε₂ : ℝ := min 1 (σ * ε / (2 * rho * M₀))
  have hε₂ : 0 < ε₂ := lt_min one_pos (by positivity)
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp
    ((eventually_add_le_K_of_viroField hlam hK hbetaY hgamma hu hnn hε₂).and
      (eventually_v_le_of_viroField hlam hK hbeta hbetaY hgamma hb hdelta hbetaV hu hnn hε₂))
  let Bw : ℝ := beta * b * gamma * K ^ 2 / (delta * σ) + ε / rho
  let c₀ : ℝ := σ * ε / (2 * rho)
  have hw : ∀ᶠ t in atTop, u t 1 + u t 3 / rho ≤ Bw := by
    refine eventually_le_of_deriv_le_neg_above (t₀ := max t₂ 0) (c₀ := c₀) (by positivity)
      (((continuous_apply 1).comp_continuousOn (hu.continuousOn.mono (Ici_subset_Ici.mpr
        (le_max_right _ _)))).add
        (((continuous_apply 3).comp_continuousOn (hu.continuousOn.mono
          (Ici_subset_Ici.mpr (le_max_right _ _)))).div_const rho))
      (fun s hs ↦ (hasDerivWithinAt_coord_global hu 1 ((le_max_right _ _).trans hs)).add
        ((hasDerivWithinAt_coord_global hu 3 ((le_max_right _ _).trans hs)).div_const rho))
      fun s hs hge ↦ ?_
    have hsnn := mem_nonnegOrthant4_iff.mp (hnn s ((le_max_right _ _).trans hs))
    have h2s := ht₂ s ((le_max_left _ _).trans hs)
    have hbv : beta * u s 0 * u s 2 ≤ (K + ε₂) * (beta * (b * gamma * K / delta + ε₂)) := by
      linarith [mul_le_mul (by linarith [h2s.1, hsnn 1] : u s 0 ≤ K + ε₂)
        (mul_le_mul_of_nonneg_left h2s.2 hbeta) (mul_nonneg hbeta (hsnn 2)) (by positivity)]
    have hexp : (K + ε₂) * (beta * (b * gamma * K / delta + ε₂)) ≤
        beta * b * gamma * K ^ 2 / delta + ε₂ * M₀ := by
      have h1 : beta * (ε₂ * ε₂) ≤ beta * (ε₂ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hε₂.le) hbeta
      have hsub : (K + ε₂) * (beta * (b * gamma * K / delta + ε₂)) -
          beta * b * gamma * K ^ 2 / delta =
          ε₂ * (beta * (b * gamma * K / delta) + beta * K) + beta * (ε₂ * ε₂) := by ring
      dsimp only [M₀]; linarith [hε₂.le]
    have hM : ε₂ * M₀ ≤ c₀ :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hM₀.le).trans_eq
        (by dsimp only [c₀]; field_simp [hrho.ne', hM₀.ne'])
    have hlin : σ * (u s 1 + u s 3 / rho) ≤ gamma * u s 1 + c * (u s 3 / rho) := by
      linarith [mul_le_mul_of_nonneg_right (min_le_left gamma c) (hsnn 1),
        mul_le_mul_of_nonneg_right (min_le_right gamma c) (div_nonneg (hsnn 3) hrho.le)]
    have hBw : beta * b * gamma * K ^ 2 / delta + 2 * c₀ ≤ σ * Bw := by
      dsimp only [Bw, c₀]
      have heq : σ * (beta * b * gamma * K ^ 2 / (delta * σ) + ε / rho) =
          beta * b * gamma * K ^ 2 / delta + 2 * (σ * ε / (2 * rho)) := by
        field_simp [hdelta.ne', hσ.ne', hrho.ne']
      linarith
    have hcalc : viroField lam K beta rho betaY gamma b delta betaV c 0 (u s) 1 +
        viroField lam K beta rho betaY gamma b delta betaV c 0 (u s) 3 / rho =
        beta * u s 0 * u s 2 - (gamma * u s 1 + c * (u s 3 / rho)) := by
      simp only [viroField_apply_one, viroField_apply_three, pow_zero, mul_one]
      field_simp [hrho.ne']; ring
    rw [hcalc]; linarith [mul_le_mul_of_nonneg_left hge hσ.le]
  refine (hw.and (eventually_ge_atTop (0 : ℝ))).mono fun t ⟨htw, ht0⟩ ↦ ?_
  calc u t 3 = rho * (u t 3 / rho) := by field_simp [hrho.ne']
    _ ≤ rho * Bw := mul_le_mul_of_nonneg_left
        (by linarith [(mem_nonnegOrthant4_iff.mp (hnn t ht0)) 1, htw]) hrho.le
    _ = viroZeta beta rho betaY gamma b delta K c 0 + ε := by
        dsimp only [Bw, σ]; rw [viroZeta_zero]; field_simp [hrho.ne']

/-- Eventual bound on `z` for `eps = 1` (`Ch1.tex:87-94`). -/
theorem eventually_z_le_epsOne_of_viroField
    {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hc : 0 < c)
    {u : ℝ → Fin 4 → ℝ} {u₀ : Fin 4 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c 1)
      univ u₀ u) (hnn : ∀ t ≥ 0, u t ∈ nonnegOrthant4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, u t 3 ≤ viroZeta beta rho betaY gamma b delta K c 1 + ε := by
  let ε₂ : ℝ := c * ε / (2 * (rho * betaY + 1))
  obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp
    (eventually_add_le_K_of_viroField hlam hK hbetaY hgamma hu hnn (by positivity : 0 < ε₂))
  let B : ℝ := viroZeta beta rho betaY gamma b delta K c 1 + ε
  have hB : 0 < B := by dsimp only [B]; rw [viroZeta_one]; positivity
  let c₀ : ℝ := B * (c * ε / 2)
  refine eventually_le_of_deriv_le_neg_above (t₀ := max t₂ 0) (c₀ := c₀) (by positivity)
    ((continuous_apply 3).comp_continuousOn (hu.continuousOn.mono (Ici_subset_Ici.mpr
      (le_max_right _ _))))
    (fun s hs ↦ hasDerivWithinAt_coord_global hu 3 ((le_max_right _ _).trans hs))
    fun s hs hge ↦ ?_
  have hsnn := mem_nonnegOrthant4_iff.mp (hnn s ((le_max_right _ _).trans hs))
  have hy : u s 1 ≤ K + ε₂ := by linarith [ht₂ s ((le_max_left _ _).trans hs), hsnn 0]
  have hrb : rho * betaY * ε₂ ≤ c * ε / 2 := by
    calc rho * betaY * ε₂ ≤ (rho * betaY + 1) * ε₂ := by gcongr; linarith
      _ = c * ε / 2 := by
        dsimp only [ε₂]; field_simp [show rho * betaY + 1 ≠ 0 by positivity]
  have hcz : rho * betaY * K + c * ε ≤ c * u s 3 := by
    have h1 := mul_le_mul_of_nonneg_left hge hc.le
    have h2 : c * B = rho * betaY * K + c * ε := by
      dsimp only [B]; rw [viroZeta_one]; field_simp [hc.ne']
    linarith
  have hlin : rho * betaY * u s 1 - c * u s 3 ≤ -(c * ε / 2) := by
    linarith [mul_le_mul_of_nonneg_left hy (mul_nonneg hrho hbetaY)]
  have h3 := mul_le_mul_of_nonneg_left hlin (hsnn 3)
  have h4 := mul_le_mul_of_nonpos_right hge (by linarith [mul_pos hc hε] : -(c * ε / 2) ≤ 0)
  simp only [viroField_apply_three, pow_one]; dsimp only [c₀]; linarith

/-- Combined eventual bounds for global nonnegative solutions (`eps = 0` or `eps = 1`). -/
theorem eventually_le_viroBounds_of_globalForwardODESol
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ} (heps : eps = 0 ∨ eps = 1)
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 < rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    {u : ℝ → Fin 4 → ℝ} {u₀ : Fin 4 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ u₀ u) (hnn : ∀ t ≥ 0, u t ∈ nonnegOrthant4) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, u t 0 + u t 1 ≤ K + ε ∧ u t 2 ≤ b * gamma * K / delta + ε ∧
      u t 3 ≤ viroZeta beta rho betaY gamma b delta K c eps + ε :=
  (eventually_add_le_K_of_viroField hlam hK hbetaY hgamma hu hnn hε).and
    ((eventually_v_le_of_viroField hlam hK hbeta hbetaY hgamma hb hdelta hbetaV hu hnn hε).and
      (by rcases heps with rfl | rfl
          · exact eventually_z_le_epsZero_of_viroField hlam hK hbeta hrho hbetaY hgamma hb hdelta
              hbetaV hc hu hnn hε
          · exact eventually_z_le_epsOne_of_viroField hlam hK hrho.le hbetaY hgamma hc hu hnn hε))

private lemma limsup_le_of_forall_add_nonneg {g : ℝ → ℝ} {B : ℝ}
    (hnonneg : ∀ᶠ t in atTop, 0 ≤ g t) (hev : ∀ ε > 0, ∀ᶠ t in atTop, g t ≤ B + ε) :
    Filter.limsup g atTop ≤ B :=
  le_of_forall_pos_le_add fun ε hε ↦
    Filter.limsup_le_of_le (IsCoboundedUnder.of_frequently_ge hnonneg.frequently) (hev ε hε)

theorem limsup_add_le_of_viroField
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hlam : 0 < lam) (hK : 0 < K) (hbetaY : 0 ≤ betaY) (hgamma : 0 < gamma)
    {u : ℝ → Fin 4 → ℝ} {u₀ : Fin 4 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ u₀ u) (hnn : ∀ t ≥ 0, u t ∈ nonnegOrthant4) :
    Filter.limsup (fun t ↦ u t 0 + u t 1) atTop ≤ K :=
  limsup_le_of_forall_add_nonneg
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ add_nonneg
      (mem_nonnegOrthant4_iff.mp (hnn t ht) 0) (mem_nonnegOrthant4_iff.mp (hnn t ht) 1))
    fun _ hε ↦ eventually_add_le_K_of_viroField hlam hK hbetaY hgamma hu hnn hε

theorem limsup_v_le_of_viroField
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV)
    {u : ℝ → Fin 4 → ℝ} {u₀ : Fin 4 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ u₀ u) (hnn : ∀ t ≥ 0, u t ∈ nonnegOrthant4) :
    Filter.limsup (fun t ↦ u t 2) atTop ≤ b * gamma * K / delta :=
  limsup_le_of_forall_add_nonneg
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ mem_nonnegOrthant4_iff.mp (hnn t ht) 2)
    fun _ hε ↦ eventually_v_le_of_viroField hlam hK hbeta hbetaY hgamma hb hdelta hbetaV hu hnn hε

theorem limsup_z_le_of_viroField
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ} (heps : eps = 0 ∨ eps = 1)
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 ≤ beta) (hrho : 0 < rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hb : 0 ≤ b) (hdelta : 0 < delta) (hbetaV : 0 ≤ betaV) (hc : 0 < c)
    {u : ℝ → Fin 4 → ℝ} {u₀ : Fin 4 → ℝ}
    (hu : ODE.IsGlobalForwardODESol (viroField lam K beta rho betaY gamma b delta betaV c eps)
      univ u₀ u) (hnn : ∀ t ≥ 0, u t ∈ nonnegOrthant4) :
    Filter.limsup (fun t ↦ u t 3) atTop ≤ viroZeta beta rho betaY gamma b delta K c eps :=
  limsup_le_of_forall_add_nonneg
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ mem_nonnegOrthant4_iff.mp (hnn t ht) 3)
    fun _ hε ↦ (eventually_le_viroBounds_of_globalForwardODESol heps hlam hK hbeta hrho hbetaY
      hgamma hb hdelta hbetaV hc hu hnn hε).mono fun _ h ↦ h.2.2

/-! ### 3. Boundary Equilibria (`Viro_teo_413`, `bd.tex:4-21`) -/

theorem viroField_viroE0 (lam K beta rho betaY gamma b delta betaV c : ℝ) (eps : ℕ) :
    viroField lam K beta rho betaY gamma b delta betaV c eps viroE0 = 0 := by
  ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> simp

theorem viroField_viroEK {lam K beta rho betaY gamma b delta betaV c : ℝ} (eps : ℕ)
    (hK : K ≠ 0) :
    viroField lam K beta rho betaY gamma b delta betaV c eps (viroEK K) = 0 := by
  ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> simp [div_self hK]

theorem viroField_viroEStar {lam K beta rho betaY gamma b delta betaV c : ℝ} (eps : ℕ)
    (hK : K ≠ 0) (hbeta : beta ≠ 0) (hb1 : b - 1 ≠ 0)
    (hden : K * beta * gamma * (b - 1) + lam * delta ≠ 0) :
    viroField lam K beta rho betaY gamma b delta betaV c eps
      (viroEStar lam K beta gamma b delta) = 0 := by
  ext i
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · simp only [viroField_apply_zero, viroEStar_apply_zero, viroEStar_apply_one,
      viroEStar_apply_two, Pi.zero_apply]
    set D : ℝ := K * beta * gamma * (b - 1) + lam * delta
    have hD : D ≠ 0 := hden
    field_simp [hK, hbeta, hb1, hD]
    dsimp only [D]; ring
  · simp only [viroField_apply_one, viroEStar_apply_zero, viroEStar_apply_one,
      viroEStar_apply_two, viroEStar_apply_three, Pi.zero_apply]
    field_simp [hbeta, hb1, hden]; ring
  · simp only [viroField_apply_two, viroEStar_apply_zero, viroEStar_apply_one,
      viroEStar_apply_two, viroEStar_apply_three, Pi.zero_apply]
    field_simp [hbeta, hb1, hden]; ring
  · simp

theorem viroField_viroEN_zero {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hrho : rho ≠ 0) (hbetaY : betaY ≠ 0) (hden : gamma * betaV - delta * betaY ≠ 0) :
    viroField lam K beta rho betaY gamma b delta betaV c 0
      (viroEN rho betaY gamma b delta betaV c 0) = 0 := by
  have hden' : gamma * betaV - betaY * delta ≠ 0 := fun h ↦ hden (by linear_combination h)
  ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [viroField_apply_zero, viroField_apply_one, viroField_apply_two,
      viroField_apply_three, viroEN_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply, pow_zero, mul_one]
  · simp
  · field_simp [hrho, hbetaY, hden, hden']; ring
  · field_simp [hrho, hbetaY, hden, hden']; ring
  · field_simp [hrho, hbetaY]; ring

theorem viroField_viroEN_one {lam K beta rho betaY gamma b delta betaV c : ℝ}
    (hrho : rho ≠ 0) (hbetaY : betaY ≠ 0) (hden : gamma * betaV - delta * betaY ≠ 0) :
    viroField lam K beta rho betaY gamma b delta betaV c 1
      (viroEN rho betaY gamma b delta betaV c 1) = 0 := by
  have hden' : gamma * betaV - betaY * delta ≠ 0 := fun h ↦ hden (by linear_combination h)
  ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
    simp only [viroField_apply_zero, viroField_apply_one, viroField_apply_two,
      viroField_apply_three, viroEN_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.zero_apply, pow_one]
  · simp
  · field_simp [hrho, hbetaY, hden, hden']; ring
  · field_simp [hrho, hbetaY, hden, hden']; ring
  · field_simp [hrho, hbetaY]; ring

/-- Characterization of all equilibria with `x = 0 ∨ z = 0` (`Viro_teo_413`, `bd.tex:4-21`). -/
theorem viroField_eq_zero_of_zero_or_three
    {lam K beta rho betaY gamma b delta betaV c : ℝ} {eps : ℕ} (heps : eps = 0 ∨ eps = 1)
    (hlam : lam ≠ 0) (hK : K ≠ 0) (hbeta : beta ≠ 0) (hrho : rho ≠ 0) (hbetaY : betaY ≠ 0)
    (hgamma : gamma ≠ 0) (hb : b ≠ 1) (hdelta : delta ≠ 0) (hc : c ≠ 0)
    (hden : gamma * betaV - delta * betaY ≠ 0)
    (hdenStar : K * beta * gamma * (b - 1) + lam * delta ≠ 0) {u : Fin 4 → ℝ}
    (hf : viroField lam K beta rho betaY gamma b delta betaV c eps u = 0)
    (hxz : u 0 = 0 ∨ u 3 = 0) :
    u = viroE0 ∨ u = viroEK K ∨ u = viroEStar lam K beta gamma b delta ∨
      u = viroEN rho betaY gamma b delta betaV c eps := by
  have h0 : lam * u 0 * (1 - (u 0 + u 1) / K) - beta * u 0 * u 2 = 0 := by
    simpa only [viroField_apply_zero, Pi.zero_apply] using congrFun hf 0
  have h1 : beta * u 0 * u 2 - gamma * u 1 - betaY * u 1 * u 3 = 0 := by
    simpa only [viroField_apply_one, Pi.zero_apply] using congrFun hf 1
  have h2 : b * gamma * u 1 - beta * u 0 * u 2 - delta * u 2 - betaV * u 2 * u 3 = 0 := by
    simpa only [viroField_apply_two, Pi.zero_apply] using congrFun hf 2
  have h3 : u 3 * (rho * betaY * u 1 - c * u 3 ^ eps) = 0 := by
    simpa only [viroField_apply_three, Pi.zero_apply] using congrFun hf 3
  have hb1 : b - 1 ≠ 0 := sub_ne_zero.mpr hb
  by_cases hz : u 3 = 0
  · rw [hz, mul_zero, sub_zero] at h1 h2
    by_cases hx : u 0 = 0
    · rw [hx, mul_zero, zero_mul, zero_sub, neg_eq_zero] at h1
      have hy : u 1 = 0 := (mul_eq_zero.mp h1).resolve_left hgamma
      simp only [hx, hy, mul_zero, zero_mul, sub_zero, zero_sub, neg_eq_zero] at h2
      have hv : u 2 = 0 := (mul_eq_zero.mp h2).resolve_left hdelta
      left; ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> simp [hx, hy, hv, hz]
    · by_cases hv : u 2 = 0
      · rw [hv, mul_zero, zero_sub, neg_eq_zero] at h1
        have hy : u 1 = 0 := (mul_eq_zero.mp h1).resolve_left hgamma
        rw [hv, mul_zero, sub_zero, hy, add_zero] at h0
        have hfac : 1 - u 0 / K = 0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hlam hx)
        have hxu : u 0 = K := by field_simp [hK] at hfac; linarith
        right; left; ext i
        rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;> simp [hxu, hy, hv, hz]
      · have hsub : beta * u 0 * u 2 = gamma * u 1 := by linarith
        rw [show b * gamma * u 1 = b * (gamma * u 1) by ring, ← hsub] at h2; rw [hsub] at h2
        have hdv : u 2 * delta = (b - 1) * gamma * u 1 := by linear_combination -h2
        have hy_ne : u 1 ≠ 0 := fun hy0 ↦ by
          rw [hy0, mul_zero] at hsub; exact absurd hsub (mul_ne_zero (mul_ne_zero hbeta hx) hv)
        have hmul : beta * u 0 * (u 2 * delta) = delta * (gamma * u 1) := by
          linear_combination delta * hsub
        rw [hdv] at hmul
        have hxb : beta * u 0 * (b - 1) - delta = 0 := (mul_eq_zero.mp
          (by linarith : (beta * u 0 * (b - 1) - delta) * (gamma * u 1) = 0)).resolve_right
            (mul_ne_zero hgamma hy_ne)
        have hxstar : u 0 = delta / (beta * (b - 1)) := by
          rw [eq_div_iff (mul_ne_zero hbeta hb1)]; linarith
        have hvstar : u 2 = gamma * (b - 1) / delta * u 1 := by
          rw [show gamma * (b - 1) / delta * u 1 = (gamma * (b - 1) * u 1) / delta by ring,
            eq_div_iff hdelta]; linarith
        have hystar : u 1 = viroEStar lam K beta gamma b delta 1 := by
          simp only [viroEStar_apply_one]; rw [eq_div_iff hdenStar]; rw [hxstar, hvstar] at h0
          field_simp [hK, hbeta, hb1, hdelta] at h0 ⊢; linarith
        have hv2 : u 2 = viroEStar lam K beta gamma b delta 2 := by
          rw [hvstar, hystar]; simp only [viroEStar_apply_one, viroEStar_apply_two]
          field_simp [hbeta, hb1, hdelta, hdenStar]
        right; right; left; ext i
        rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
          simp [hxstar, hystar, hv2, hz]
  · have hx : u 0 = 0 := hxz.resolve_right hz
    rw [hx, mul_zero, zero_mul, zero_sub] at h1; rw [hx, mul_zero, zero_mul, sub_zero] at h2
    have h1' : u 1 * (gamma + betaY * u 3) = 0 := by linarith
    have h3' : rho * betaY * u 1 - c * u 3 ^ eps = 0 := (mul_eq_zero.mp h3).resolve_left hz
    right; right; right
    rcases heps with rfl | rfl
    · rw [pow_zero, mul_one] at h3'
      have hy : u 1 = c / (rho * betaY) := by rw [eq_div_iff (mul_ne_zero hrho hbetaY)]; linarith
      have hy_ne : u 1 ≠ 0 := by rw [hy]; exact div_ne_zero hc (mul_ne_zero hrho hbetaY)
      have hz_eq : u 3 = -gamma / betaY := by
        have := (mul_eq_zero.mp h1').resolve_left hy_ne; rw [eq_div_iff hbetaY]; linarith
      have hv_eq : u 2 = -(c / (rho * betaY)) * (b * gamma * betaY) /
          (gamma * betaV - delta * betaY) := by
        rw [eq_div_iff hden]; rw [hy, hz_eq] at h2; field_simp [hrho, hbetaY] at h2 ⊢; linarith
      ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        simp [viroEN_zero, hx, hy, hv_eq, hz_eq]
    · rw [pow_one] at h3'
      have hy_ne : u 1 ≠ 0 := fun hy0 ↦ by
        rw [hy0, mul_zero, zero_sub, neg_eq_zero] at h3'
        exact absurd ((mul_eq_zero.mp h3').resolve_left hc) hz
      have hz_eq : u 3 = -gamma / betaY := by
        have := (mul_eq_zero.mp h1').resolve_left hy_ne; rw [eq_div_iff hbetaY]; linarith
      have hy : u 1 = -(c / (rho * betaY)) * (gamma / betaY) := by
        rw [hz_eq] at h3'; field_simp [hrho, hbetaY] at h3' ⊢; linarith
      have hv_eq : u 2 = (c / (rho * betaY)) * (gamma ^ 2 * b) /
          (gamma * betaV - delta * betaY) := by
        rw [eq_div_iff hden]; rw [hy, hz_eq] at h2; field_simp [hrho, hbetaY] at h2 ⊢; linarith
      ext i; rcases fin4_eq_cases i with rfl | rfl | rfl | rfl <;>
        simp [viroEN_one, hx, hy, hv_eq, hz_eq]

theorem viroEN_mem_not_nonnegOrthant4 {rho betaY gamma b delta betaV c : ℝ} (eps : ℕ)
    (hgamma : 0 < gamma) (hbetaY : 0 < betaY) :
    viroEN rho betaY gamma b delta betaV c eps ∉ nonnegOrthant4 := fun hmem ↦ by
  have h3 : 0 ≤ viroEN rho betaY gamma b delta betaV c eps 3 := mem_nonnegOrthant4_iff.mp hmem 3
  have hval : viroEN rho betaY gamma b delta betaV c eps 3 = -gamma / betaY := by
    rw [viroEN_def]; split_ifs <;> simp
  linarith [hval ▸ h3, div_neg_of_neg_of_pos (neg_lt_zero.mpr hgamma) hbetaY]

theorem viroEStar_pos_bounds {lam K beta gamma b delta : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    let e := viroEStar lam K beta gamma b delta
    1 < b ∧ 0 < e 0 ∧ e 0 < K ∧ 0 < e 1 ∧ 0 < e 2 ∧
      e 0 + e 1 < K ∧ e 2 < b * gamma * K / delta := by
  have hbCrit := (one_lt_basicReprNumber_iff hK hbeta hdelta).mp hR0
  have hb1 : 1 < b := (one_lt_bCrit hK hbeta hdelta).trans hbCrit
  have hbm1 : 0 < b - 1 := sub_pos.mpr hb1
  have hKB : delta < K * beta * (b - 1) := by
    have : delta / (beta * K) < b - 1 := by rw [bCrit_def] at hbCrit; linarith
    calc delta = (beta * K) * (delta / (beta * K)) := by field_simp [hbeta.ne', hK.ne']
      _ < (beta * K) * (b - 1) := mul_lt_mul_of_pos_left this (by positivity)
      _ = K * beta * (b - 1) := by ring
  have hx_pos : 0 < viroEStar lam K beta gamma b delta 0 := by
    simp only [viroEStar_apply_zero]; positivity
  have hx_lt : viroEStar lam K beta gamma b delta 0 < K := by
    simp only [viroEStar_apply_zero]; rw [div_lt_iff₀ (by positivity)]; linarith
  have hy_pos : 0 < viroEStar lam K beta gamma b delta 1 := by
    simp only [viroEStar_apply_one]; exact div_pos (by positivity) (by positivity)
  have hv_pos : 0 < viroEStar lam K beta gamma b delta 2 := by
    simp only [viroEStar_apply_two]; exact div_pos (by positivity) (by positivity)
  have heq := viroField_viroEStar (lam := lam) (K := K) (beta := beta) (rho := 1) (betaY := 1)
    (gamma := gamma) (b := b) (delta := delta) (betaV := 0) (c := 1) 0 hK.ne' hbeta.ne' hbm1.ne'
    (by positivity)
  have hbv_pos : 0 < beta * viroEStar lam K beta gamma b delta 0 *
      viroEStar lam K beta gamma b delta 2 := by positivity
  have hxy_lt : viroEStar lam K beta gamma b delta 0 +
      viroEStar lam K beta gamma b delta 1 < K := by
    have h0 := congrFun heq 0; simp only [viroField_apply_zero, Pi.zero_apply] at h0
    have h2 : 0 < lam * viroEStar lam K beta gamma b delta 0 *
        (1 - (viroEStar lam K beta gamma b delta 0 +
          viroEStar lam K beta gamma b delta 1) / K) := by linarith
    have h2' := pos_of_mul_pos_right h2 (by positivity)
    rwa [sub_pos, div_lt_one hK] at h2'
  have hv_lt : viroEStar lam K beta gamma b delta 2 < b * gamma * K / delta := by
    have h2 := congrFun heq 2
    simp only [viroField_apply_two, viroEStar_apply_three, mul_zero, sub_zero,
      Pi.zero_apply] at h2
    have hbg := mul_lt_mul_of_pos_left (by linarith : viroEStar lam K beta gamma b delta 1 < K)
      (by positivity : 0 < b * gamma)
    rw [lt_div_iff₀ hdelta]; linarith
  exact ⟨hb1, hx_pos, hx_lt, hy_pos, hv_pos, hxy_lt, hv_lt⟩

theorem viroEStar_y_lt_B {lam K beta gamma b delta c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hc : 0 < c) (hR0 : 1 < basicReprNumber K beta b delta) :
    viroEStar lam K beta gamma b delta 1 < beta * b * gamma * K ^ 2 / (delta * min gamma c) := by
  obtain ⟨hb1, hx_pos, hx_lt, hy_pos, hv_pos, _, hv_lt⟩ :=
    viroEStar_pos_bounds hlam hK hbeta hgamma hdelta hR0
  have hσ : 0 < min gamma c := lt_min hgamma hc
  have h2 := congrFun (viroField_viroEStar (lam := lam) (K := K) (beta := beta) (rho := 1)
    (betaY := 1) (gamma := gamma) (b := b) (delta := delta) (betaV := 0) (c := 1) 0
    hK.ne' hbeta.ne' (sub_pos.mpr hb1).ne' (by positivity)) 1
  simp only [viroField_apply_one, viroEStar_apply_three, mul_zero, sub_zero, Pi.zero_apply] at h2
  have h1 : gamma * viroEStar lam K beta gamma b delta 1 <
      beta * K * (b * gamma * K / delta) := by
    have hlt := mul_lt_mul'' (mul_lt_mul_of_pos_right hx_lt hbeta) hv_lt (by positivity) hv_pos.le
    linarith
  rw [lt_div_iff₀ (by positivity)]
  calc viroEStar lam K beta gamma b delta 1 * (delta * min gamma c)
      = delta * (min gamma c * viroEStar lam K beta gamma b delta 1) := by ring
    _ ≤ delta * (gamma * viroEStar lam K beta gamma b delta 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left gamma c) hy_pos.le)
          hdelta.le
    _ < delta * (beta * K * (b * gamma * K / delta)) := mul_lt_mul_of_pos_left h1 hdelta
    _ = beta * b * gamma * K ^ 2 := by field_simp [hdelta.ne']

theorem viroEStar_mem_viroDomain_one {lam K beta rho betaY gamma b delta c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hrho : 0 ≤ rho) (hbetaY : 0 ≤ betaY)
    (hgamma : 0 < gamma) (hdelta : 0 < delta) (hc : 0 < c)
    (hR0 : 1 < basicReprNumber K beta b delta) :
    viroEStar lam K beta gamma b delta ∈ viroDomain beta rho betaY gamma b delta K c 1 := by
  obtain ⟨_, hx_pos, _, hy_pos, hv_pos, hxy_lt, hv_lt⟩ :=
    viroEStar_pos_bounds hlam hK hbeta hgamma hdelta hR0
  refine mem_viroDomain_iff.mpr ⟨fun i ↦ ?_, hxy_lt.le, hv_lt.le,
    by rw [viroEStar_apply_three, viroZeta_one]; positivity⟩
  rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
  · exact hx_pos.le
  · exact hy_pos.le
  · exact hv_pos.le
  · simp

theorem viroEStar_mem_viroDomain0Repaired {lam K beta rho gamma b delta c : ℝ}
    (hlam : 0 < lam) (hK : 0 < K) (hbeta : 0 < beta) (hgamma : 0 < gamma) (hdelta : 0 < delta)
    (hc : 0 < c) (hR0 : 1 < basicReprNumber K beta b delta) :
    viroEStar lam K beta gamma b delta ∈ viroDomain0Repaired beta rho gamma b delta K c := by
  obtain ⟨_, hx_pos, _, hy_pos, hv_pos, hxy_lt, hv_lt⟩ :=
    viroEStar_pos_bounds hlam hK hbeta hgamma hdelta hR0
  refine mem_viroDomain0Repaired_iff.mpr ⟨fun i ↦ ?_, hxy_lt.le, hv_lt.le, ?_⟩
  · rcases fin4_eq_cases i with rfl | rfl | rfl | rfl
    · exact hx_pos.le
    · exact hy_pos.le
    · exact hv_pos.le
    · simp
  · rw [viroEStar_apply_three, zero_div, add_zero]
    exact (viroEStar_y_lt_B hlam hK hbeta hgamma hdelta hc hR0).le


end Papers.arxiv_2210_00401
