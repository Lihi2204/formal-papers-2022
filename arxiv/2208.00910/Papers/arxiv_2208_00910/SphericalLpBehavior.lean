module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00910.SphericalFunctions
public import Papers.arxiv_2208_00910.GeneralizedHittingAsymptotics
public import Papers.arxiv_2208_00910.RadialWalk
public import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# $\ell^p$-Behavior of Spherical Functions on Semi-Homogeneous Trees

Formalization of Sections 7.2–7.3 of Casadio Tarabusi and Picardello (`arXiv:2208.00910v2`) under
standard Lean axioms:

- Continuity of `γ ↦ sphericalFunc h γ v` at `γ = 0` for all `v` (`tendsto_sphericalFunc_zero`).
- Non-vanishing of `spherKappaTilde qPlus qMinus γ true` (`spherKappaTilde_true_ne_zero`).
- Non-square-integrability for `γ ≠ 0` (`sphericalFunc_not_memℓp_two_of_ne_zero`) and exact
  `ℓ^2` and `∃ p < 2, ℓ^p` equivalences (`memℓp_two_sphericalFunc_iff`,
  `exists_lt_two_memℓp_sphericalFunc_iff`).
- Exact `ℓ^p` criteria for `2 < p < ∞` (`memℓp_sphericalFunc_iff_of_two_lt`,
  `memℓp_sphericalFunc_iff_holderConjugate`, `memℓp_sphericalFunc_iff_holderConjugate_Ioo`),
  `⋂_{p > 2} ℓ^p` (`forall_two_lt_memℓp_sphericalFunc_iff`), and `ℓ^∞`
  (`memℓp_top_sphericalFunc_iff`, `memℓp_top_sphericalFunc_iff_Icc`).

Source correspondence: `ArxiV-Semihomogeneous_spectra_2022-12-18.tex` (`arXiv:2208.00910v2`,
Sections 7.2–7.3, `theo:the_Lp_behavior_of_the_zero-spherical_function`,
`theo:boundedness_of_F+(gamma)F-(gamma)`).
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph Filter
open scoped ENNReal Topology

private lemma natPos_cast_ne_zero {n : ℕ} (hn : 0 < n) : (n : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr hn.ne'

private lemma natSucc_cast_ne_zero (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

private lemma qmean_ne_zero_c {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'

private lemma qmean_sq_c (qPlus qMinus : ℕ) :
    (qmean qPlus qMinus : ℂ) ^ 2 = (qPlus : ℂ) * (qMinus : ℂ) := by
  exact_mod_cast qmean_sq qPlus qMinus

private lemma one_lt_qmean {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    1 < qmean qPlus qMinus := by
  rw [qmean_def, Real.lt_sqrt zero_le_one, one_pow]
  exact_mod_cast lt_of_lt_of_le hp (Nat.le_mul_of_pos_right qPlus (zero_lt_one.trans hm))

private lemma sqrt_div_eq_qmean_div {qPlus qMinus : ℕ} (hp : 0 < qPlus) :
    (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ) = (qmean qPlus qMinus : ℂ) / (qPlus : ℂ) := by
  have hreal : Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) * (qPlus : ℝ) = qmean qPlus qMinus := by
    have hsp : 0 < Real.sqrt (qPlus : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
    rw [Real.sqrt_div (Nat.cast_nonneg _), div_mul_eq_mul_div, div_eq_iff hsp.ne', qmean_def,
      Real.sqrt_mul (Nat.cast_nonneg _)]
    calc Real.sqrt (qMinus : ℝ) * (qPlus : ℝ)
        = Real.sqrt (qMinus : ℝ) * (Real.sqrt (qPlus : ℝ) * Real.sqrt (qPlus : ℝ)) := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
      _ = Real.sqrt (qPlus : ℝ) * Real.sqrt (qMinus : ℝ) * Real.sqrt (qPlus : ℝ) := by ring
  exact (eq_div_iff (natPos_cast_ne_zero hp)).mpr (by exact_mod_cast hreal)

/-! ### $\ell^p$-Behavior of Spherical Functions (Sections 7.2–7.3) -/

section LpBehavior

/-- Continuity of $\gamma \mapsto \phi(v, o \mid \gamma)$ at $\gamma = 0$ for every vertex
$v \in V$ (including $v \in V_-$ when $q_+ < q_-$, repairing `arXiv:2208.00910v2`,
Theorem `theo:the_Lp_behavior_of_the_zero-spherical_function`). -/
theorem tendsto_sphericalFunc_zero {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    Tendsto (fun γ ↦ sphericalFunc h γ v) (𝓝 0) (𝓝 (sphericalFunc h 0 v)) :=
  (continuous_sphericalFunc h v).continuousAt.tendsto

/-- Non-vanishing of $\widetilde{\kappa}(\gamma, +1)$ whenever $1 < q_+$, $1 < q_-$,
$\gamma \neq 0$, and $\mathfrak{B}(\gamma)^2 \neq 1$. -/
theorem spherKappaTilde_true_ne_zero {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) (hB : hitProdB qPlus qMinus γ ^ 2 ≠ 1) :
    spherKappaTilde qPlus qMinus γ true ≠ 0 := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hmul := hitProdB_mul_tilde hp0 hm0 γ
  have hB0 : hitProdB qPlus qMinus γ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hBsq_ne : hitProdBTilde qPlus qMinus γ ^ 2 - 1 ≠ 0 := fun h0 ↦ hB <| by
    calc hitProdB qPlus qMinus γ ^ 2
        = (hitProdB qPlus qMinus γ * hitProdBTilde qPlus qMinus γ) ^ 2 -
            hitProdB qPlus qMinus γ ^ 2 * (hitProdBTilde qPlus qMinus γ ^ 2 - 1) := by ring
      _ = 1 := by rw [hmul, h0]; ring
  have hne_inv : hitProdBTilde qPlus qMinus γ ≠ ((qmean qPlus qMinus : ℂ))⁻¹ := fun heq ↦ by
    have h1 : 1 ≤ ‖hitProdBTilde qPlus qMinus γ‖ := by
      have hn : ‖hitProdB qPlus qMinus γ‖ * ‖hitProdBTilde qPlus qMinus γ‖ = 1 := by
        rw [← norm_mul, hmul, norm_one]
      have hb_le := norm_hitProdB_le_one hp0 hm0 γ; have hb_pos := norm_pos_iff.mpr hB0; nlinarith
    have hlt : ‖((qmean qPlus qMinus : ℂ))⁻¹‖ < 1 := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (qmean_nonneg _ _)]
      exact inv_lt_one_of_one_lt₀ (one_lt_qmean hp hm)
    rw [heq] at h1; linarith
  have hne_rt : hitProdBTilde qPlus qMinus γ +
      (Real.sqrt ((qMinus : ℝ) / (qPlus : ℝ)) : ℂ) ≠ 0 := fun heq ↦ by
    rw [sqrt_div_eq_qmean_div hp0] at heq
    have hBt_eq : hitProdBTilde qPlus qMinus γ = -(qmean qPlus qMinus : ℂ) / (qPlus : ℂ) := by
      linear_combination heq
    have hB_eq : hitProdB qPlus qMinus γ = -(qPlus : ℂ) / (qmean qPlus qMinus : ℂ) := by
      rw [hBt_eq] at hmul; field_simp [qmean_ne_zero_c hp0 hm0, natPos_cast_ne_zero hp0] at hmul ⊢
      linear_combination -hmul
    have hsum := hitProdB_add_tilde qPlus qMinus γ; rw [hB_eq, hBt_eq, deltaParam_sq_eq] at hsum
    field_simp [qmean_ne_zero_c hp0 hm0, natPos_cast_ne_zero hp0] at hsum
    have hΓ : (qPlus : ℂ) * gammaSqParam qPlus qMinus γ = 0 := by
      linear_combination -hsum - qmean_sq_c qPlus qMinus
    have hΓ0 := (mul_eq_zero.mp hΓ).resolve_left (natPos_cast_ne_zero hp0)
    rw [gammaSqParam_def] at hΓ0
    exact hγ (sq_eq_zero_iff.mp ((mul_eq_zero.mp hΓ0).resolve_left
      (mul_ne_zero (natSucc_cast_ne_zero qPlus) (natSucc_cast_ne_zero qMinus))))
  rw [spherKappaTilde_def]; dsimp only; simp only [↓reduceIte]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (one_div_ne_zero (mul_ne_zero (natSucc_cast_ne_zero qPlus) hBsq_ne))
    (sub_ne_zero.mpr hne_inv)) hne_rt) (natPos_cast_ne_zero hp0)

private lemma summable_rpow_sphericalFunc_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 ≤ qPlus)
    (_hm : 1 ≤ qMinus) (γ : ℂ) {r : ℝ} (_hr : 0 < r) :
    Summable (fun v : V ↦ ‖sphericalFunc h γ v‖ ^ r) ↔
      Summable (fun m : ℕ ↦ (qmean qPlus qMinus ^ 2) ^ m *
          ‖radialCoeff qPlus qMinus γ (2 * m)‖ ^ r) ∧
        Summable (fun m : ℕ ↦ (qmean qPlus qMinus ^ 2) ^ m *
          ‖radialCoeff qPlus qMinus γ (2 * m + 1)‖ ^ r) := by
  let a : V → ℝ := fun v ↦ ‖sphericalFunc h γ v‖ ^ r
  have ha_nn : ∀ v, 0 ≤ a v := fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r
  let e := Equiv.sigmaFiberEquiv (G.dist o)
  have hfib : ∀ n : ℕ, Summable (fun x : {v : V // G.dist o v = n} ↦ a x.1) ∧
      (∑' x : {v : V // G.dist o v = n}, a x.1) = ∑ v ∈ h.isTree.levelFinset o n, a v :=
    fun n ↦ by
      let en : {v : V // G.dist o v = n} ≃ {v : V // v ∈ h.isTree.levelFinset o n} :=
        Equiv.subtypeEquivRight fun _ ↦ h.isTree.mem_levelFinset_iff.symm
      have hc : (fun x : {v : V // G.dist o v = n} ↦ a x.1) =
          (fun y : {v : V // v ∈ h.isTree.levelFinset o n} ↦ a y.1) ∘ en := rfl
      exact ⟨by rw [hc, en.summable_iff]; exact (hasSum_fintype _).summable,
        (en.tsum_eq (fun y : {v : V // v ∈ h.isTree.levelFinset o n} ↦ a y.1)).trans
          (by rw [tsum_fintype, Finset.sum_coe_sort])⟩
  let b : ℕ → ℝ := fun n ↦
    ((h.isTree.levelFinset o n).card : ℝ) * ‖radialCoeff qPlus qMinus γ n‖ ^ r
  have hsum_eq : ∀ n : ℕ, (∑ v ∈ h.isTree.levelFinset o n, a v) = b n := fun n ↦ by
    have ht : ∀ v ∈ h.isTree.levelFinset o n, a v = ‖radialCoeff qPlus qMinus γ n‖ ^ r :=
      fun v hv ↦ by simp [a, sphericalFunc_def, h.isTree.mem_levelFinset_iff.mp hv]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
  have hab : Summable a ↔ Summable b := by
    rw [← e.summable_iff]; change Summable (fun p ↦ a (e p)) ↔ Summable b
    rw [summable_sigma_of_nonneg fun p ↦ ha_nn (e p)]
    have he1 : ∀ n (y : {v : V // G.dist o v = n}), a (e ⟨n, y⟩) = a y.1 := fun _ _ ↦ rfl
    simp_rw [he1, (hfib _).1, (hfib _).2, hsum_eq, forall_const, true_and]
  have he_inj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun _ _ h ↦ by dsimp at h; omega
  have ho_inj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun _ _ h ↦ by dsimp at h; omega
  have hab_eo : Summable b ↔ Summable (fun m ↦ b (2 * m)) ∧ Summable (fun m ↦ b (2 * m + 1)) := by
    refine ⟨fun hb ↦ ⟨hb.comp_injective he_inj, hb.comp_injective ho_inj⟩, fun ⟨he, ho⟩ ↦ ?_⟩
    have hb1 : Summable (fun n ↦ if Even n then b n else 0) :=
      (he_inj.summable_iff (f := fun n ↦ if Even n then b n else 0) fun n hn ↦
        ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ absurd ⟨k, by dsimp at hk ⊢; omega⟩ hn).mp
        (by convert he using 1; ext m; exact ite_eq_left (even_two_mul m))
    have hb2 : Summable (fun n ↦ if Odd n then b n else 0) :=
      (ho_inj.summable_iff (f := fun n ↦ if Odd n then b n else 0) fun n hn ↦
        ite_eq_right_iff.mpr fun ⟨k, hk⟩ ↦ absurd ⟨k, hk.symm⟩ hn).mp
        (by convert ho using 1; ext m; exact ite_eq_left ⟨m, rfl⟩)
    have hfn : b = (fun n ↦ if Even n then b n else 0) + (fun n ↦ if Odd n then b n else 0) :=
      funext fun n ↦ by
        rcases Nat.even_or_odd n with hn | hn
        · simp only [Pi.add_apply, ite_eq_left hn,
            ite_eq_right (Nat.not_odd_iff_even.mpr hn), add_zero]
        · simp only [Pi.add_apply, ite_eq_right (Nat.not_even_iff_odd.mpr hn),
            ite_eq_left hn, zero_add]
    rw [hfn]; exact hb1.add hb2
  have hp_pos : (0 : ℝ) < qPlus := by exact_mod_cast hp
  have he_iff : Summable (fun m ↦ b (2 * m)) ↔ Summable
      (fun m ↦ (qmean qPlus qMinus ^ 2) ^ m * ‖radialCoeff qPlus qMinus γ (2 * m)‖ ^ r) := by
    rw [← summable_nat_add_iff 1, ← summable_nat_add_iff (f := fun m ↦
      (qmean qPlus qMinus ^ 2) ^ m * ‖radialCoeff qPlus qMinus γ (2 * m)‖ ^ r) 1]
    have hb_succ : (fun k ↦ b (2 * (k + 1))) = fun k ↦ (((qPlus : ℝ) + 1) / (qPlus : ℝ)) *
        ((qmean qPlus qMinus ^ 2) ^ (k + 1) * ‖radialCoeff qPlus qMinus γ (2 * (k + 1))‖ ^ r) :=
      funext fun k ↦ by
        simp only [b, h.card_levelFinset_two_mul_succ k]; push_cast
        rw [qmean_sq, pow_succ]; field_simp [hp_pos.ne']
    rw [hb_succ, summable_mul_left_iff (by positivity)]
  have ho_iff : Summable (fun m ↦ b (2 * m + 1)) ↔
      Summable (fun m ↦ (qmean qPlus qMinus ^ 2) ^ m *
        ‖radialCoeff qPlus qMinus γ (2 * m + 1)‖ ^ r) := by
    have hb_odd : (fun m ↦ b (2 * m + 1)) = fun m ↦ ((qPlus : ℝ) + 1) *
        ((qmean qPlus qMinus ^ 2) ^ m * ‖radialCoeff qPlus qMinus γ (2 * m + 1)‖ ^ r) :=
      funext fun m ↦ by
        simp only [b, h.card_levelFinset_two_mul_add_one m]; push_cast; rw [qmean_sq]; ring
    rw [hb_odd, summable_mul_left_iff (by positivity)]
  rw [hab, hab_eo, he_iff, ho_iff]

private lemma summable_rpow_mul_geom_lt_one {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    {r : ℝ} (_hr : 0 ≤ r) : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ r * ρ ^ m) := by
  rcases eq_or_lt_of_le hρ₀ with rfl | hρ_pos
  · rw [← summable_nat_add_iff 1]; simp [zero_pow (Nat.succ_ne_zero _)]
  have hle : ∀ m : ℕ, ((m : ℝ) + 1) ^ r * ρ ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ Nat.ceil r * ρ ^ m :=
    fun m ↦ by
      gcongr; rw [Nat.cast_add, Nat.cast_one, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le
        (by linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]) (Nat.le_ceil r)
  have hs := summable_pow_mul_geometric_of_norm_lt_one (Nat.ceil r)
    (by rw [Real.norm_of_nonneg hρ₀]; exact hρ₁)
  have hs1 := (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ Nat.ceil r * ρ ^ n) 1).mpr hs
  have heq : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ Nat.ceil r * ρ ^ m) =
      fun m ↦ ρ⁻¹ * (((m + 1 : ℕ) : ℝ) ^ Nat.ceil r * ρ ^ (m + 1)) :=
    funext fun m ↦ by rw [pow_succ]; field_simp [hρ_pos.ne']
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle (heq ▸ hs1.mul_left ρ⁻¹)

private lemma rpow_add_le_two_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  calc (a + b) ^ r ≤ (2 * max a b) ^ r :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hr
    _ = (2 : ℝ) ^ r * (max a b) ^ r := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
        gcongr; rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]

private lemma norm_hitProdBTilde_eq_inv {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    (γ : ℂ) : ‖hitProdBTilde qPlus qMinus γ‖ = ‖hitProdB qPlus qMinus γ‖⁻¹ := by
  have := congrArg norm (hitProdB_mul_tilde hp hm γ)
  rw [norm_mul, norm_one] at this; exact eq_inv_of_mul_eq_one_right this

private lemma pow_scaled_inv_hitProdB_eq {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) (hB : hitProdB qPlus qMinus γ ^ 2 ≠ 1) {s : ℝ} (hs : 0 < s) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ m : ℕ,
      ‖c‖ * (s / ‖hitProdB qPlus qMinus γ‖) ^ (m + 1) =
        ‖((s * qmean qPlus qMinus : ℝ) : ℂ) ^ (m + 1) * radialCoeff qPlus qMinus γ (2 * (m + 1)) -
          (s : ℂ) * hitProdB qPlus qMinus γ *
            (((s * qmean qPlus qMinus : ℝ) : ℂ) ^ m * radialCoeff qPlus qMinus γ (2 * m))‖ := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hqm0 := qmean_ne_zero_c hp0 hm0; have hmul := hitProdB_mul_tilde hp0 hm0 γ
  have hB0 : hitProdB qPlus qMinus γ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hBt : hitProdBTilde qPlus qMinus γ = (hitProdB qPlus qMinus γ)⁻¹ :=
    (inv_eq_of_mul_eq_one_right hmul).symm
  refine ⟨spherKappaTilde qPlus qMinus γ true * (1 - hitProdB qPlus qMinus γ ^ 2),
    mul_ne_zero (spherKappaTilde_true_ne_zero hp hm hγ hB) (sub_ne_zero.mpr (Ne.symm hB)),
    fun m ↦ ?_⟩
  have hsc : ∀ k : ℕ, ∀ a b : ℂ, ((s : ℂ) * (qmean qPlus qMinus : ℂ)) ^ k *
      (a * (b / (qmean qPlus qMinus : ℂ)) ^ k) = a * ((s : ℂ) * b) ^ k := fun k a b ↦ by
    rw [mul_pow, div_pow]; field_simp [hqm0]; ring
  have hw : ∀ k : ℕ, ((s * qmean qPlus qMinus : ℝ) : ℂ) ^ k * radialCoeff qPlus qMinus γ (2 * k) =
      spherKappa qPlus qMinus γ true * ((s : ℂ) * hitProdB qPlus qMinus γ) ^ k +
        spherKappaTilde qPlus qMinus γ true * ((s : ℂ) * hitProdBTilde qPlus qMinus γ) ^ k :=
    fun k ↦ by
      rw [radialCoeff_eq_nondegenerate hp0 hm0 hγ hB (2 * k),
        show decide (Even (2 * k)) = true from decide_eq_true (even_two_mul k),
        show (2 * k) / 2 = k by omega, Complex.ofReal_mul, mul_add, hsc, hsc]
  have heq : ((s * qmean qPlus qMinus : ℝ) : ℂ) ^ (m + 1) *
        radialCoeff qPlus qMinus γ (2 * (m + 1)) - (s : ℂ) * hitProdB qPlus qMinus γ *
        (((s * qmean qPlus qMinus : ℝ) : ℂ) ^ m * radialCoeff qPlus qMinus γ (2 * m)) =
      spherKappaTilde qPlus qMinus γ true * (1 - hitProdB qPlus qMinus γ ^ 2) *
        ((s : ℂ) * hitProdBTilde qPlus qMinus γ) ^ (m + 1) := by
    rw [hw (m + 1), hw m, hBt]; simp only [pow_succ]; field_simp [hB0]; ring
  rw [heq]; simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le,
    norm_hitProdBTilde_eq_inv hp0 hm0 γ, div_eq_mul_inv]

private lemma lt_norm_hitProdB_of_tendsto_scaled {qPlus qMinus : ℕ} (hp : 1 < qPlus)
    (hm : 1 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) (hB : hitProdB qPlus qMinus γ ^ 2 ≠ 1)
    {s : ℝ} (hs : 0 < s)
    (ht : Tendsto (fun m : ℕ ↦ ‖((s * qmean qPlus qMinus : ℝ) : ℂ) ^ m *
      radialCoeff qPlus qMinus γ (2 * m)‖) atTop (𝓝 0)) :
    s < ‖hitProdB qPlus qMinus γ‖ := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  obtain ⟨c, hc_ne, heq⟩ := pow_scaled_inv_hitProdB_eq hp hm hγ hB hs
  have ht_w := tendsto_zero_iff_norm_tendsto_zero.mpr ht
  have ht_diff := tendsto_zero_iff_norm_tendsto_zero.mp <| by
    simpa using (ht_w.comp (tendsto_add_atTop_nat 1)).sub
      ((tendsto_const_nhds (x := (s : ℂ) * hitProdB qPlus qMinus γ)).mul ht_w)
  simp_rw [Complex.ofReal_mul] at heq
  simp_rw [← heq] at ht_diff
  have hmul := hitProdB_mul_tilde hp0 hm0 γ
  have hB0 : hitProdB qPlus qMinus γ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  by_contra hle; push Not at hle
  have hratio_ge : 1 ≤ s / ‖hitProdB qPlus qMinus γ‖ := (one_le_div (norm_pos_iff.mpr hB0)).mpr hle
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_diff (‖c‖ / 2) (half_pos (norm_pos_iff.mpr hc_ne))
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))] at hN0
  have hle_N : ‖c‖ ≤ ‖c‖ * (s / ‖hitProdB qPlus qMinus γ‖) ^ (N + 1) :=
    le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hratio_ge)
  linarith [norm_nonneg c]

private lemma le_norm_hitProdB_of_bddAbove_even {qPlus qMinus : ℕ} (hp : 1 < qPlus)
    (hm : 1 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) (hB : hitProdB qPlus qMinus γ ^ 2 ≠ 1)
    (hbdd : BddAbove (Set.range fun m : ℕ ↦ ‖radialCoeff qPlus qMinus γ (2 * m)‖)) :
    (qmean qPlus qMinus)⁻¹ ≤ ‖hitProdB qPlus qMinus γ‖ := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hq0 : 0 < qmean qPlus qMinus := qmean_pos hp0 hm0
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨c, hc_ne, heq⟩ := pow_scaled_inv_hitProdB_eq hp hm hγ hB (inv_pos.mpr hq0)
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have hmul := hitProdB_mul_tilde hp0 hm0 γ
  have hB0 : hitProdB qPlus qMinus γ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
  have hpow_bd : ∀ m : ℕ, ((qmean qPlus qMinus)⁻¹ / ‖hitProdB qPlus qMinus γ‖) ^ (m + 1) ≤
      ((1 + (qmean qPlus qMinus)⁻¹ * ‖hitProdB qPlus qMinus γ‖) * M) / ‖c‖ := fun m ↦ by
    have hm' := heq m
    have hcancel : ((qmean qPlus qMinus)⁻¹ * qmean qPlus qMinus : ℝ) = 1 := inv_mul_cancel₀ hq0.ne'
    simp only [hcancel, Complex.ofReal_one, one_pow, one_mul] at hm'
    have hnorm_le : ‖c‖ * ((qmean qPlus qMinus)⁻¹ / ‖hitProdB qPlus qMinus γ‖) ^ (m + 1) ≤
        (1 + (qmean qPlus qMinus)⁻¹ * ‖hitProdB qPlus qMinus γ‖) * M := by
      rw [hm']
      calc _ ≤ ‖radialCoeff qPlus qMinus γ (2 * (m + 1))‖ +
            ‖(((qmean qPlus qMinus)⁻¹ : ℝ) : ℂ) * hitProdB qPlus qMinus γ *
              radialCoeff qPlus qMinus γ (2 * m)‖ := norm_sub_le _ _
        _ ≤ M + (qmean qPlus qMinus)⁻¹ * ‖hitProdB qPlus qMinus γ‖ * M := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hq0.le)]
            gcongr; exacts [hM ⟨m + 1, rfl⟩, hM ⟨m, rfl⟩]
        _ = _ := by ring
    exact (le_div_iff₀ hc_pos).mpr (by rwa [mul_comm])
  by_contra hlt; push Not at hlt
  have htt : Tendsto (fun m : ℕ ↦
      ((qmean qPlus qMinus)⁻¹ / ‖hitProdB qPlus qMinus γ‖) ^ (m + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (norm_pos_iff.mpr hB0)).mpr hlt)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htt
    (((1 + (qmean qPlus qMinus)⁻¹ * ‖hitProdB qPlus qMinus γ‖) * M) / ‖c‖ + 1))
  linarith [hN N le_rfl, hpow_bd N]

private lemma norm_radialCoeff_le_nondegenerate {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) (hB : hitProdB qPlus qMinus γ ^ 2 ≠ 1) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ n : ℕ, ‖radialCoeff qPlus qMinus γ n‖ ≤
      C₁ * (‖hitProdB qPlus qMinus γ‖ * (qmean qPlus qMinus)⁻¹) ^ (n / 2) +
      C₂ * (‖hitProdB qPlus qMinus γ‖⁻¹ * (qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
  set C₁ := max ‖spherKappa qPlus qMinus γ true‖ ‖spherKappa qPlus qMinus γ false‖
  set C₂ := max ‖spherKappaTilde qPlus qMinus γ true‖ ‖spherKappaTilde qPlus qMinus γ false‖
  have hq0 := qmean_pos hp hm; have hBtn := norm_hitProdBTilde_eq_inv hp hm γ
  refine ⟨C₁, C₂, le_trans (norm_nonneg _) (le_max_left _ _),
    le_trans (norm_nonneg _) (le_max_left _ _), fun n ↦ ?_⟩
  rw [radialCoeff_eq_nondegenerate hp hm hγ hB n]
  have h1 : ‖spherKappa qPlus qMinus γ (decide (Even n))‖ ≤ C₁ := by
    cases decide (Even n) <;> [exact le_max_right _ _; exact le_max_left _ _]
  have h2 : ‖spherKappaTilde qPlus qMinus γ (decide (Even n))‖ ≤ C₂ := by
    cases decide (Even n) <;> [exact le_max_right _ _; exact le_max_left _ _]
  have hn1 : ‖(hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2)‖ =
      (‖hitProdB qPlus qMinus γ‖ * (qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le, div_eq_mul_inv]
  have hn2 : ‖(hitProdBTilde qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2)‖ =
      (‖hitProdB qPlus qMinus γ‖⁻¹ * (qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
    rw [norm_pow, norm_div, hBtn, Complex.norm_real, Real.norm_of_nonneg hq0.le, div_eq_mul_inv]
  calc ‖_ + _‖ ≤ ‖spherKappa qPlus qMinus γ (decide (Even n)) *
            (hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2)‖ +
          ‖spherKappaTilde qPlus qMinus γ (decide (Even n)) *
            (hitProdBTilde qPlus qMinus γ / (qmean qPlus qMinus : ℂ)) ^ (n / 2)‖ := norm_add_le _ _
    _ = ‖spherKappa qPlus qMinus γ (decide (Even n))‖ *
            (‖hitProdB qPlus qMinus γ‖ * (qmean qPlus qMinus)⁻¹) ^ (n / 2) +
          ‖spherKappaTilde qPlus qMinus γ (decide (Even n))‖ *
            (‖hitProdB qPlus qMinus γ‖⁻¹ * (qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
        rw [norm_mul, norm_mul, hn1, hn2]
    _ ≤ _ := by gcongr

private lemma norm_radialCoeff_le_of_hitProdB_sq_eq_one {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hB : hitProdB qPlus qMinus γ ^ 2 = 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖radialCoeff qPlus qMinus γ n‖ ≤
      K * (((n / 2 : ℕ) : ℝ) + 1) * ((qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
  have hq0 := qmean_pos hp hm
  have hdeg_le : ∀ c'_e c_o c'_o W : ℂ, ‖W‖ = (qmean qPlus qMinus)⁻¹ →
      (∀ n : ℕ, radialCoeff qPlus qMinus γ n =
        (if Even n then 1 + (n : ℂ) * c'_e else c_o + (n : ℂ) * c'_o) * W ^ (n / 2)) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖radialCoeff qPlus qMinus γ n‖ ≤
        K * (((n / 2 : ℕ) : ℝ) + 1) * ((qmean qPlus qMinus)⁻¹) ^ (n / 2) := by
    intro c'_e c_o c'_o W hW hform
    refine ⟨max (1 + 2 * ‖c'_e‖) (‖c_o‖ + 2 * ‖c'_o‖ + ‖c'_o‖),
      le_trans (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
    rw [hform n, norm_mul, norm_pow, hW]; split_ifs with hn
    · gcongr
      calc ‖1 + (n : ℂ) * c'_e‖ ≤ 1 + (n : ℝ) * ‖c'_e‖ := by
            simpa [norm_mul, Complex.norm_natCast] using norm_add_le 1 ((n : ℂ) * c'_e)
        _ ≤ (1 + 2 * ‖c'_e‖) * (((n / 2 : ℕ) : ℝ) + 1) := by
            have hne : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 2 := by
              exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 2)
            nlinarith [norm_nonneg c'_e]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · gcongr
      calc ‖c_o + (n : ℂ) * c'_o‖ ≤ ‖c_o‖ + (n : ℝ) * ‖c'_o‖ := by
            simpa [norm_mul, Complex.norm_natCast] using norm_add_le c_o ((n : ℂ) * c'_o)
        _ ≤ (‖c_o‖ + 2 * ‖c'_o‖ + ‖c'_o‖) * (((n / 2 : ℕ) : ℝ) + 1) := by
            have hne : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
            nlinarith [norm_nonneg c_o, norm_nonneg c'_o]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  rcases sq_eq_one_iff.mp hB with h1 | h1
  · exact hdeg_le _ _ _ _ (by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le])
      (radialCoeff_eq_degenerate_of_hitProdB_eq_one hp hm h1)
  · exact hdeg_le _ _ _ _
      (by rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hq0.le])
      (radialCoeff_eq_degenerate_of_hitProdB_eq_neg_one hp hm h1)

private lemma not_tendsto_norm_one_add_mul (c : ℂ) :
    ¬ Tendsto (fun m : ℕ ↦ ‖1 + (m : ℂ) * c‖) atTop (𝓝 0) := by
  intro ht; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht (1 / 2) (by norm_num)
  by_cases hc : c = 0
  · have h1 := hN N le_rfl; simp [hc] at h1; norm_num at h1
  · obtain ⟨m, hm⟩ := exists_nat_gt (2 / ‖c‖)
    have hbd := hN (max N m) (le_max_left _ _)
    have h2 : 2 < (m : ℝ) * ‖c‖ := (div_lt_iff₀ (norm_pos_iff.mpr hc)).mp hm
    have h3 : (m : ℝ) * ‖c‖ ≤ ((max N m : ℕ) : ℝ) * ‖c‖ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right N m) (norm_nonneg _)
    have htri : ((max N m : ℕ) : ℝ) * ‖c‖ - 1 ≤ ‖1 + ((max N m : ℕ) : ℂ) * c‖ := by
      simpa [Complex.norm_natCast, sub_neg_eq_add, add_comm] using
        norm_sub_norm_le (((max N m : ℕ) : ℂ) * c) (-1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hbd; linarith

/-- Non-square-integrability of $\phi(\cdot, o \mid \gamma)$ whenever $\gamma \neq 0$
(`theo:the_Lp_behavior_of_the_zero-spherical_function`). -/
theorem sphericalFunc_not_memℓp_two_of_ne_zero {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus)
    (hm : 1 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) : ¬ Memℓp (sphericalFunc h γ) 2 := by
  intro hmem; have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hp2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum := ((summable_rpow_sphericalFunc_iff h (by omega) (by omega) γ hp2).mp
    ((memℓp_gen_iff hp2).mp hmem)).1
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum
  have ht_norm : Tendsto (fun m : ℕ ↦
      ‖(qmean qPlus qMinus : ℂ) ^ m * radialCoeff qPlus qMinus γ (2 * m)‖) atTop (𝓝 0) := by
    have hsq_eq : (fun m : ℕ ↦ ‖(qmean qPlus qMinus : ℂ) ^ m *
        radialCoeff qPlus qMinus γ (2 * m)‖ ^ 2) =
        fun m : ℕ ↦ (qmean qPlus qMinus ^ 2) ^ m * ‖radialCoeff qPlus qMinus γ (2 * m)‖ ^ 2 :=
      funext fun m ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (qmean_nonneg _ _),
          mul_pow, ← pow_mul, mul_comm m 2, pow_mul]
    have hsqrt := (hsq_eq ▸ hsum.tendsto_atTop_zero).sqrt
    simp_rw [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at hsqrt; exact hsqrt
  by_cases hB : hitProdB qPlus qMinus γ ^ 2 = 1
  · have hdeg : ∀ (c'_e W : ℂ), ‖(qmean qPlus qMinus : ℂ) * W‖ = 1 →
        (∀ m : ℕ, radialCoeff qPlus qMinus γ (2 * m) =
          (1 + ((2 * m : ℕ) : ℂ) * c'_e) * W ^ m) → False := by
      intro c'_e W hW hform
      have hnorm_eq : (fun m : ℕ ↦ ‖1 + (m : ℂ) * (2 * c'_e)‖) = fun m : ℕ ↦
          ‖(qmean qPlus qMinus : ℂ) ^ m * radialCoeff qPlus qMinus γ (2 * m)‖ := funext fun m ↦ by
        rw [hform m]
        have hlin : 1 + ((2 * m : ℕ) : ℂ) * c'_e = 1 + (m : ℂ) * (2 * c'_e) := by
          push_cast; ring
        have hWn : ‖((qmean qPlus qMinus : ℂ) * W) ^ m‖ = 1 := by rw [norm_pow, hW, one_pow]
        have hrhs : (qmean qPlus qMinus : ℂ) ^ m * ((1 + (m : ℂ) * (2 * c'_e)) * W ^ m) =
            (1 + (m : ℂ) * (2 * c'_e)) * ((qmean qPlus qMinus : ℂ) * W) ^ m := by
          rw [mul_pow]; ring
        rw [hlin, hrhs, norm_mul, hWn, mul_one]
      exact not_tendsto_norm_one_add_mul (2 * c'_e) (hnorm_eq ▸ ht_norm)
    rcases sq_eq_one_iff.mp hB with h1 | h1
    · refine hdeg ((1 / 2 : ℂ) * (-1 + (Real.sqrt ((qPlus : ℝ) / (qMinus : ℝ)) : ℂ) *
          (((qMinus : ℂ) + 1) * γ ^ 2 - 1))) ((qmean qPlus qMinus : ℂ)⁻¹)
        (by rw [mul_inv_cancel₀ (qmean_ne_zero_c hp0 hm0), norm_one]) fun m ↦ ?_
      simpa [even_two_mul, show (2 * m) / 2 = m by omega] using
        radialCoeff_eq_degenerate_of_hitProdB_eq_one hp0 hm0 h1 (2 * m)
    · refine hdeg ((1 / 2 : ℂ) * (-1 - (Real.sqrt ((qPlus : ℝ) / (qMinus : ℝ)) : ℂ) *
          (((qMinus : ℂ) + 1) * γ ^ 2 - 1))) (-((qmean qPlus qMinus : ℂ)⁻¹))
        (by rw [mul_neg, mul_inv_cancel₀ (qmean_ne_zero_c hp0 hm0), norm_neg, norm_one])
        fun m ↦ ?_
      simpa [even_two_mul, show (2 * m) / 2 = m by omega] using
        radialCoeff_eq_degenerate_of_hitProdB_eq_neg_one hp0 hm0 h1 (2 * m)
  · have ht1 : Tendsto (fun m : ℕ ↦ ‖((1 * qmean qPlus qMinus : ℝ) : ℂ) ^ m *
        radialCoeff qPlus qMinus γ (2 * m)‖) atTop (𝓝 0) := by simpa [one_mul] using ht_norm
    linarith [lt_norm_hitProdB_of_tendsto_scaled hp hm hγ hB zero_lt_one ht1,
      norm_hitProdB_le_one hp0 hm0 γ]

/-- Square-integrability equivalence: $\phi(\cdot, o \mid \gamma) \in \ell^2(V)$ iff
$\gamma = 0$ and $q_+ < q_-$ (`theo:the_Lp_behavior_of_the_zero-spherical_function`). -/
theorem memℓp_two_sphericalFunc_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus)
    (hm : 1 < qMinus) (γ : ℂ) : Memℓp (sphericalFunc h γ) 2 ↔ γ = 0 ∧ qPlus < qMinus := by
  refine ⟨fun hmem ↦ ?_,
    fun ⟨h0, hlt⟩ ↦ h0 ▸ (memℓp_two_sphericalFunc_zero_iff h hp.le hm.le).mpr hlt⟩
  have hγ0 : γ = 0 := by_contra fun hne ↦ sphericalFunc_not_memℓp_two_of_ne_zero h hp hm hne hmem
  subst hγ0; exact ⟨rfl, (memℓp_two_sphericalFunc_zero_iff h hp.le hm.le).mp hmem⟩

/-- Existence of $p < 2$ with $\phi(\cdot, o \mid \gamma) \in \ell^p(V)$ iff
$\gamma = 0$ and $q_+ < q_-$ (`theo:the_Lp_behavior_of_the_zero-spherical_function`). -/
theorem exists_lt_two_memℓp_sphericalFunc_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus)
    (hm : 1 < qMinus) (γ : ℂ) :
    (∃ p : ℝ≥0∞, 0 < p ∧ p < 2 ∧ Memℓp (sphericalFunc h γ) p) ↔ γ = 0 ∧ qPlus < qMinus := by
  refine ⟨fun ⟨p, _, hp2, hmem⟩ ↦
      (memℓp_two_sphericalFunc_iff h hp hm γ).mp (hmem.of_exponent_ge hp2.le), ?_⟩
  rintro ⟨rfl, hlt⟩
  have hpc_lt : pCrit qPlus qMinus < 2 := by
    rw [pCrit_eq_one_add (by omega) (by omega)]
    have hlog_m : 0 < Real.log (qMinus : ℝ) := Real.log_pos (by exact_mod_cast hm)
    have hlog_lt : Real.log (qPlus : ℝ) < Real.log (qMinus : ℝ) :=
      Real.log_lt_log (by exact_mod_cast (by omega : 0 < qPlus)) (by exact_mod_cast hlt)
    linarith [(div_lt_one hlog_m).mpr hlog_lt]
  have hof_lt : ENNReal.ofReal (pCrit qPlus qMinus) < 2 := by
    simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 2)).mpr hpc_lt
  obtain ⟨p, hp1, hp2⟩ := exists_between hof_lt
  exact ⟨p, lt_of_le_of_lt zero_le hp1, hp2,
    (memℓp_sphericalFunc_zero_iff h (by omega) (by omega) p).mpr hp1⟩

/-- Exact $\ell^p$-membership criterion for $2 < p < \infty$ and $\gamma \neq 0$
(`theo:boundedness_of_F+(gamma)F-(gamma)`,
`eq:inequality_satisfied_by_the_semihomogeneous_lp_spectrum`). -/
theorem memℓp_sphericalFunc_iff_of_two_lt {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus)
    (hm : 1 < qMinus) {p : ℝ≥0∞} (hp2 : 2 < p) (hptop : p ≠ ∞) {γ : ℂ} (hγ : γ ≠ 0) :
    Memℓp (sphericalFunc h γ) p ↔
      (qmean qPlus qMinus) ^ (2 / p.toReal - 1) < ‖hitProdB qPlus qMinus γ‖ := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hq1 : 1 < qmean qPlus qMinus := one_lt_qmean hp hm
  have hq0 : 0 < qmean qPlus qMinus := zero_lt_one.trans hq1
  have hr2 : 2 < p.toReal := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num]; exact ENNReal.toReal_strict_mono hptop hp2
  have hr0 : 0 < p.toReal := by linarith
  rw [memℓp_gen_iff hr0, summable_rpow_sphericalFunc_iff h (by omega) (by omega) γ hr0]
  set r := p.toReal; set q := qmean qPlus qMinus; set B := hitProdB qPlus qMinus γ
  have hlam_lt_one : q ^ (2 / r - 1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hq1 (by rw [sub_neg, div_lt_one hr0]; exact hr2)
  have hlam_pos : 0 < q ^ (2 / r - 1) := Real.rpow_pos_of_pos hq0 _
  have hq2r_lt : q ^ (2 - r) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)
  have hq2r_pos : 0 < q ^ (2 - r) := Real.rpow_pos_of_pos hq0 _
  have hpow_qinv : ∀ m : ℕ, (q ^ 2) ^ m * ((q⁻¹) ^ m) ^ r = (q ^ (2 - r)) ^ m := fun m ↦ by
    rw [← Real.rpow_natCast (q⁻¹) m, ← Real.rpow_mul (by positivity), Real.inv_rpow hq0.le,
      ← Real.rpow_neg hq0.le, ← Real.rpow_natCast (q ^ 2) m, ← Real.rpow_natCast q 2,
      ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0, ← Real.rpow_natCast (q ^ (2 - r)) m,
      ← Real.rpow_mul hq0.le]
    congr 1; push_cast; ring
  refine ⟨fun ⟨he, _⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · by_cases hB : B ^ 2 = 1
    · have hBn : ‖B‖ = 1 := by
        have hsq : ‖B‖ ^ 2 = 1 := by rw [← norm_pow, hB, norm_one]
        nlinarith [norm_nonneg B]
      rw [hBn]; exact hlam_lt_one
    · have hpow_eq : ∀ x : ℂ, ∀ m : ℕ,
          ‖((q ^ (2 / r - 1) * q : ℝ) : ℂ) ^ m * x‖ ^ r = (q ^ 2) ^ m * ‖x‖ ^ r := fun x m ↦ by
        have hmul_r : q ^ (2 / r - 1) * q = q ^ (2 / r) := by
          nth_rw 2 [← Real.rpow_one q]; rw [← Real.rpow_add hq0, sub_add_cancel]
        rw [hmul_r, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hq0.le _),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hq0.le, ← Real.rpow_natCast q 2, ← Real.rpow_mul hq0.le]
        congr 2; push_cast; field_simp [hr0.ne']
      have ht_norm : Tendsto (fun m : ℕ ↦
          ‖((q ^ (2 / r - 1) * q : ℝ) : ℂ) ^ m * radialCoeff qPlus qMinus γ (2 * m)‖)
          atTop (𝓝 0) := by
        have ht_r := he.tendsto_atTop_zero; simp_rw [← hpow_eq] at ht_r
        have ht_inv := ht_r.rpow_const (Or.inr (inv_pos.mpr hr0).le)
        simp_rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hr0.ne', Real.rpow_one,
          Real.zero_rpow (inv_ne_zero hr0.ne')] at ht_inv
        exact ht_inv
      exact lt_norm_hitProdB_of_tendsto_scaled hp hm hγ hB hlam_pos ht_norm
  · by_cases hB : B ^ 2 = 1
    · obtain ⟨K, hK0, hbd⟩ := norm_radialCoeff_le_of_hitProdB_sq_eq_one hp0 hm0 hB
      have hsum_deg : ∀ k : ℕ → ℕ, (∀ m, k m / 2 = m) →
          Summable (fun m : ℕ ↦ (q ^ 2) ^ m * ‖radialCoeff qPlus qMinus γ (k m)‖ ^ r) :=
        fun k hk ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ by
          have hb := hbd (k m); rw [hk m] at hb
          calc (q ^ 2) ^ m * ‖radialCoeff qPlus qMinus γ (k m)‖ ^ r
              ≤ (q ^ 2) ^ m * (K * ((m : ℝ) + 1) * (q⁻¹) ^ m) ^ r := by gcongr
            _ = K ^ r * (((m : ℝ) + 1) ^ r * ((q ^ 2) ^ m * ((q⁻¹) ^ m) ^ r)) := by
                  rw [Real.mul_rpow (by positivity) (by positivity),
                    Real.mul_rpow hK0 (by positivity)]; ring
            _ = K ^ r * (((m : ℝ) + 1) ^ r * (q ^ (2 - r)) ^ m) := by rw [hpow_qinv])
          ((summable_rpow_mul_geom_lt_one hq2r_pos.le hq2r_lt hr0.le).mul_left (K ^ r))
      exact ⟨hsum_deg (2 * ·) (fun m ↦ by omega), hsum_deg (fun m ↦ 2 * m + 1) (fun m ↦ by omega)⟩
    · have hmul := hitProdB_mul_tilde hp0 hm0 γ
      have hB0 : B ≠ 0 := fun h0 ↦ by simp [B, h0] at hmul
      have hBn_pos : 0 < ‖B‖ := norm_pos_iff.mpr hB0
      obtain ⟨C₁, C₂, hC₁, hC₂, hbd_n⟩ := norm_radialCoeff_le_nondegenerate hp0 hm0 hγ hB
      have hρ₁_lt : q ^ (2 - r) * ‖B‖ ^ r < 1 := by
        have hBle : ‖B‖ ^ r ≤ 1 := Real.rpow_le_one (norm_nonneg _)
          (norm_hitProdB_le_one hp0 hm0 γ) hr0.le
        nlinarith [Real.rpow_nonneg (norm_nonneg B) r]
      have hρ₂_lt : q ^ (2 - r) * (‖B‖⁻¹) ^ r < 1 := by
        have hρ₂_eq : q ^ (2 - r) * (‖B‖⁻¹) ^ r = (q ^ (2 / r - 1) / ‖B‖) ^ r := by
          rw [Real.div_rpow hlam_pos.le hBn_pos.le, Real.inv_rpow hBn_pos.le,
            ← Real.rpow_mul hq0.le, show (2 / r - 1) * r = 2 - r by field_simp [hr0.ne'],
            div_eq_mul_inv]
        rw [hρ₂_eq]
        exact Real.rpow_lt_one (div_nonneg hlam_pos.le hBn_pos.le)
          ((div_lt_one hBn_pos).mpr hlt) hr0
      have hscale : ∀ C a : ℝ, 0 ≤ C → 0 ≤ a → ∀ m : ℕ,
          (q ^ 2) ^ m * (C * (a * q⁻¹) ^ m) ^ r = C ^ r * (q ^ (2 - r) * a ^ r) ^ m :=
        fun C a hC ha m ↦ by
          rw [Real.mul_rpow hC (by positivity), mul_pow,
            Real.mul_rpow (pow_nonneg ha m) (pow_nonneg (inv_nonneg.mpr hq0.le) m),
            ← Real.rpow_natCast a m, ← Real.rpow_mul ha, mul_comm (m : ℝ) r,
            Real.rpow_mul ha, Real.rpow_natCast]
          calc (q ^ 2) ^ m * (C ^ r * ((a ^ r) ^ m * ((q⁻¹) ^ m) ^ r))
              = C ^ r * ((a ^ r) ^ m * ((q ^ 2) ^ m * ((q⁻¹) ^ m) ^ r)) := by ring
            _ = C ^ r * ((q ^ (2 - r)) ^ m * (a ^ r) ^ m) := by rw [hpow_qinv]; ring
            _ = C ^ r * (q ^ (2 - r) * a ^ r) ^ m := by rw [← mul_pow]
      have hsum_nd : ∀ k : ℕ → ℕ, (∀ m, k m / 2 = m) →
          Summable (fun m : ℕ ↦ (q ^ 2) ^ m * ‖radialCoeff qPlus qMinus γ (k m)‖ ^ r) :=
        fun k hk ↦ by
          have hle : ∀ m : ℕ, (q ^ 2) ^ m * ‖radialCoeff qPlus qMinus γ (k m)‖ ^ r ≤
              (2 : ℝ) ^ r * C₁ ^ r * (q ^ (2 - r) * ‖B‖ ^ r) ^ m +
                (2 : ℝ) ^ r * C₂ ^ r * (q ^ (2 - r) * (‖B‖⁻¹) ^ r) ^ m := fun m ↦ by
            have hb := hbd_n (k m); rw [hk m] at hb
            have hsplit := rpow_add_le_two_rpow (a := C₁ * (‖B‖ * q⁻¹) ^ m)
              (b := C₂ * (‖B‖⁻¹ * q⁻¹) ^ m) (by positivity) (by positivity) hr0.le
            calc (q ^ 2) ^ m * ‖radialCoeff qPlus qMinus γ (k m)‖ ^ r
                ≤ (q ^ 2) ^ m * ((2 : ℝ) ^ r *
                    ((C₁ * (‖B‖ * q⁻¹) ^ m) ^ r + (C₂ * (‖B‖⁻¹ * q⁻¹) ^ m) ^ r)) := by
                    gcongr; exact le_trans (Real.rpow_le_rpow (norm_nonneg _) hb hr0.le) hsplit
              _ = (2 : ℝ) ^ r * ((q ^ 2) ^ m * (C₁ * (‖B‖ * q⁻¹) ^ m) ^ r) +
                    (2 : ℝ) ^ r * ((q ^ 2) ^ m * (C₂ * (‖B‖⁻¹ * q⁻¹) ^ m) ^ r) := by ring
              _ = _ := by
                    rw [hscale C₁ ‖B‖ hC₁ (norm_nonneg _) m,
                      hscale C₂ (‖B‖⁻¹) hC₂ (inv_nonneg.mpr (norm_nonneg _)) m]; ring
          exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle
            (((summable_geometric_of_lt_one (by positivity) hρ₁_lt).mul_left
                ((2 : ℝ) ^ r * C₁ ^ r)).add
              ((summable_geometric_of_lt_one (by positivity) hρ₂_lt).mul_left
                ((2 : ℝ) ^ r * C₂ ^ r)))
      exact ⟨hsum_nd (2 * ·) (fun m ↦ by omega), hsum_nd (fun m ↦ 2 * m + 1) (fun m ↦ by omega)⟩

private lemma holderConjugate_toReal_sum {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (hp2 : 2 < p) (hptop : p ≠ ∞) : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
  have hqtop : q ≠ ∞ := by
    rintro rfl
    have hconj : p⁻¹ + ∞⁻¹ = 1 := ENNReal.holderConjugate_iff.mp ‹_›
    simp only [ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hconj
    subst hconj; exact absurd hp2 (by norm_num)
  simpa using (ENNReal.HolderConjugate.toReal_of_ne_top hptop hqtop).inv_add_inv_eq_one

/-- Hölder-conjugate exponent form of `memℓp_sphericalFunc_iff_of_two_lt`
(`eq:inequality_satisfied_by_the_semihomogeneous_lp_spectrum`). -/
theorem memℓp_sphericalFunc_iff_holderConjugate {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus)
    (hm : 1 < qMinus) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (hp2 : 2 < p)
    (hptop : p ≠ ∞) {γ : ℂ} (hγ : γ ≠ 0) :
    Memℓp (sphericalFunc h γ) p ↔
      (qmean qPlus qMinus) ^ (1 / p.toReal - 1 / q.toReal) < ‖hitProdB qPlus qMinus γ‖ := by
  have hsum := holderConjugate_toReal_sum (q := q) hp2 hptop
  have hexp : 1 / p.toReal - 1 / q.toReal = 2 / p.toReal - 1 := by
    rw [one_div, one_div, div_eq_mul_inv]; linarith
  rw [hexp]; exact memℓp_sphericalFunc_iff_of_two_lt h hp hm hp2 hptop hγ

/-- Two-sided Hölder-conjugate form of `eq:inequality_satisfied_by_the_semihomogeneous_lp_spectrum`
(`theo:boundedness_of_F+(gamma)F-(gamma)`). -/
theorem memℓp_sphericalFunc_iff_holderConjugate_Ioo {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 < qPlus) (hm : 1 < qMinus) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    (hp2 : 2 < p) (hptop : p ≠ ∞) {γ : ℂ} (hγ : γ ≠ 0) :
    Memℓp (sphericalFunc h γ) p ↔
      (qmean qPlus qMinus) ^ (1 / p.toReal - 1 / q.toReal) < ‖hitProdB qPlus qMinus γ‖ ∧
        ‖hitProdB qPlus qMinus γ‖ < (qmean qPlus qMinus) ^ (1 / q.toReal - 1 / p.toReal) := by
  have hsum := holderConjugate_toReal_sum (q := q) hp2 hptop
  have hr2 : 2 < p.toReal := by
    rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num]; exact ENNReal.toReal_strict_mono hptop hp2
  have hpos_exp : 0 < 1 / q.toReal - 1 / p.toReal := by
    have hinv_lt : p.toReal⁻¹ < 1 / 2 := by
      rw [one_div]; exact (inv_lt_inv₀ (by linarith) (by norm_num)).mpr hr2
    rw [one_div, one_div]; linarith
  have hupper : ‖hitProdB qPlus qMinus γ‖ <
      (qmean qPlus qMinus) ^ (1 / q.toReal - 1 / p.toReal) :=
    lt_of_le_of_lt (norm_hitProdB_le_one (by omega) (by omega) γ)
      (Real.one_lt_rpow (one_lt_qmean hp hm) hpos_exp)
  rw [memℓp_sphericalFunc_iff_holderConjugate (q := q) h hp hm hp2 hptop hγ]
  exact ⟨fun hlt ↦ ⟨hlt, hupper⟩, And.left⟩

/-- Intersection $\bigcap_{p > 2} \ell^p(V)$ characterization for $\gamma \neq 0$
(`theo:boundedness_of_F+(gamma)F-(gamma)`,
`eq:inequality_satisfied_by_the_semihomogeneous_l2_spectrum`). -/
theorem forall_two_lt_memℓp_sphericalFunc_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus)
    (hm : 1 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) :
    (∀ p : ℝ≥0∞, 2 < p → p ≠ ∞ → Memℓp (sphericalFunc h γ) p) ↔
      ‖hitProdB qPlus qMinus γ‖ = 1 := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hq1 : 1 < qmean qPlus qMinus := one_lt_qmean hp hm
  have hq0 : 0 < qmean qPlus qMinus := zero_lt_one.trans hq1
  refine ⟨fun hall ↦ le_antisymm (norm_hitProdB_le_one hp0 hm0 γ) ?_, fun heq p hp2 hptop ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    have hmul := hitProdB_mul_tilde hp0 hm0 γ
    have hB0 : hitProdB qPlus qMinus γ ≠ 0 := fun h0 ↦ by simp [h0] at hmul
    have hBn_pos : 0 < ‖hitProdB qPlus qMinus γ‖ := norm_pos_iff.mpr hB0
    let s := Real.log ‖hitProdB qPlus qMinus γ‖ / Real.log (qmean qPlus qMinus)
    have hs_neg : s < 0 := div_neg_of_neg_of_pos (Real.log_neg hBn_pos hlt) (Real.log_pos hq1)
    let t := max (-1 / 2 : ℝ) (s / 2)
    have hs_lt_t : s < t := by
      rcases le_or_gt s (-1) with hle | hgt
      · exact lt_of_le_of_lt hle (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
      · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht_lt0 : t < 0 := max_lt (by norm_num) (by linarith)
    have ht_ge : -1 / 2 ≤ t := le_max_left _ _
    let r := 2 / (1 + t)
    have hr2 : 2 < r := by rw [lt_div_iff₀ (by linarith)]; linarith
    let p := ENNReal.ofReal r
    have hp_gt2 : 2 < p := by
      rw [← ENNReal.ofReal_ofNat 2]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hr2
    have hmem := (memℓp_sphericalFunc_iff_of_two_lt h hp hm hp_gt2 ENNReal.ofReal_ne_top hγ).mp
      (hall p hp_gt2 ENNReal.ofReal_ne_top)
    have hexp : 2 / p.toReal - 1 = t := by
      rw [ENNReal.toReal_ofReal (by linarith)]; dsimp [r]
      field_simp [show 1 + t ≠ 0 by linarith]; ring
    have hB_eq : ‖hitProdB qPlus qMinus γ‖ = (qmean qPlus qMinus) ^ s := by
      rw [Real.rpow_def_of_pos hq0, mul_div_cancel₀ _ (Real.log_pos hq1).ne', Real.exp_log hBn_pos]
    rw [hexp, hB_eq] at hmem
    exact absurd hmem (not_lt_of_ge (Real.rpow_le_rpow_of_exponent_le hq1.le hs_lt_t.le))
  · rw [memℓp_sphericalFunc_iff_of_two_lt h hp hm hp2 hptop hγ, heq]
    have hr2 : 2 < p.toReal := by
      rw [show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num]; exact ENNReal.toReal_strict_mono hptop hp2
    have hr0 : 0 < p.toReal := by linarith
    exact Real.rpow_lt_one_of_one_lt_of_neg hq1 (by rw [sub_neg, div_lt_one hr0]; exact hr2)

/-- Boundedness criterion: $\phi(\cdot, o \mid \gamma) \in \ell^\infty(V)$ iff
$\mathfrak{q}^{-1} \le |\mathfrak{B}(\gamma)|$ (`theo:boundedness_of_F+(gamma)F-(gamma)`,
`eq:inequality_satisfied_by_the_semihomogeneous_l-infty_spectrum`). -/
theorem memℓp_top_sphericalFunc_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus)
    (hm : 1 < qMinus) (γ : ℂ) :
    Memℓp (sphericalFunc h γ) ∞ ↔ (qmean qPlus qMinus)⁻¹ ≤ ‖hitProdB qPlus qMinus γ‖ := by
  have hp0 : 0 < qPlus := by omega
  have hm0 : 0 < qMinus := by omega
  have hq1 : 1 < qmean qPlus qMinus := one_lt_qmean hp hm
  have hq0 : 0 < qmean qPlus qMinus := zero_lt_one.trans hq1
  by_cases hγ : γ = 0
  · subst hγ
    have hmem : Memℓp (sphericalFunc h 0) ∞ := by
      refine memℓp_infty ⟨1, ?_⟩
      rintro _ ⟨v, rfl⟩; dsimp only; rw [sphericalFunc_zero h (by omega : 1 ≤ qMinus) v]
      split_ifs
      · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_inv, norm_pow,
          Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ qMinus)))
      · simp
    have hle : (qmean qPlus qMinus)⁻¹ ≤ ‖hitProdB qPlus qMinus 0‖ := by
      rw [hitProdB_zero_eq hp0 hm0, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
      simpa using mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_min.mpr ⟨hp0, hm0⟩ : (1 : ℝ) ≤ (min qPlus qMinus : ℕ))
        (inv_nonneg.mpr hq0.le)
    exact ⟨fun _ ↦ hle, fun _ ↦ hmem⟩
  · by_cases hB : hitProdB qPlus qMinus γ ^ 2 = 1
    · have hBn : ‖hitProdB qPlus qMinus γ‖ = 1 := by
        have hsq : ‖hitProdB qPlus qMinus γ‖ ^ 2 = 1 := by rw [← norm_pow, hB, norm_one]
        nlinarith [norm_nonneg (hitProdB qPlus qMinus γ)]
      have hle : (qmean qPlus qMinus)⁻¹ ≤ ‖hitProdB qPlus qMinus γ‖ := by
        rw [hBn]; exact (inv_lt_one_of_one_lt₀ hq1).le
      obtain ⟨K, hK0, hbd⟩ := norm_radialCoeff_le_of_hitProdB_sq_eq_one hp0 hm0 hB
      have hsum := summable_rpow_mul_geom_lt_one (inv_nonneg.mpr hq0.le)
        (inv_lt_one_of_one_lt₀ hq1) zero_le_one
      simp only [Real.rpow_one] at hsum
      obtain ⟨M, hM⟩ := hsum.tendsto_atTop_zero.bddAbove_range
      have hmem : Memℓp (sphericalFunc h γ) ∞ := by
        refine memℓp_infty ⟨K * M, ?_⟩
        rintro _ ⟨v, rfl⟩; dsimp only; rw [sphericalFunc_def]
        exact le_trans (hbd (G.dist o v))
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hM ⟨_, rfl⟩) hK0)
      exact ⟨fun _ ↦ hle, fun _ ↦ hmem⟩
    · refine ⟨fun hmem ↦ ?_, fun hle ↦ ?_⟩
      · obtain ⟨M, hM⟩ := memℓp_infty_iff.mp hmem
        have hv_ex : ∀ m : ℕ, ∃ v : V, G.dist o v = 2 * m := fun m ↦ by
          rcases m with _ | k
          · exact ⟨o, G.dist_self⟩
          · have hpos : 0 < (h.isTree.levelFinset o (2 * (k + 1))).card := by
              rw [h.card_levelFinset_two_mul_succ k]; positivity
            obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
            exact ⟨v, h.isTree.mem_levelFinset_iff.mp hv⟩
        exact le_norm_hitProdB_of_bddAbove_even hp hm hγ hB ⟨M, by
          rintro _ ⟨m, rfl⟩; obtain ⟨v, hv⟩ := hv_ex m
          have hv_bd := hM (⟨v, rfl⟩ : ‖sphericalFunc h γ v‖ ∈ Set.range _)
          rwa [sphericalFunc_def, hv] at hv_bd⟩
      · obtain ⟨C₁, C₂, hC₁, hC₂, hbd_n⟩ := norm_radialCoeff_le_nondegenerate hp0 hm0 hγ hB
        have h1 : ‖hitProdB qPlus qMinus γ‖ * (qmean qPlus qMinus)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv]
          exact div_le_one_of_le₀ (le_trans (norm_hitProdB_le_one hp0 hm0 γ) hq1.le) hq0.le
        have h2 : ‖hitProdB qPlus qMinus γ‖⁻¹ * (qmean qPlus qMinus)⁻¹ ≤ 1 := by
          rw [← mul_inv]; exact inv_le_one_of_one_le₀ ((inv_le_iff_one_le_mul₀ hq0).mp hle)
        refine memℓp_infty ⟨C₁ + C₂, ?_⟩
        rintro _ ⟨v, rfl⟩; dsimp only; rw [sphericalFunc_def]
        calc ‖radialCoeff qPlus qMinus γ (G.dist o v)‖
            ≤ C₁ * (‖hitProdB qPlus qMinus γ‖ * (qmean qPlus qMinus)⁻¹) ^ (G.dist o v / 2) +
                C₂ * (‖hitProdB qPlus qMinus γ‖⁻¹ * (qmean qPlus qMinus)⁻¹) ^
                  (G.dist o v / 2) := hbd_n (G.dist o v)
          _ ≤ C₁ * 1 ^ (G.dist o v / 2) + C₂ * 1 ^ (G.dist o v / 2) := by gcongr
          _ = C₁ + C₂ := by simp

/-- Two-sided $\ell^\infty$ boundedness equivalence
(`eq:inequality_satisfied_by_the_semihomogeneous_l-infty_spectrum`). -/
theorem memℓp_top_sphericalFunc_iff_Icc {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus) (hp : 1 < qPlus)
    (hm : 1 < qMinus) (γ : ℂ) :
    Memℓp (sphericalFunc h γ) ∞ ↔
      (qmean qPlus qMinus)⁻¹ ≤ ‖hitProdB qPlus qMinus γ‖ ∧
        ‖hitProdB qPlus qMinus γ‖ ≤ qmean qPlus qMinus := by
  have hupper : ‖hitProdB qPlus qMinus γ‖ ≤ qmean qPlus qMinus :=
    le_trans (norm_hitProdB_le_one (by omega) (by omega) γ) (one_lt_qmean hp hm).le
  rw [memℓp_top_sphericalFunc_iff h hp hm γ]
  exact ⟨fun hle ↦ ⟨hle, hupper⟩, And.left⟩

end LpBehavior

end Papers.arxiv_2208_00910
