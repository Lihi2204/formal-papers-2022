module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Mross, Pin-Hsun Lin, Eduard A.
   Jorswieck, "New Inner and Outer Bounds for Gaussian Broadcast Channels with Heterogeneous
   Blocklength Constraints", arXiv:2202.02110 (v2), https://arxiv.org/abs/2202.02110. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02110.GaussianCodebook

/-!
# User 1 Effective Channel Outage and Confusion Bounds

This module proves the Berry–Esseen outage and confusion bounds for User 1 of the superposition
composite-shell coding scheme (treating User 2's i.i.d. Gaussian signal as additive Gaussian noise)
following Appendix C.1 (, `main.tex:624–664`) of
Marcel Mross, Pin-Hsun Lin, and Eduard A. Jorswieck, *New Inner and Outer Bounds for Gaussian
Broadcast Channels with Heterogeneous Blocklength Constraints* (`arXiv:2202.02110v2`).

## Main declarations

- `user1_infoDensity_eq_sum`: additive coordinatewise decomposition of User 1's modified
  information density (`\eqref{eq:rx1_info_density}`).
- `user1OutageConst`, `user1ConfusionConst`: explicit Berry–Esseen outage and exponential-tail
  confusion constants for User 1.
- `user1_outage_confusion_bounds`: uniform outage CDF bound and confusion tail bound over
  `compositeShellSet n₂ n₁ hn P₁`.

## Source correspondence

`main.tex` (`arXiv:2202.02110v2`):
- Appendix C.1 (`\eqref{eq:rx1_info_density}`, lines 624–664): `user1_infoDensity_eq_sum`,
  `user1_outage_confusion_bounds`.

## Formalization Notes

1. `main.tex:647` writes $\bar{\mathsf{P}}_1$ inside $\bar{\mathsf{C}}_1 :=
   p\mathsf{C}(g_1\bar{\mathsf{P}}_1) + (1-p)\mathsf{C}(h_1\bar{\mathsf{P}}_1)$ as a typo for
   $\mathsf{P}_1$ (since User 1's composite shell power is $\mathsf{P}_1$, as in `main.tex:253` and
   `main.tex:651–662`); `main.tex:630` writes variance parameter $\sigma_i$ instead of
   $\sigma_i^2$. See `README.md#formalization-notes`.
-/

public section

noncomputable section

open scoped ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2202_02110

private lemma awgnSingleInfoDensity_sum_orthog_eq {m : ℕ} {g P₁ : ℝ}
    (hg : 0 ≤ g) (hP₁ : 0 ≤ P₁)
    (O : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    {x u : EuclideanSpace ℝ (Fin m)} (hOx : O x = u) (z : EuclideanSpace ℝ (Fin m)) :
    (∑ i : Fin m, awgnSingleInfoDensity g P₁ (x i) (Real.sqrt g * x i + z i)) =
      ∑ i : Fin m, awgnSingleInfoDensity g P₁ (u i) (Real.sqrt g * u i + (O z) i) := by
  simp_rw [awgnSingleInfoDensity_eq hg hP₁]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hn1 : ∑ i : Fin m, u i ^ 2 = ∑ i : Fin m, x i ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, ← hOx, O.norm_map]
  have hn2 : ∑ i : Fin m, (O z i) ^ 2 = ∑ i : Fin m, z i ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, O.norm_map]
  have hinn : ∑ i : Fin m, u i * (O z i) = ∑ i : Fin m, x i * z i := by
    have hi := O.inner_map_map x z
    rw [hOx, PiLp.inner_apply, PiLp.inner_apply] at hi
    simpa [mul_comm] using hi
  have h_a : ∑ i : Fin m, g * u i ^ 2 = ∑ i : Fin m, g * x i ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hn1]
  have h_b : ∑ i : Fin m, 2 * Real.sqrt g * u i * O z i =
      ∑ i : Fin m, 2 * Real.sqrt g * x i * z i := by
    have factor : ∀ (v w : EuclideanSpace ℝ (Fin m)),
        ∑ i : Fin m, 2 * Real.sqrt g * v i * w i =
          (2 * Real.sqrt g) * ∑ i : Fin m, v i * w i :=
      fun v w ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [factor u (O z), factor x z, hinn]
  have h_c : ∑ i : Fin m, g * P₁ * (O z i) ^ 2 = ∑ i : Fin m, g * P₁ * z i ^ 2 := by
    rw [← Finset.mul_sum, ← Finset.mul_sum, hn2]
  rw [h_a, h_b, h_c]

private lemma exists_blockwise_isometry_user1 {n₁ n₂ : ℕ} (hn₂_pos : 0 < n₂)
    (hn_lt : n₂ < n₁) (x : EuclideanSpace ℝ (Fin n₁)) :
    ∃ (O : EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₁))
      (u : EuclideanSpace ℝ (Fin n₁)),
      (∀ i : Fin n₁, (i : ℕ) < n₂ → u i ^ 2 = ‖prefixVec hn_lt.le x‖ ^ 2 / (n₂ : ℝ)) ∧
      (∀ i : Fin n₁, n₂ ≤ (i : ℕ) →
        u i ^ 2 = ‖suffixVec hn_lt.le x‖ ^ 2 / ((n₁ - n₂ : ℕ) : ℝ)) ∧
      ∀ (h₁ P_bar P₁ : ℝ), 0 ≤ h₁ → 0 ≤ P_bar → 0 ≤ P₁ →
        ∀ z : EuclideanSpace ℝ (Fin n₁),
          (∑ i : Fin n₁, awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (x i)
            (Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x i + z i)) =
          ∑ i : Fin n₁, awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (u i)
            (Real.sqrt (user1NormGain h₁ P_bar n₂ i) * u i + (O z) i) := by
  have hn : n₂ ≤ n₁ := hn_lt.le
  have hdiff_pos : 0 < n₁ - n₂ := Nat.sub_pos_of_lt hn_lt
  rcases exists_linearIsometryEquiv_const_coord hn₂_pos (prefixVec hn x) with
    ⟨O₁, u₁, hO₁x, hu₁_coord⟩
  rcases exists_linearIsometryEquiv_const_coord hdiff_pos (suffixVec hn x) with
    ⟨O₂, u₂, hO₂x, hu₂_coord⟩
  let oFun : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) :=
    fun v ↦ joinVec hn (O₁ (prefixVec hn v)) (O₂ (suffixVec hn v))
  let oInv : EuclideanSpace ℝ (Fin n₁) → EuclideanSpace ℝ (Fin n₁) :=
    fun v ↦ joinVec hn (O₁.symm (prefixVec hn v)) (O₂.symm (suffixVec hn v))
  have ho_norm : ∀ v : EuclideanSpace ℝ (Fin n₁), ‖oFun v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖oFun v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sq_eq_prefixVec_add_suffixVec hn (oFun v),
        norm_sq_eq_prefixVec_add_suffixVec hn v]
      dsimp only [oFun]
      rw [prefixVec_joinVec, suffixVec_joinVec, O₁.norm_map, O₂.norm_map]
    nlinarith [norm_nonneg (oFun v), norm_nonneg v]
  let O : EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₁) :=
    { toFun := oFun
      invFun := oInv
      map_add' := fun v w ↦ by
        have hp : prefixVec hn (v + w) = prefixVec hn v + prefixVec hn w := by ext j; rfl
        have hs : suffixVec hn (v + w) = suffixVec hn v + suffixVec hn w := by ext k; rfl
        dsimp only [oFun]
        rw [hp, hs, map_add, map_add]
        ext i
        by_cases hi : (i : ℕ) < n₂
        · have hij : i = Fin.castLE hn ⟨i.1, hi⟩ := Fin.ext rfl
          rw [hij, joinVec_apply]
          simp [hi, joinVec_apply]
        · have hik : i = ⟨n₂ + (i.1 - n₂), Nat.lt_of_lt_of_eq (by omega) rfl⟩ :=
            Fin.ext (by dsimp; omega)
          have hnot : ¬ (n₂ + (i.1 - n₂) < n₂) := by omega
          rw [hik, joinVec_apply]
          simp [hnot, PiLp.add_apply, joinVec_apply]
      map_smul' := fun c v ↦ by
        have hp : prefixVec hn (c • v) = c • prefixVec hn v := by ext j; rfl
        have hs : suffixVec hn (c • v) = c • suffixVec hn v := by ext k; rfl
        dsimp only [oFun]
        rw [hp, hs, map_smul, map_smul]
        ext i
        by_cases hi : (i : ℕ) < n₂
        · simp [joinVec_apply, hi]
        · have hnot : ¬ ((i : ℕ) < n₂) := hi
          simp [joinVec_apply, hnot]
      left_inv := fun v ↦ by
        dsimp only [oFun, oInv]
        rw [prefixVec_joinVec, suffixVec_joinVec, O₁.symm_apply_apply, O₂.symm_apply_apply,
          joinVec_prefix_suffix]
      right_inv := fun v ↦ by
        dsimp only [oFun, oInv]
        rw [prefixVec_joinVec, suffixVec_joinVec, O₁.apply_symm_apply, O₂.apply_symm_apply,
          joinVec_prefix_suffix]
      norm_map' := ho_norm }
  let u : EuclideanSpace ℝ (Fin n₁) := joinVec hn u₁ u₂
  refine ⟨O, u, ?_, ?_, ?_⟩
  · intro i hi
    have hij : i = Fin.castLE hn ⟨i.1, hi⟩ := Fin.ext rfl
    have hui : u i = u₁ ⟨i.1, hi⟩ := by
      have hsub : u (Fin.castLE hn ⟨i.1, hi⟩) = u₁ ⟨i.1, hi⟩ := by
        dsimp only [u]; rw [joinVec_apply]; simp [hi]
      exact (congrArg u hij).trans hsub
    rw [hui, hu₁_coord]
  · intro i hi
    have hnot : ¬ ((i : ℕ) < n₂) := not_lt.mpr hi
    have hui : u i = u₂ ⟨i.1 - n₂, by omega⟩ := by
      dsimp only [u]; rw [joinVec_apply]; simp [hnot]
    rw [hui, hu₂_coord]
  · intro h₁ P_bar P₁ hh₁ hP hP₁ z
    have hg₁_nn : 0 ≤ user1EffGain h₁ P_bar := by rw [user1EffGain_def]; positivity
    have hsplit_fin : ∀ f : Fin n₁ → ℝ,
        ∑ i : Fin n₁, f i =
          (∑ j : Fin n₂, f (Fin.castLE hn j)) +
          ∑ k : Fin (n₁ - n₂), f ⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
            (Nat.add_sub_cancel' hn)⟩ := by
      intro f
      let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
      rw [← Fintype.sum_equiv fEquiv (fun s ↦ f (fEquiv s)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
      congr 1
    rw [hsplit_fin, hsplit_fin]
    congr 1
    · have hg_pref : ∀ j : Fin n₂,
          user1NormGain h₁ P_bar n₂ (Fin.castLE hn j) = user1EffGain h₁ P_bar := fun j ↦ by
        rw [user1NormGain_def]; simp [j.isLt]
      have hu_pref : ∀ j : Fin n₂, u (Fin.castLE hn j) = u₁ j := fun j ↦ by
        dsimp only [u]; simp [joinVec_apply, j.isLt]
      have hOz_pref : ∀ j : Fin n₂, (O z) (Fin.castLE hn j) = (O₁ (prefixVec hn z)) j :=
        fun j ↦ by change oFun z (Fin.castLE hn j) = _; simp [oFun, joinVec_apply, j.isLt]
      simp_rw [hg_pref, hu_pref, hOz_pref]
      exact (awgnSingleInfoDensity_sum_orthog_eq hg₁_nn hP₁ O₁ hO₁x (prefixVec hn z)).symm.symm
    · have hg_suff : ∀ k : Fin (n₁ - n₂),
          user1NormGain h₁ P_bar n₂ ⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
            (Nat.add_sub_cancel' hn)⟩ = h₁ := fun k ↦ by
        have hk : ¬ ((⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
            (Nat.add_sub_cancel' hn)⟩ : Fin n₁) : ℕ) < n₂ := by simp
        rw [user1NormGain_def]; simp [hk]
      have hu_suff : ∀ k : Fin (n₁ - n₂),
          u ⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
            (Nat.add_sub_cancel' hn)⟩ = u₂ k := fun k ↦ by
        have hk : ¬ (n₂ + k.1 < n₂) := by omega
        dsimp only [u]; rw [joinVec_apply]; simp [hk]
      have hOz_suff : ∀ k : Fin (n₁ - n₂),
          (O z) ⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
            (Nat.add_sub_cancel' hn)⟩ = (O₂ (suffixVec hn z)) k := fun k ↦ by
        have hk : ¬ (n₂ + k.1 < n₂) := by omega
        change oFun z ⟨n₂ + k.1, _⟩ = _
        dsimp only [oFun]; rw [joinVec_apply]; simp [hk]
      simp_rw [hg_suff, hu_suff, hOz_suff]
      exact awgnSingleInfoDensity_sum_orthog_eq hh₁ hP₁ O₂ hO₂x (suffixVec hn z)

/-- Additive coordinate decomposition of User 1's modified information density
(`\eqref{eq:rx1_info_density}`). -/
theorem user1_infoDensity_eq_sum {h₁ P_bar P₁ : ℝ} (hh₁ : 0 ≤ h₁) (hP : 0 ≤ P_bar)
    (hP₁ : 0 ≤ P₁) (n₁ n₂ : ℕ) (x y : EuclideanSpace ℝ (Fin n₁)) :
    infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂) (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y =
      ∑ i : Fin n₁, awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (x i) (y i) := by
  have hg_nn : ∀ i : Fin n₁, 0 ≤ user1NormGain h₁ P_bar n₂ i := fun i ↦ by
    rw [user1NormGain_def, user1EffGain_def]; split_ifs <;> positivity
  have hv_ne : ∀ i : Fin n₁, Real.toNNReal (1 + user1NormGain h₁ P_bar n₂ i * P₁) ≠ 0 :=
    fun i ↦ (Real.toNNReal_pos.mpr (by have := mul_nonneg (hg_nn i) hP₁; linarith)).ne'
  rw [infoDensityBase2_def, user1EffDensity_def, user1EffRefDensity_def,
    ← Finset.prod_div_distrib]
  have hpos : ∀ i ∈ (Finset.univ : Finset (Fin n₁)),
      awgnDensity (user1NormGain h₁ P_bar n₂ i) (x i) (y i) /
        awgnRefDensity (user1NormGain h₁ P_bar n₂ i) P₁ (y i) ≠ 0 := fun i _ ↦
    (div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
      (gaussianPDFReal_pos _ _ _ (hv_ne i))).ne'
  rw [Real.logb_prod Finset.univ _ hpos]
  rfl

/-- Berry–Esseen CDF error constant for User 1's effective channel over composite shell inputs. -/
@[expose] def user1OutageConst (h₁ P_bar P₁ : ℝ) : ℝ :=
  let g₁ := user1EffGain h₁ P_bar
  27 * (4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + g₁ * P₁))) ^ 3 *
      (32 * (h₁ * P₁) ^ ((3 : ℝ) / 2) + 16 * h₁ ^ 3 * P₁ ^ 3)) /
    (Real.sqrt (shellDisp (g₁ * P₁))) ^ 3

/-- Defining formula for `user1OutageConst`. -/
theorem user1OutageConst_def (h₁ P_bar P₁ : ℝ) :
    user1OutageConst h₁ P_bar P₁ =
      27 * (4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + user1EffGain h₁ P_bar * P₁))) ^ 3 *
          (32 * (h₁ * P₁) ^ ((3 : ℝ) / 2) + 16 * h₁ ^ 3 * P₁ ^ 3)) /
        (Real.sqrt (shellDisp (user1EffGain h₁ P_bar * P₁))) ^ 3 := rfl

/-- Nonnegativity of `user1OutageConst`. -/
theorem user1OutageConst_nonneg {h₁ P_bar P₁ : ℝ} (hh₁ : 0 ≤ h₁) (hP : 0 ≤ P_bar) (hP₁ : 0 ≤ P₁) :
    0 ≤ user1OutageConst h₁ P_bar P₁ := by
  have hlog : 0 ≤ Real.logb 2 (Real.exp 1) :=
    (Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)).le
  rw [user1OutageConst_def, user1EffGain_def]
  positivity

/-- Explicit exponential-tail confusion constant `B₂` for User 1's effective channel. -/
@[expose] def user1ConfusionConst (h₁ P_bar P₁ : ℝ) : ℝ :=
  2 / (Real.sqrt (2 * Real.pi) * Real.sqrt (shellDisp (user1EffGain h₁ P_bar * P₁))) +
    4 * user1OutageConst h₁ P_bar P₁

/-- Defining formula for `user1ConfusionConst`. -/
theorem user1ConfusionConst_def (h₁ P_bar P₁ : ℝ) :
    user1ConfusionConst h₁ P_bar P₁ =
      2 / (Real.sqrt (2 * Real.pi) * Real.sqrt (shellDisp (user1EffGain h₁ P_bar * P₁))) +
        4 * user1OutageConst h₁ P_bar P₁ := rfl

/-- Nonnegativity of `user1ConfusionConst`. -/
theorem user1ConfusionConst_nonneg {h₁ P_bar P₁ : ℝ} (hh₁ : 0 ≤ h₁) (hP : 0 ≤ P_bar)
    (hP₁ : 0 ≤ P₁) :
    0 ≤ user1ConfusionConst h₁ P_bar P₁ := by
  have hc := user1OutageConst_nonneg hh₁ hP hP₁
  dsimp only [user1ConfusionConst]
  positivity

/-- Uniform Berry–Esseen outage and confusion bounds for User 1 on every composite shell codeword
`x ∈ compositeShellSet n₂ n₁ hn P₁`:
with `μ₁ = n₂ C(g₁ P₁) + (n₁ - n₂) C(h₁ P₁)` and `V₁ = n₂ V(g₁ P₁) + (n₁ - n₂) V(h₁ P₁)`,
1. `V₁ > 0`;
2. for every threshold `γ₁ > 0`, the outage probability satisfies
   `P_{Y₁|x}[ĩ(x; Y₁) ≤ log₂ γ₁] ≤ Q((μ₁ - log₂ γ₁) / √V₁) + user1OutageConst / √n₁`;
3. for every threshold `γ₁ > 0`, the confusion probability satisfies
   `Q_{Y₁}[ĩ(x; Ȳ₁) > log₂ γ₁] ≤ user1ConfusionConst / (γ₁ √n₁)`. -/
theorem user1_outage_confusion_bounds {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) (hn : n₂ ≤ n₁)
    {h₁ P_bar P₁ : ℝ} (hh₁ : 0 < h₁) (hP : 0 ≤ P_bar) (hP₁ : 0 < P₁)
    {x : EuclideanSpace ℝ (Fin n₁)} (hx : x ∈ compositeShellSet n₂ n₁ hn P₁) (γ₁ : ℝ)
    (hγ₁ : 0 < γ₁) :
    let g₁ := user1EffGain h₁ P_bar
    let μ₁ := (n₂ : ℝ) * gaussianCap (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁)
    let V₁ := (n₂ : ℝ) * shellDisp (g₁ * P₁) + ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)
    0 < V₁ ∧
      (user1EffKernel h₁ P_bar n₁ n₂ x).real
        {y | infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
          (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y ≤ Real.logb 2 γ₁} ≤
        gaussianQ ((μ₁ - Real.logb 2 γ₁) / Real.sqrt V₁) +
          user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁ ∧
      (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂).real
        {y | Real.logb 2 γ₁ < infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
          (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y} ≤
        user1ConfusionConst h₁ P_bar P₁ / (γ₁ * Real.sqrt n₁) := by
  dsimp only
  have hn₁_pos_nat : 0 < n₁ := hn₂.trans hn
  have hn₁_pos : (0 : ℝ) < n₁ := Nat.cast_pos.mpr hn₁_pos_nat
  have hn₂_pos : (0 : ℝ) < n₂ := Nat.cast_pos.mpr hn₂
  have hg₁_pos : 0 < user1EffGain h₁ P_bar := by rw [user1EffGain_def]; positivity
  have hg₁_le : user1EffGain h₁ P_bar ≤ h₁ := by
    rw [user1EffGain_def]
    exact div_le_self hh₁.le (by have := mul_nonneg hh₁.le hP; linarith)
  have hlog : 0 < Real.logb 2 (Real.exp 1) :=
    Real.logb_pos one_lt_two (Real.one_lt_exp_iff.mpr zero_lt_one)
  have hV_g₁ : 0 < shellDisp (user1EffGain h₁ P_bar * P₁) :=
    shellDisp_pos (mul_pos hg₁_pos hP₁)
  have hV_h₁ : 0 ≤ shellDisp (h₁ * P₁) := shellDisp_nonneg (mul_pos hh₁ hP₁).le
  have hV₁_pos : 0 < (n₂ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) +
      ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁) := by positivity
  have hV₁_ge : (n₁ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) ≤
      (n₂ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁) := by
    have hmono : shellDisp (user1EffGain h₁ P_bar * P₁) ≤ shellDisp (h₁ * P₁) :=
      monotoneOn_shellDisp (mul_pos hg₁_pos hP₁).le (mul_pos hh₁ hP₁).le (by gcongr)
    have hadd_n : (n₁ : ℝ) = (n₂ : ℝ) + ((n₁ - n₂ : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_sub_cancel' hn).symm
    rw [hadd_n, add_mul]
    nlinarith [show (0 : ℝ) ≤ ((n₁ - n₂ : ℕ) : ℝ) from Nat.cast_nonneg _]
  have hx_pref : ‖prefixVec hn x‖ ^ 2 = (n₂ : ℝ) * P₁ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (mem_compositeShellSet_iff.mp hx).1
  have hx_suff : ‖suffixVec hn x‖ ^ 2 = ((n₁ - n₂ : ℕ) : ℝ) * P₁ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact (mem_compositeShellSet_iff.mp hx).2
  have hex_O : ∃ (O : EuclideanSpace ℝ (Fin n₁) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n₁))
      (u : EuclideanSpace ℝ (Fin n₁)),
      (∀ i : Fin n₁, u i ^ 2 = P₁) ∧
      ∀ z : EuclideanSpace ℝ (Fin n₁),
        (∑ i : Fin n₁, awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (x i)
          (Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x i + z i)) =
        ∑ i : Fin n₁, awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (u i)
          (Real.sqrt (user1NormGain h₁ P_bar n₂ i) * u i + (O z) i) := by
    rcases eq_or_lt_of_le hn with rfl | hn_lt
    · rcases exists_linearIsometryEquiv_const_coord hn₂ x with ⟨O, u, hOx, hu_coord⟩
      have hx_norm : ‖x‖ ^ 2 = (n₂ : ℝ) * P₁ := by
        have hpx : prefixVec (le_refl n₂) x = x := by ext j; rw [prefixVec_apply]; rfl
        rwa [← hpx]
      refine ⟨O, u, fun i ↦ by rw [hu_coord i, hx_norm, mul_div_cancel_left₀ _ hn₂_pos.ne'], ?_⟩
      intro z
      have hgain : ∀ i : Fin n₂, user1NormGain h₁ P_bar n₂ i = user1EffGain h₁ P_bar := fun i ↦ by
        rw [user1NormGain_def]; simp [i.isLt]
      simp_rw [hgain]
      exact awgnSingleInfoDensity_sum_orthog_eq hg₁_pos.le hP₁.le O hOx z
    · have hdiff_pos : (0 : ℝ) < (n₁ - n₂ : ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn_lt)
      rcases exists_blockwise_isometry_user1 hn₂ hn_lt x with ⟨O, u, hu_pref, hu_suff, hinv⟩
      refine ⟨O, u, fun i ↦ ?_, fun z ↦ hinv h₁ P_bar P₁ hh₁.le hP hP₁.le z⟩
      by_cases hi : (i : ℕ) < n₂
      · rw [hu_pref i hi, hx_pref, mul_div_cancel_left₀ _ hn₂_pos.ne']
      · rw [hu_suff i (not_lt.mp hi), hx_suff, mul_div_cancel_left₀ _ hdiff_pos.ne']
  rcases hex_O with ⟨O, u, hu_sq, hsum_inv⟩
  have hlaw_x : user1EffKernel h₁ P_bar n₁ n₂ x =
      (stdGaussian (EuclideanSpace ℝ (Fin n₁))).map
        (fun z : EuclideanSpace ℝ (Fin n₁) ↦
          WithLp.toLp 2 fun i : Fin n₁ ↦
            Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x i + z i) := by
    rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (WithLp.measurable_toLp 2 _)]
    have hprod_map : (Measure.pi fun i : Fin n₁ ↦
        (awgnSingleKernel (user1NormGain h₁ P_bar n₂ i)).comap
          (fun x' : EuclideanSpace ℝ (Fin n₁) ↦ x' i)
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)) x) =
        (Measure.pi fun _ : Fin n₁ ↦ gaussianReal 0 1).map
          (fun w : Fin n₁ → ℝ ↦ fun i : Fin n₁ ↦
            Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x i + w i) := by
      refine Measure.pi_eq fun t ht ↦ ?_
      have hmeas_shift : Measurable (fun w : Fin n₁ → ℝ ↦ fun i : Fin n₁ ↦
          Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x i + w i) :=
        measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i)
      rw [Measure.map_apply hmeas_shift (MeasurableSet.univ_pi ht)]
      have hpre_pi : (fun w : Fin n₁ → ℝ ↦ fun i : Fin n₁ ↦
          Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x i + w i) ⁻¹' Set.pi Set.univ t =
          Set.pi Set.univ (fun i : Fin n₁ ↦
            (fun z ↦ Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x i + z) ⁻¹' t i) := by
        ext w; simp [Set.mem_pi]
      rw [hpre_pi, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Kernel.comap_apply, awgnSingleKernel_apply,
        ← Measure.map_apply (measurable_const_add _) (ht i),
        gaussianReal_map_const_add, zero_add]
    have hshift_meas : Measurable (fun w : Fin n₁ → ℝ ↦ fun i : Fin n₁ ↦
        Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x i + w i) :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.add (measurable_pi_apply i)
    rw [user1EffKernel_def, Kernel.map_apply _ (WithLp.measurable_toLp 2 _),
      kernelPi_apply, hprod_map, Measure.map_map (WithLp.measurable_toLp 2 _) hshift_meas]
    rfl
  have hmeas_sum_u : Measurable (fun z : EuclideanSpace ℝ (Fin n₁) ↦
      ∑ i : Fin n₁, awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (u i)
        (Real.sqrt (user1NormGain h₁ P_bar n₂ i) * u i + z i)) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_awgnSingleInfoDensity _ P₁ (u i)).comp
        ((measurable_const_add _).comp
          ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
  have hmeas_block : Measurable (fun y : EuclideanSpace ℝ (Fin n₁) ↦
      infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂) (user1EffRefDensity h₁ P_bar P₁ n₁ n₂)
        x y) := by
    have heq : (fun y : EuclideanSpace ℝ (Fin n₁) ↦
        infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂) (user1EffRefDensity h₁ P_bar P₁ n₁ n₂)
          x y) =
        fun y ↦ ∑ i : Fin n₁,
          awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (x i) (y i) :=
      funext (user1_infoDensity_eq_sum hh₁.le hP hP₁.le n₁ n₂ x)
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_awgnSingleInfoDensity _ P₁ (x i)).comp
        ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _))
  let μ_Pi : Measure (Fin n₁ → ℝ) := Measure.pi (fun _ : Fin n₁ ↦ gaussianReal 0 1)
  let Z : ℕ → (Fin n₁ → ℝ) → ℝ := fun j w ↦
    if hj : j < n₁ then
      awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) P₁ (u ⟨j, hj⟩)
        (Real.sqrt (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + w ⟨j, hj⟩)
    else 0
  have hmeas_Z : ∀ j, Measurable (Z j) := fun j ↦ by
    dsimp only [Z]
    split_ifs with hj
    · exact (measurable_awgnSingleInfoDensity _ P₁ _).comp
        ((measurable_const_add _).comp (measurable_pi_apply (⟨j, hj⟩ : Fin n₁)))
    · exact measurable_const
  have hprob_eq : ∀ t : ℝ, (user1EffKernel h₁ P_bar n₁ n₂ x).real
      {y | infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
        (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y ≤ t} =
      μ_Pi.real {w : Fin n₁ → ℝ | (∑ j ∈ Finset.range n₁, Z j w) ≤ t} := by
    intro t
    have hstep1 : (user1EffKernel h₁ P_bar n₁ n₂ x).real
        {y | infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
          (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y ≤ t} =
        (stdGaussian (EuclideanSpace ℝ (Fin n₁))).real
          {z | (∑ i : Fin n₁, awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (u i)
            (Real.sqrt (user1NormGain h₁ P_bar n₂ i) * u i + z i)) ≤ t} := by
      rw [hlaw_x, measureReal_def,
        Measure.map_apply (by fun_prop) (measurableSet_le hmeas_block measurable_const)]
      have hpre : (fun z : EuclideanSpace ℝ (Fin n₁) ↦
          WithLp.toLp 2 fun i : Fin n₁ ↦
            Real.sqrt (user1NormGain h₁ P_bar n₂ i) * x i + z i) ⁻¹'
          {y | infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
            (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y ≤ t} =
          O ⁻¹' {z | (∑ i : Fin n₁, awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (u i)
            (Real.sqrt (user1NormGain h₁ P_bar n₂ i) * u i + z i)) ≤ t} := by
        ext z
        simp only [Set.mem_preimage, Set.mem_ofPred_eq,
          user1_infoDensity_eq_sum hh₁.le hP hP₁.le, hsum_inv z]
      rw [hpre, ← Measure.map_apply O.continuous.measurable
        (measurableSet_le hmeas_sum_u measurable_const), stdGaussian_map O, measureReal_def]
    rw [hstep1, ← map_pi_eq_stdGaussian, measureReal_def,
      Measure.map_apply (WithLp.measurable_toLp 2 _)
        (measurableSet_le hmeas_sum_u measurable_const), measureReal_def]
    congr 2
    refine Set.ext fun w ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsum_eq : (∑ i : Fin n₁, awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ i) P₁ (u i)
        (Real.sqrt (user1NormGain h₁ P_bar n₂ i) * u i + w i)) =
        ∑ j ∈ Finset.range n₁, Z j w := by
      rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ Z j w) n₁]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Z, i.isLt]
    rw [hsum_eq]
  have hindZ : iIndepFun ((Finset.range n₁).restrict Z) μ_Pi := by
    have hcoord : iIndepFun (fun i : Fin n₁ ↦ fun w : Fin n₁ → ℝ ↦ w i) μ_Pi :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    let emb : Finset.range n₁ ↪ Fin n₁ :=
      ⟨fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩, fun a b h ↦ Subtype.ext (Fin.mk.inj h)⟩
    have hsub := hcoord.precomp emb.injective
    have heq : (Finset.range n₁).restrict Z =
        fun j : Finset.range n₁ ↦
          (fun z : ℝ ↦
            awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ (emb j)) P₁ (u (emb j))
              (Real.sqrt (user1NormGain h₁ P_bar n₂ (emb j)) * u (emb j) + z)) ∘
            (fun w : Fin n₁ → ℝ ↦ w (emb j)) := by
      ext j w
      have hj : j.1 < n₁ := Finset.mem_range.mp j.2
      have hemb : emb j = ⟨j.1, hj⟩ := rfl
      change Z j.1 w = awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ (emb j)) P₁ (u (emb j))
        (Real.sqrt (user1NormGain h₁ P_bar n₂ (emb j)) * u (emb j) + w (emb j))
      rw [hemb]; simp [Z, hj]
    rw [heq]
    exact hsub.comp _ fun j ↦
      (measurable_awgnSingleInfoDensity _ P₁ _).comp (measurable_const_add _)
  have hg_bounds : ∀ i : Fin n₁,
      user1EffGain h₁ P_bar ≤ user1NormGain h₁ P_bar n₂ i ∧ user1NormGain h₁ P_bar n₂ i ≤ h₁ :=
    fun i ↦ by
      rw [user1NormGain_def]
      split_ifs <;> [exact ⟨le_rfl, hg₁_le⟩; exact ⟨hg₁_le, le_rfl⟩]
  have hmean_j : ∀ j (hj : j < n₁), ∫ w, Z j w ∂μ_Pi =
      gaussianCap (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ * P₁) := fun j hj ↦ by
    have hg_nn : 0 ≤ user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ :=
      hg₁_pos.le.trans (hg_bounds ⟨j, hj⟩).1
    have hmp := measurePreserving_eval (fun _ : Fin n₁ ↦ gaussianReal 0 1) ⟨j, hj⟩
    let f₁ : ℝ → ℝ := fun z ↦
      awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) P₁ (u ⟨j, hj⟩)
        (Real.sqrt (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z)
    have hcomp_eq : Z j = f₁ ∘ Function.eval ⟨j, hj⟩ := by ext w; simp [Z, hj, f₁]
    have hmap_int : ∫ z, f₁ z ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (f₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact ((measurable_awgnSingleInfoDensity _ P₁ _).comp
          (measurable_const_add _)).aestronglyMeasurable)
    rw [hcomp_eq, ← hmap_int, hmp.map_eq, awgnSingleInfoDensity_mean hg_nn hP₁.le _,
      hu_sq ⟨j, hj⟩, sub_self, mul_zero, add_zero]
  have hvar_j : ∀ j (hj : j < n₁), ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi =
      shellDisp (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ * P₁) := fun j hj ↦ by
    have hg_nn : 0 ≤ user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ :=
      hg₁_pos.le.trans (hg_bounds ⟨j, hj⟩).1
    have hmp := measurePreserving_eval (fun _ : Fin n₁ ↦ gaussianReal 0 1) ⟨j, hj⟩
    rw [hmean_j j hj]
    let f₂ : ℝ → ℝ := fun z ↦
      (awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) P₁ (u ⟨j, hj⟩)
        (Real.sqrt (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z) -
        (∫ z', awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) P₁ (u ⟨j, hj⟩)
          (Real.sqrt (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z')
          ∂gaussianReal 0 1)) ^ 2
    have hcomp_eq : (fun w : Fin n₁ → ℝ ↦
        (Z j w - gaussianCap (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ * P₁)) ^ 2) =
        f₂ ∘ Function.eval ⟨j, hj⟩ := by
      ext w
      simp only [f₂, Z, hj, ↓reduceDIte, Function.comp_apply, Function.eval,
        awgnSingleInfoDensity_mean hg_nn hP₁.le, hu_sq ⟨j, hj⟩, sub_self, mul_zero, add_zero]
    have hmap_int : ∫ x, f₂ x ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (f₂ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by
          rw [hmp.map_eq]
          exact (((measurable_awgnSingleInfoDensity _ P₁ _).comp
            (measurable_const_add _)).sub_const _).pow_const 2 |>.aestronglyMeasurable)
    rw [hcomp_eq, ← hmap_int, hmp.map_eq, awgnSingleInfoDensity_variance hg_nn hP₁.le _,
      hu_sq ⟨j, hj⟩, shellDisp_def]
    have h1gP : (1 + user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ * P₁) ^ 2 ≠ 0 := by
      have := mul_nonneg hg_nn hP₁.le; positivity
    field_simp
    ring
  let C₃ : ℝ := 4 * (Real.logb 2 (Real.exp 1) / (2 * (1 + user1EffGain h₁ P_bar * P₁))) ^ 3 *
    (32 * (h₁ * P₁) ^ ((3 : ℝ) / 2) + 16 * h₁ ^ 3 * P₁ ^ 3)
  have h3_j : ∀ j < n₁, Integrable (fun w ↦ |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3) μ_Pi ∧
      (∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤ C₃ := fun j hj ↦ by
    have hg_nn : 0 ≤ user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ :=
      hg₁_pos.le.trans (hg_bounds ⟨j, hj⟩).1
    have hg_ge : user1EffGain h₁ P_bar ≤ user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ := (hg_bounds ⟨j, hj⟩).1
    have hg_le : user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ ≤ h₁ := (hg_bounds ⟨j, hj⟩).2
    have hmp := measurePreserving_eval (fun _ : Fin n₁ ↦ gaussianReal 0 1) ⟨j, hj⟩
    rw [hmean_j j hj]
    let g₁ : ℝ → ℝ := fun z ↦
      |awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) P₁ (u ⟨j, hj⟩)
        (Real.sqrt (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z) -
        (∫ z', awgnSingleInfoDensity (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) P₁ (u ⟨j, hj⟩)
          (Real.sqrt (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) * u ⟨j, hj⟩ + z')
          ∂gaussianReal 0 1)| ^ 3
    have hg₁_int : Integrable g₁ (gaussianReal 0 1) :=
      integrable_awgnSingleInfoDensity_centered_cube hg_nn hP₁.le hP₁.le (hu_sq ⟨j, hj⟩).le
    have hcomp_eq : (fun w : Fin n₁ → ℝ ↦
        |Z j w - gaussianCap (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ * P₁)| ^ 3) =
        g₁ ∘ Function.eval ⟨j, hj⟩ := by
      ext w
      simp only [g₁, Z, hj, ↓reduceDIte, Function.comp_apply, Function.eval,
        awgnSingleInfoDensity_mean hg_nn hP₁.le, hu_sq ⟨j, hj⟩, sub_self, mul_zero, add_zero]
    have hmap_int : ∫ x, g₁ x ∂(μ_Pi.map (Function.eval ⟨j, hj⟩)) =
        ∫ w, (g₁ ∘ Function.eval ⟨j, hj⟩) w ∂μ_Pi :=
      integral_map hmp.measurable.aemeasurable
        (by rw [hmp.map_eq]; exact hg₁_int.aestronglyMeasurable)
    refine ⟨?_, ?_⟩
    · rw [hcomp_eq]; exact hmp.integrable_comp_of_integrable hg₁_int
    · rw [hcomp_eq, ← hmap_int, hmp.map_eq]
      refine (awgnSingleInfoDensity_third_moment_le hg_nn hP₁.le hP₁.le
        (hu_sq ⟨j, hj⟩).le).trans ?_
      dsimp only [C₃]
      have hden_le : Real.logb 2 (Real.exp 1) / (2 * (1 + user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ * P₁)) ≤
          Real.logb 2 (Real.exp 1) / (2 * (1 + user1EffGain h₁ P_bar * P₁)) := by
        refine div_le_div_of_nonneg_left hlog.le (by positivity) ?_
        have := mul_le_mul_of_nonneg_right hg_ge hP₁.le
        linarith
      have hnum_le : 32 * (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ * P₁) ^ ((3 : ℝ) / 2) +
          16 * (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) ^ 3 * P₁ ^ 3 ≤
          32 * (h₁ * P₁) ^ ((3 : ℝ) / 2) + 16 * h₁ ^ 3 * P₁ ^ 3 := by
        have hr1 : (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩ * P₁) ^ ((3 : ℝ) / 2) ≤
            (h₁ * P₁) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow (mul_nonneg hg_nn hP₁.le) (mul_le_mul_of_nonneg_right hg_le hP₁.le)
            (by norm_num)
        have hr2 : (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) ^ 3 ≤ h₁ ^ 3 :=
          pow_le_pow_left₀ hg_nn hg_le 3
        have hp3 : 0 ≤ P₁ ^ 3 := pow_nonneg hP₁.le 3
        have hr2' : 16 * (user1NormGain h₁ P_bar n₂ ⟨j, hj⟩) ^ 3 * P₁ ^ 3 ≤
            16 * h₁ ^ 3 * P₁ ^ 3 := by gcongr
        linarith
      gcongr
  have hsplit_fin : ∀ f : Fin n₁ → ℝ,
      ∑ i : Fin n₁, f i =
        (∑ j : Fin n₂, f (Fin.castLE hn j)) +
        ∑ k : Fin (n₁ - n₂), f ⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
          (Nat.add_sub_cancel' hn)⟩ := by
    intro f
    let fEquiv : Fin n₂ ⊕ Fin (n₁ - n₂) ≃ Fin n₁ :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hn))
    rw [← Fintype.sum_equiv fEquiv (fun s ↦ f (fEquiv s)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
    congr 1
  have hμ_eq : (∑ j ∈ Finset.range n₁, ∫ w, Z j w ∂μ_Pi) =
      (n₂ : ℝ) * gaussianCap (user1EffGain h₁ P_bar * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fun i : Fin n₁ ↦ hmean_j i.1 i.2]
    rw [hsplit_fin]
    have hg1 : ∀ j : Fin n₂,
        user1NormGain h₁ P_bar n₂ (Fin.castLE hn j) = user1EffGain h₁ P_bar := fun j ↦ by
      rw [user1NormGain_def]; simp [j.isLt]
    have hg2 : ∀ k : Fin (n₁ - n₂),
        user1NormGain h₁ P_bar n₂ ⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
          (Nat.add_sub_cancel' hn)⟩ = h₁ := fun k ↦ by
      have hk : ¬ ((⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
          (Nat.add_sub_cancel' hn)⟩ : Fin n₁) : ℕ) < n₂ := by simp
      rw [user1NormGain_def]; simp [hk]
    simp_rw [hg1, hg2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hV_eq : (∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi) =
      (n₂ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) +
        ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [fun i : Fin n₁ ↦ hvar_j i.1 i.2]
    rw [hsplit_fin]
    have hg1 : ∀ j : Fin n₂,
        user1NormGain h₁ P_bar n₂ (Fin.castLE hn j) = user1EffGain h₁ P_bar := fun j ↦ by
      rw [user1NormGain_def]; simp [j.isLt]
    have hg2 : ∀ k : Fin (n₁ - n₂),
        user1NormGain h₁ P_bar n₂ ⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
          (Nat.add_sub_cancel' hn)⟩ = h₁ := fun k ↦ by
      have hk : ¬ ((⟨n₂ + k.1, Nat.lt_of_lt_of_eq (Nat.add_lt_add_left k.isLt n₂)
          (Nat.add_sub_cancel' hn)⟩ : Fin n₁) : ℕ) < n₂ := by simp
      rw [user1NormGain_def]; simp [hk]
    simp_rw [hg1, hg2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBE_rhs :
      27 * (∑ j ∈ Finset.range n₁, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
        (Real.sqrt (∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3 ≤
      user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁ := by
    have hsum3 : (∑ j ∈ Finset.range n₁, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) ≤
        (n₁ : ℝ) * C₃ := by
      calc ∑ j ∈ Finset.range n₁, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi
          ≤ ∑ _j ∈ Finset.range n₁, C₃ := Finset.sum_le_sum fun j hj ↦
            (h3_j j (Finset.mem_range.mp hj)).2
        _ = (n₁ : ℝ) * C₃ := by simp
    have hden : (Real.sqrt ((n₁ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁))) ^ 3 ≤
        (Real.sqrt (∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hV_eq ▸ hV₁_ge)) 3
    have hden_eq : (Real.sqrt ((n₁ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁))) ^ 3 =
        ((n₁ : ℝ) * Real.sqrt n₁) * (Real.sqrt (shellDisp (user1EffGain h₁ P_bar * P₁))) ^ 3 := by
      rw [Real.sqrt_mul hn₁_pos.le, mul_pow,
        show (Real.sqrt n₁) ^ 3 = (n₁ : ℝ) * Real.sqrt n₁ by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, Real.sq_sqrt hn₁_pos.le]]
    calc 27 * (∑ j ∈ Finset.range n₁, ∫ w, |Z j w - ∫ w', Z j w' ∂μ_Pi| ^ 3 ∂μ_Pi) /
          (Real.sqrt (∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi)) ^ 3
        ≤ 27 * ((n₁ : ℝ) * C₃) /
            (Real.sqrt ((n₁ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁))) ^ 3 := by gcongr
      _ = user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁ := by
          rw [hden_eq]; dsimp only [user1OutageConst, C₃]
          field_simp [hn₁_pos.ne', (Real.sqrt_pos.mpr hn₁_pos).ne',
            (Real.sqrt_pos.mpr hV_g₁).ne']
  have hCDF : ∀ u_thr : ℝ,
      |(user1EffKernel h₁ P_bar n₁ n₂ x).real
          {y | infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
            (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y ≤ u_thr} -
        gaussianQ (((n₂ : ℝ) * gaussianCap (user1EffGain h₁ P_bar * P₁) +
          ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁) - u_thr) /
          Real.sqrt ((n₂ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) +
            ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)))| ≤
      user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁ := fun u_thr ↦ by
    have hV_pos' : 0 < ∑ j ∈ Finset.range n₁, ∫ w, (Z j w - ∫ w', Z j w' ∂μ_Pi) ^ 2 ∂μ_Pi := by
      rw [hV_eq]; exact hV₁_pos
    have hBE := berryEsseen_sum_le_bounds Z (fun j _ ↦ hmeas_Z j)
      hindZ (fun j hj ↦ (h3_j j hj).1) hV_pos' u_thr
    rw [hprob_eq u_thr]
    have hle := hBE.trans hBE_rhs
    rwa [hμ_eq, hV_eq] at hle
  refine ⟨hV₁_pos, ?_, ?_⟩
  · have h1 := (abs_sub_le_iff.mp (hCDF (Real.logb 2 γ₁))).1
    linarith
  · have : IsProbabilityMeasure (user1EffKernel h₁ P_bar n₁ n₂ x) := inferInstance
    have : IsProbabilityMeasure (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂) := inferInstance
    have hg_nn : ∀ i : Fin n₁, 0 ≤ user1NormGain h₁ P_bar n₂ i := fun i ↦
      hg₁_pos.le.trans (hg_bounds i).1
    have hv_ne : ∀ i : Fin n₁, Real.toNNReal (1 + user1NormGain h₁ P_bar n₂ i * P₁) ≠ 0 :=
      fun i ↦ (Real.toNNReal_pos.mpr (by have := mul_nonneg (hg_nn i) hP₁.le; linarith)).ne'
    have hE_meas : MeasurableSet
        {y : EuclideanSpace ℝ (Fin n₁) | Real.logb 2 γ₁ <
          infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
            (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y} :=
      measurableSet_lt measurable_const hmeas_block
    have hQ_eq : (user1EffRefMeasure h₁ P_bar P₁ n₁ n₂).real
        {y | Real.logb 2 γ₁ < infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
          (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y} =
        ∫ y in {y | Real.logb 2 γ₁ < infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
          (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y},
          (2 : ℝ) ^ (-infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
            (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y) ∂(user1EffKernel h₁ P_bar n₁ n₂ x) := by
      symm
      exact setIntegral_two_rpow_neg_infoDensityBase2
        (p := user1EffDensity h₁ P_bar n₁ n₂) (q := user1EffRefDensity h₁ P_bar P₁ n₁ n₂)
        (fun x' ↦ Finset.measurable_prod Finset.univ fun i _ ↦
          (measurable_gaussianPDFReal _ _).comp
            ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
        (Finset.measurable_prod Finset.univ fun i _ ↦
          (measurable_gaussianPDFReal _ _).comp
            ((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 _)))
        (fun x' y ↦ Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos _ _ _ one_ne_zero)
        (fun y ↦ Finset.prod_pos fun i _ ↦ gaussianPDFReal_pos _ _ _ (hv_ne i))
        (user1EffKernel_eq_withDensity h₁ P_bar n₁ n₂)
        (user1EffRefMeasure_eq_withDensity hh₁.le hP hP₁.le n₁ n₂)
        x hE_meas
    let μ₁ := (n₂ : ℝ) * gaussianCap (user1EffGain h₁ P_bar * P₁) +
      ((n₁ - n₂ : ℕ) : ℝ) * gaussianCap (h₁ * P₁)
    let V₁ := (n₂ : ℝ) * shellDisp (user1EffGain h₁ P_bar * P₁) +
      ((n₁ - n₂ : ℕ) : ℝ) * shellDisp (h₁ * P₁)
    have hCDF' : ∀ u_thr : ℝ,
        |(user1EffKernel h₁ P_bar n₁ n₂ x).real
            {y | infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
              (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y ≤ u_thr} -
          (1 - gaussianQ ((u_thr - μ₁) / Real.sqrt V₁))| ≤
        user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁ := fun u_thr ↦ by
      have hsym : 1 - gaussianQ ((u_thr - μ₁) / Real.sqrt V₁) =
          gaussianQ ((μ₁ - u_thr) / Real.sqrt V₁) := by
        rw [show (u_thr - μ₁) / Real.sqrt V₁ = -((μ₁ - u_thr) / Real.sqrt V₁) by ring,
          gaussianQ_neg]
        ring
      rw [hsym]
      exact hCDF u_thr
    have hBE_tail := berryEsseen_exponential_tail_bound (P := user1EffKernel h₁ P_bar n₁ n₂ x)
      hmeas_block (Real.sqrt_pos.mpr hV₁_pos)
      (div_nonneg (user1OutageConst_nonneg hh₁.le hP hP₁.le) (Real.sqrt_nonneg _))
      hCDF' (Real.logb 2 γ₁)
    have hrpow_t : (2 : ℝ) ^ (-Real.logb 2 γ₁) = 1 / γ₁ := by
      rw [Real.rpow_neg zero_le_two, Real.rpow_logb zero_lt_two one_lt_two.ne' hγ₁, one_div]
    have hV_sqrt_ge : Real.sqrt n₁ * Real.sqrt (shellDisp (user1EffGain h₁ P_bar * P₁)) ≤
        Real.sqrt V₁ := by
      rw [← Real.sqrt_mul hn₁_pos.le]
      exact Real.sqrt_le_sqrt hV₁_ge
    have hcoeff_le :
        2 / (Real.sqrt (2 * Real.pi) * Real.sqrt V₁) +
          4 * (user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁) ≤
        user1ConfusionConst h₁ P_bar P₁ / Real.sqrt n₁ := by
      have h1 : 2 / (Real.sqrt (2 * Real.pi) * Real.sqrt V₁) ≤
          (2 / (Real.sqrt (2 * Real.pi) * Real.sqrt (shellDisp (user1EffGain h₁ P_bar * P₁)))) /
            Real.sqrt n₁ := by
        rw [div_div,
          show Real.sqrt (2 * Real.pi) * Real.sqrt (shellDisp (user1EffGain h₁ P_bar * P₁)) *
              Real.sqrt n₁ =
            Real.sqrt (2 * Real.pi) *
              (Real.sqrt n₁ * Real.sqrt (shellDisp (user1EffGain h₁ P_bar * P₁))) by ring]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left hV_sqrt_ge (Real.sqrt_nonneg _)
      have hdiv_eq : user1ConfusionConst h₁ P_bar P₁ / Real.sqrt n₁ =
          (2 / (Real.sqrt (2 * Real.pi) * Real.sqrt (shellDisp (user1EffGain h₁ P_bar * P₁)))) /
            Real.sqrt n₁ + 4 * (user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁) := by
        dsimp only [user1ConfusionConst]; ring
      rw [hdiv_eq]
      linarith
    rw [hQ_eq]
    calc ∫ y in {y | Real.logb 2 γ₁ < infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
            (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y},
            (2 : ℝ) ^ (-infoDensityBase2 (user1EffDensity h₁ P_bar n₁ n₂)
              (user1EffRefDensity h₁ P_bar P₁ n₁ n₂) x y)
            ∂(user1EffKernel h₁ P_bar n₁ n₂ x)
        ≤ (2 : ℝ) ^ (-Real.logb 2 γ₁) *
            (2 / (Real.sqrt (2 * Real.pi) * Real.sqrt V₁) +
              4 * (user1OutageConst h₁ P_bar P₁ / Real.sqrt n₁)) := hBE_tail
      _ ≤ (1 / γ₁) * (user1ConfusionConst h₁ P_bar P₁ / Real.sqrt n₁) := by
          rw [hrpow_t]
          exact mul_le_mul_of_nonneg_left hcoeff_le (by positivity)
      _ = user1ConfusionConst h₁ P_bar P₁ / (γ₁ * Real.sqrt n₁) := by ring

end Papers.arxiv_2202_02110
