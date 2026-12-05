module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Belov, Aleksei Kulikov, Yurii
   Lyubarskii, "Gabor frame operator for the Cauchy kernel", arXiv:2212.08915 (v1),
   https://arxiv.org/abs/2212.08915v1, DOI: https://doi.org/10.1090/spmj/1825. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_08915.DualWindowSupport

/-!
# Rational Trigonometric-Polynomial Representation of the Canonical Dual Window

Formalization of the rational trigonometric-polynomial representation $\gamma(t) = Q(t) / (t + i w)$
(for $w > 0$) and $\gamma(t) = Q(t) / (t + i \overline{w})$ (for general
$w \in \mathbb{C} \setminus i\mathbb{R}$) with $\mathrm{spec}(Q) \subseteq [-\alpha^{-1},
\alpha^{-1}]$ and vanishing $Q(-i w) = 0$ (respectively $Q(-i \overline{w}) = 0$) (`main.tex:312`),
together with an explicit non-vacuity witness at $(\alpha, \beta, w) = (1/2, 1, 1)$, from Yurii
Belov, Aleksei Kulikov, and Yurii Lyubarskii, *Gabor frame operator for the Cauchy kernel*
(`arXiv:2212.08915v1`, `main.tex`), under standard Lean axioms.

## Main declarations

- Real-parameter trigonometric-polynomial representation (`Papers.arxiv_2212_08915`):
  `exists_trigPoly_canonicalDualWindowLp_cauchyKernel`.
- Complex-parameter trigonometric-polynomial representation (`Papers.arxiv_2212_08915`):
  `exists_trigPoly_canonicalDualWindowLp_cauchyKernel_complex`.
- Concrete non-vacuity witness (`Papers.arxiv_2212_08915`):
  `canonicalDualWindowLp_half_one_one_witness`.

## Source correspondence

From `main.tex` (`arXiv:2212.08915v1`):
- Section 1 (line 312) and Section 2a remark (lines 325–327), rational
  trigonometric-polynomial factorization $\gamma(t) = Q(t)/(t + i w)$ with
  $Q(-i w) = 0$ (and complex extension via translation/conjugation to
  $t + i \overline{w}$): `exists_trigPoly_canonicalDualWindowLp_cauchyKernel`,
  `exists_trigPoly_canonicalDualWindowLp_cauchyKernel_complex`,
  `canonicalDualWindowLp_half_one_one_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2212_08915

open MeasureTheory Set Filter Topology Gabor
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

/-! ### 1. Exponential interval inverse Fourier transform helpers -/

private lemma fourierInv_indicator_Ioo_exp {a b w : ℝ} (hab : a ≤ b) (hw : 0 < w) (t : ℝ) :
    𝓕⁻ (Set.indicator (Set.Ioo a b)
        (fun ξ : ℝ ↦ Complex.exp (-2 * Real.pi * w * ξ))) t =
      (Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w) * b) -
        Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w) * a)) /
        (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w)) := by
  let z : ℂ := (t : ℂ) + Complex.I * w
  have hz : z ≠ 0 := fun h0 ↦ by have him := congrArg Complex.im h0; simp [z, hw.ne'] at him
  have hk : (2 * (Real.pi : ℂ) * Complex.I * z) ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero) hz
  rw [Real.fourierInv_eq']
  have hcongr : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
        Set.indicator (Set.Ioo a b) (fun u ↦ Complex.exp (-2 * Real.pi * w * u)) ξ) =
      Set.indicator (Set.Ioo a b)
        (fun ξ : ℝ ↦ Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * z) * ξ)) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Ioo a b
    · simp only [Set.indicator_of_mem hξ, RCLike.inner_apply, conj_trivial, smul_eq_mul,
        ← Complex.exp_add]
      congr 1; dsimp only [z]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
    · simp only [Set.indicator_of_notMem hξ, smul_zero]
  rw [hcongr, integral_indicator measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab, integral_exp_mul_complex hk]

private lemma integrable_exp_mul_indicator_Ioo (a b w t : ℝ) :
    Integrable (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
      Set.indicator (Set.Ioo a b) (fun u ↦ Complex.exp (-2 * Real.pi * w * u)) ξ) volume := by
  have : Fact (volume (Set.Ioo a b) < ⊤) := ⟨measure_Ioo_lt_top⟩
  let M : ℝ := max (Real.exp (-2 * Real.pi * w * a)) (Real.exp (-2 * Real.pi * w * b))
  have hf_meas : AEStronglyMeasurable (fun ξ : ℝ ↦
      Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) *
        Complex.exp (-2 * Real.pi * w * ξ)) volume := by fun_prop
  have hcongr : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
        Set.indicator (Set.Ioo a b) (fun u ↦ Complex.exp (-2 * Real.pi * w * u)) ξ) =
      Set.indicator (Set.Ioo a b) (fun ξ : ℝ ↦
        Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) *
          Complex.exp (-2 * Real.pi * w * ξ)) := by
    ext ξ; by_cases hξ : ξ ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ, smul_eq_mul]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ, smul_zero]
  rw [hcongr, integrable_indicator_iff measurableSet_Ioo]
  refine (integrable_const M).mono' hf_meas.restrict ((ae_restrict_mem measurableSet_Ioo).mono ?_)
  intro ξ hξ
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    show -2 * (Real.pi : ℂ) * (w : ℂ) * (ξ : ℂ) = ((-2 * Real.pi * w * ξ : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_exp_ofReal]
  rcases le_total 0 w with hw | hw
  · have hnn : 0 ≤ 2 * Real.pi * w := by positivity
    exact le_max_of_le_left (Real.exp_le_exp.mpr (by nlinarith [hξ.1.le, hnn]))
  · have hnp : 2 * Real.pi * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hw
    exact le_max_of_le_right (Real.exp_le_exp.mpr (by nlinarith [hξ.2.le, hnp]))

/-! ### 2. Rational trigonometric-polynomial representation `γ(t) = Q(t) / (t + i w)` -/

private lemma finset_sort_partition (S : Finset ℝ) {A B : ℝ} (hAB : A < B)
    (hA : A ∈ S) (hB : B ∈ S) (hS : ∀ x ∈ S, x ∈ Set.Icc A B) :
    ∃ (K : ℕ) (a b : Fin K → ℝ),
      (∀ r, A ≤ a r ∧ a r < b r ∧ b r ≤ B) ∧
      (∀ r x, x ∈ Set.Ioo (a r) (b r) → x ∉ S) ∧
      (∀ ξ ∈ Set.Icc A B, ξ ∉ (S : Set ℝ) → ∃! r : Fin K, ξ ∈ Set.Ioo (a r) (b r)) := by
  have hxs : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hAxs : A ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hA
  have hBxs : B ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hB
  have hlen : 2 ≤ (S.sort (· ≤ ·)).length := by
    rcases h_eq : S.sort (· ≤ ·) with _ | ⟨x₀, _ | ⟨x₁, ts⟩⟩
    · simp [h_eq] at hAxs
    · simp only [h_eq, List.mem_singleton] at hAxs hBxs; linarith
    · simp
  generalize hL_eq : S.sort (· ≤ ·) = xs at hxs hAxs hBxs hlen
  have hxsS : ∀ x, x ∈ xs ↔ x ∈ S := fun x ↦ hL_eq ▸ Finset.mem_sort (· ≤ ·)
  have hle : ∀ {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length), i ≤ j → xs[i] ≤ xs[j] :=
    fun hi hj hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl)
      fun h ↦ (List.pairwise_iff_getElem.mp hxs _ _ hi hj h).le
  have h0 : xs[0] = A := le_antisymm
    (let ⟨i, hi, hiA⟩ := List.mem_iff_getElem.mp hAxs
     (hle (by omega) hi (Nat.zero_le _)).trans_eq hiA)
    (hS _ ((hxsS _).mp (List.getElem_mem (by omega)))).1
  have hl : xs[xs.length - 1] = B := le_antisymm
    (hS _ ((hxsS _).mp (List.getElem_mem (by omega)))).2
    (let ⟨i, hi, hiB⟩ := List.mem_iff_getElem.mp hBxs
     hiB.symm.trans_le (hle hi (by omega) (by omega)))
  let K := xs.length - 1
  let a : Fin K → ℝ := fun r ↦ xs[r.1]'(by omega)
  let b : Fin K → ℝ := fun r ↦ xs[r.1 + 1]'(by omega)
  have hbd : ∀ r, A ≤ a r ∧ a r < b r ∧ b r ≤ B := fun r ↦
    ⟨h0 ▸ hle (by omega) (by omega) (Nat.zero_le _),
     List.pairwise_iff_getElem.mp hxs r.1 (r.1 + 1) (by omega) (by omega) (Nat.lt_succ_self _),
     hl ▸ hle (by omega) (by omega) (by omega)⟩
  have hno : ∀ r x, x ∈ Set.Ioo (a r) (b r) → x ∉ S := fun r x hx hxS ↦ by
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hxsS x).mpr hxS)
    rcases le_or_gt j r.1 with h1 | h2
    · exact absurd (hle hj (by omega) h1) (not_le_of_gt hx.1)
    · exact absurd (hle (by omega) hj (by omega)) (not_le_of_gt hx.2)
  refine ⟨K, a, b, hbd, hno, fun ξ hξ hnot ↦ ?_⟩
  let Sgt : Finset (Fin xs.length) := Finset.univ.filter fun j : Fin xs.length ↦ ξ < xs[j]
  have hK_mem : (⟨K, by omega⟩ : Fin xs.length) ∈ Sgt := by
    simp only [Sgt, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : ξ ≠ B := fun h ↦ hnot (h ▸ (hxsS _).mp (hl ▸ List.getElem_mem (by omega)))
    exact hl ▸ lt_of_le_of_ne hξ.2 hne
  let j := Sgt.min' ⟨⟨K, by omega⟩, hK_mem⟩
  have hj_gt : ξ < xs[j.1] :=
    (Finset.mem_filter.mp (Finset.min'_mem Sgt ⟨⟨K, by omega⟩, hK_mem⟩)).2
  have hj_pos : 0 < j.1 := by
    by_contra! hj0
    have hj_zero : j.1 = 0 := by omega
    have h0' : xs[j.1] = A := by
      calc xs[j.1] = xs[0] := by simp only [hj_zero]
        _ = A := h0
    linarith [hξ.1, hj_gt, h0']
  let r : Fin K := ⟨j.1 - 1, by omega⟩
  have hr_not : (⟨r.1, by omega⟩ : Fin xs.length) ∉ Sgt := fun hm ↦ by
    have hle_jr : j ≤ ⟨r.1, by omega⟩ := Finset.min'_le Sgt ⟨r.1, by omega⟩ hm
    have hle_nat : j.1 ≤ r.1 := hle_jr
    dsimp only [r] at hle_nat; omega
  have hr_le : a r ≤ ξ :=
    not_lt.mp fun hlt ↦ hr_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  have hr_ne : a r ≠ ξ := fun h ↦ hnot (h ▸ (hxsS _).mp (List.getElem_mem (by omega)))
  have hrj : r.1 + 1 = j.1 := by dsimp only [r]; omega
  have hb_eq : b r = xs[j.1] := by dsimp only [b]; simp only [hrj]
  have hr_mem : ξ ∈ Set.Ioo (a r) (b r) :=
    ⟨lt_of_le_of_ne hr_le hr_ne, hb_eq ▸ hj_gt⟩
  refine ⟨r, hr_mem, fun r' hr' ↦ Fin.ext (by_contra fun hne ↦ ?_)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact absurd (hle (by omega) (by omega) (by omega) : b r' ≤ a r)
      (by linarith [hr'.2, hr_mem.1])
  · exact absurd (hle (by omega) (by omega) (by omega) : b r ≤ a r')
      (by linarith [hr_mem.2, hr'.1])

/-- **Rational trigonometric-polynomial representation (`main.tex:312`)**: for all $\alpha, \beta,
w > 0$ with $\alpha\beta \le 1$, there exist finitely many coefficients `c : Fin N → ℂ` and
frequencies `ν : Fin N → ℝ` with `∀ j, |ν j| ≤ α⁻¹` such that
`Q z := ∑ j, c j * exp (2π i ν j z)` satisfies `Q (-i w) = 0` and
`(canonicalDualWindowLp hf : ℝ → ℂ) =ᵐ[volume] fun t ↦ Q t / (t + i w)`. -/
theorem exists_trigPoly_canonicalDualWindowLp_cauchyKernel {α β w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : 0 < w) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (ν : Fin N → ℝ),
      (∀ j, |ν j| ≤ α⁻¹) ∧
      (∑ j : Fin N, c j * Complex.exp (2 * Real.pi * Complex.I * ν j * (-Complex.I * w)) = 0) ∧
      (⇑(canonicalDualWindowLp
          (isGaborFrameLp_cauchyKernelLp (w := (w : ℂ)) hα hβ hαβ
            (by simpa using hw.ne'))) : ℝ → ℂ) =ᵐ[volume]
        fun t : ℝ ↦
          (∑ j : Fin N, c j * Complex.exp (2 * Real.pi * Complex.I * ν j * (t : ℂ))) /
            ((t : ℂ) + Complex.I * w) := by
  classical
  let A₀ : ℝ := -(2 * α)⁻¹
  let B₀ : ℝ := (2 * α)⁻¹
  have hAB : A₀ < B₀ := by dsimp only [A₀, B₀]; linarith [inv_pos.mpr (mul_pos two_pos hα)]
  let M : ℤ := ⌈(α * β)⁻¹⌉
  let W : ℝ → ℝ := fun ξ ↦ ∑ m ∈ Finset.Icc (-M) M,
    if ξ ∈ Set.Icc (A₀ + β * m) (B₀ + β * m) then Real.exp (-4 * Real.pi * w * β * m) else 0
  have hcomb_W : ∀ ξ ∈ Set.Icc A₀ B₀,
      cauchyCombSpectrum α β w ξ = Real.pi * Real.exp (4 * Real.pi * w * ξ) * W ξ := by
    intro ξ hξ
    have ha_le : ((-M : ℤ) : ℝ) ≤ (ξ - B₀) / β := by
      have h1 : -α⁻¹ ≤ ξ - B₀ := by
        have : A₀ - B₀ = -α⁻¹ := by dsimp only [A₀, B₀]; field_simp [hα.ne']; ring
        linarith [hξ.1]
      have h2 : -(α * β)⁻¹ ≤ (ξ - B₀) / β := by
        rw [show -(α * β)⁻¹ = -α⁻¹ / β by field_simp [hα.ne', hβ.ne']]
        exact div_le_div_of_nonneg_right h1 hβ.le
      have h3 : ((-M : ℤ) : ℝ) ≤ -(α * β)⁻¹ := by push_cast; linarith [Int.le_ceil (α * β)⁻¹]
      exact h3.trans h2
    have hb_le : (ξ + B₀) / β ≤ (M : ℝ) := by
      have h1 : ξ + B₀ ≤ α⁻¹ := by
        have : B₀ + B₀ = α⁻¹ := by dsimp only [B₀]; field_simp [hα.ne']; ring
        linarith [hξ.2]
      have h2 : (ξ + B₀) / β ≤ (α * β)⁻¹ := by
        rw [show (α * β)⁻¹ = α⁻¹ / β by field_simp [hα.ne', hβ.ne']]
        exact div_le_div_of_nonneg_right h1 hβ.le
      exact h2.trans (Int.le_ceil (α * β)⁻¹)
    rw [cauchyCombSpectrum_eq_sum_Icc hβ ha_le hb_le, mul_assoc Real.pi]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm : ξ ∈ Set.Icc (A₀ + β * m) (B₀ + β * m)
    · rw [Set.indicator_of_mem hm]; simp only [hm, ↓reduceIte, ← Real.exp_add]; congr 1; ring
    · rw [Set.indicator_of_notMem hm]; simp only [hm, ↓reduceIte, mul_zero]
  have hW_pos : ∀ ξ ∈ Set.Icc A₀ B₀, 0 < W ξ := fun ξ hξ ↦
    (mul_pos_iff_of_pos_left (mul_pos Real.pi_pos (Real.exp_pos _))).mp
      (hcomb_W ξ hξ ▸ cauchyCombSpectrum_pos (w := w) hα hβ hαβ ξ)
  let S₀ : Finset ℝ := ({A₀, B₀} : Finset ℝ) ∪
    ((Finset.Icc (-M) M).biUnion fun m : ℤ ↦ {A₀ + β * m, B₀ + β * m}).filter
      (fun x ↦ A₀ ≤ x ∧ x ≤ B₀)
  have hA₀S : A₀ ∈ S₀ := Finset.mem_union_left _ (by simp)
  have hB₀S : B₀ ∈ S₀ := Finset.mem_union_left _ (by simp)
  have hS₀_Icc : ∀ x ∈ S₀, x ∈ Set.Icc A₀ B₀ := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_insert.mp hx1 with rfl | hx1'
      · exact ⟨le_rfl, hAB.le⟩
      · rw [Finset.mem_singleton.mp hx1']; exact ⟨hAB.le, le_rfl⟩
    · exact (Finset.mem_filter.mp hx2).2
  obtain ⟨K, a, b, hab, hno, hcover⟩ := finset_sort_partition S₀ hAB hA₀S hB₀S hS₀_Icc
  let μ : Fin K → ℝ := fun r ↦ (a r + b r) / 2
  have hμ_Icc : ∀ r : Fin K, μ r ∈ Set.Icc A₀ B₀ := fun r ↦
    ⟨by dsimp only [μ]; linarith [(hab r).1, (hab r).2.1],
     by dsimp only [μ]; linarith [(hab r).2.2, (hab r).2.1]⟩
  have hW_const : ∀ (r : Fin K) (ξ : ℝ),
      ξ ∈ Set.Ioo (a r) (b r) → W ξ = W (μ r) := fun r ξ hξ ↦ by
    have hμ : μ r ∈ Set.Ioo (a r) (b r) :=
      ⟨by dsimp only [μ]; linarith [(hab r).2.1], by dsimp only [μ]; linarith [(hab r).2.1]⟩
    have hsep : ∀ p : ℝ, (p ∈ Set.Icc A₀ B₀ → p ∈ S₀) →
        ((p ≤ ξ ↔ p ≤ μ r) ∧ (ξ ≤ p ↔ μ r ≤ p)) := fun p hpS ↦ by
      have hp_not : p ∉ Set.Ioo (a r) (b r) := fun hm ↦
        hno r p hm (hpS ⟨(hab r).1.trans hm.1.le, hm.2.le.trans (hab r).2.2⟩)
      rcases le_or_gt p (a r) with hle | hgt
      · exact ⟨⟨fun _ ↦ hle.trans hμ.1.le, fun _ ↦ hle.trans hξ.1.le⟩,
          ⟨fun h ↦ absurd h (not_le_of_gt (hle.trans_lt hξ.1)),
           fun h ↦ absurd h (not_le_of_gt (hle.trans_lt hμ.1))⟩⟩
      · have hge : b r ≤ p := by by_contra! hlt; exact hp_not ⟨hgt, hlt⟩
        exact ⟨⟨fun h ↦ absurd h (not_le_of_gt (hξ.2.trans_le hge)),
            fun h ↦ absurd h (not_le_of_gt (hμ.2.trans_le hge))⟩,
          ⟨fun _ ↦ hμ.2.le.trans hge, fun _ ↦ hξ.2.le.trans hge⟩⟩
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hA := (hsep (A₀ + β * m) fun hmA ↦ Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨m, hm, by simp⟩, hmA⟩)).1
    have hB := (hsep (B₀ + β * m) fun hmB ↦ Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨m, hm, by simp⟩, hmB⟩)).2
    simp only [Set.mem_Icc, hA, hB]
  let c₀ : Fin K → ℂ := fun r ↦ ((W (μ r))⁻¹ : ℂ)
  have hae_sym : cauchyDualSymbol α β w =ᵐ[volume] fun ξ : ℝ ↦ ∑ r : Fin K,
      Set.indicator (Set.Ioo (a r) (b r))
        (fun x ↦ c₀ r * Complex.exp (-2 * Real.pi * w * x)) ξ := by
    have hS_null : volume (S₀ : Set ℝ) = 0 := S₀.finite_toSet.countable.measure_zero volume
    have hae : ∀ᵐ ξ ∂(volume : Measure ℝ), ξ ∉ (S₀ : Set ℝ) :=
      ae_iff.mpr (by simp only [not_not, Set.ofPred_mem_eq]; exact hS_null)
    filter_upwards [hae] with ξ hξ_notS
    by_cases hξ : ξ ∈ Set.Icc A₀ B₀
    · obtain ⟨r₀, hr₀, hr₀_uniq⟩ := hcover ξ hξ hξ_notS
      rw [Finset.sum_eq_single r₀ (fun r _ hrr₀ ↦ Set.indicator_of_notMem
        (fun hm ↦ hrr₀ (hr₀_uniq r hm)) _) (fun h ↦ False.elim (h (Finset.mem_univ _))),
        Set.indicator_of_mem hr₀, cauchyDualSymbol_apply, Set.indicator_of_mem hξ,
        cauchyCombSymbol_apply, hcomb_W ξ hξ]
      push_cast; rw [hW_const r₀ ξ hr₀]
      have hW_ne : (W (μ r₀) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hW_pos _ (hμ_Icc r₀)).ne'
      rw [show 4 * (Real.pi : ℂ) * w * ξ = 2 * Real.pi * w * ξ + 2 * Real.pi * w * ξ by ring,
        Complex.exp_add, show -2 * (Real.pi : ℂ) * w * ξ = -(2 * Real.pi * w * ξ) by ring,
        Complex.exp_neg]
      dsimp only [c₀]
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.exp_ne_zero _, hW_ne]
    · rw [cauchyDualSymbol_apply, Set.indicator_of_notMem hξ]; symm
      refine Finset.sum_eq_zero fun r _ ↦ Set.indicator_of_notMem (fun hm ↦ hξ ?_) _
      exact ⟨(hab r).1.trans hm.1.le, hm.2.le.trans (hab r).2.2⟩
  let ν₁ : Fin 2 → ℝ := fun p ↦ if p = 0 then (2 * α)⁻¹ else -(2 * α)⁻¹
  let c₁ : Fin 2 → ℂ := fun p ↦ if p = 0 then
    -(Complex.I / 2) * ((α / Real.pi : ℝ) : ℂ) * Complex.exp ((-Real.pi * w / α : ℝ) : ℂ) else
    (Complex.I / 2) * ((α / Real.pi : ℝ) : ℂ) * Complex.exp ((Real.pi * w / α : ℝ) : ℂ)
  let ν₂ : Fin K × Fin 2 → ℝ := fun q ↦ if q.2 = 0 then b q.1 else a q.1
  let c₂ : Fin K × Fin 2 → ℂ := fun q ↦ (2 * Real.pi * Complex.I)⁻¹ * c₀ q.1 *
    (if q.2 = 0 then Complex.exp (-2 * Real.pi * w * b q.1)
    else -Complex.exp (-2 * Real.pi * w * a q.1))
  let e : Fin (Fintype.card (Fin 2 × (Fin K × Fin 2))) ≃ Fin 2 × (Fin K × Fin 2) :=
    (Fintype.equivFin (Fin 2 × (Fin K × Fin 2))).symm
  let N : ℕ := Fintype.card (Fin 2 × (Fin K × Fin 2))
  let c : Fin N → ℂ := fun j ↦ c₁ (e j).1 * c₂ (e j).2
  let ν : Fin N → ℝ := fun j ↦ ν₁ (e j).1 + ν₂ (e j).2
  have hQ_factor : ∀ z : ℂ,
      (∑ j : Fin N, c j * Complex.exp (2 * Real.pi * Complex.I * ν j * z)) =
      (∑ p : Fin 2, c₁ p * Complex.exp (2 * Real.pi * Complex.I * ν₁ p * z)) *
        (∑ q : Fin K × Fin 2, c₂ q * Complex.exp (2 * Real.pi * Complex.I * ν₂ q * z)) :=
    fun z ↦ by
      have he_sum : (∑ j : Fin N, c j * Complex.exp (2 * Real.pi * Complex.I * ν j * z)) =
          ∑ pq : Fin 2 × (Fin K × Fin 2),
            (c₁ pq.1 * Complex.exp (2 * Real.pi * Complex.I * ν₁ pq.1 * z)) *
            (c₂ pq.2 * Complex.exp (2 * Real.pi * Complex.I * ν₂ pq.2 * z)) := by
        rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [c, ν]
        rw [show 2 * (Real.pi : ℂ) * Complex.I * ((ν₁ (e j).1 + ν₂ (e j).2 : ℝ) : ℂ) * z =
            2 * Real.pi * Complex.I * ν₁ (e j).1 * z +
              2 * Real.pi * Complex.I * ν₂ (e j).2 * z by push_cast; ring, Complex.exp_add]
        ring
      rw [he_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  have hP₁_eq : ∀ z : ℂ,
      (∑ p : Fin 2, c₁ p * Complex.exp (2 * Real.pi * Complex.I * ν₁ p * z)) =
        ((α / Real.pi : ℝ) : ℂ) * Complex.sin (((Real.pi / α : ℝ) : ℂ) * (z + Complex.I * w)) :=
    fun z ↦ by
      rw [Fin.sum_univ_two]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero, c₁, ν₁]
      let θ : ℂ := ((Real.pi / α : ℝ) : ℂ) * (z + Complex.I * w)
      have h1' : Complex.exp (θ * Complex.I) = Complex.exp ((-Real.pi * w / α : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((2 * α)⁻¹ : ℝ) : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast
        field_simp [hα.ne']; ring_nf; simp only [Complex.I_sq]; ring
      have h2' : Complex.exp (-(θ * Complex.I)) = Complex.exp ((Real.pi * w / α : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((-(2 * α)⁻¹ : ℝ) : ℂ) * z) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [θ]; push_cast
        field_simp [hα.ne']; ring_nf; simp only [Complex.I_sq]; ring
      change _ = ((α / Real.pi : ℝ) : ℂ) * Complex.sin θ
      rw [Complex.sin, neg_mul θ Complex.I, h1', h2']; ring
  have hP₂_eq : ∀ z : ℂ,
      (∑ q : Fin K × Fin 2, c₂ q * Complex.exp (2 * Real.pi * Complex.I * ν₂ q * z)) =
        (2 * Real.pi * Complex.I)⁻¹ * ∑ r : Fin K, c₀ r *
          (Complex.exp (2 * Real.pi * Complex.I * (z + Complex.I * w) * b r) -
            Complex.exp (2 * Real.pi * Complex.I * (z + Complex.I * w) * a r)) := fun z ↦ by
    rw [Fintype.sum_prod_type]; simp_rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, c₂, ν₂]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hb_exp : Complex.exp (-2 * (Real.pi : ℂ) * w * b r) *
        Complex.exp (2 * Real.pi * Complex.I * b r * z) =
        Complex.exp (2 * Real.pi * Complex.I * (z + Complex.I * w) * b r) := by
      rw [← Complex.exp_add]; congr 1; ring_nf; simp only [Complex.I_sq]; ring
    have ha_exp : Complex.exp (-2 * (Real.pi : ℂ) * w * a r) *
        Complex.exp (2 * Real.pi * Complex.I * a r * z) =
        Complex.exp (2 * Real.pi * Complex.I * (z + Complex.I * w) * a r) := by
      rw [← Complex.exp_add]; congr 1; ring_nf; simp only [Complex.I_sq]; ring
    calc (2 * Real.pi * Complex.I)⁻¹ * c₀ r * Complex.exp (-2 * Real.pi * w * b r) *
          Complex.exp (2 * Real.pi * Complex.I * b r * z) +
        (2 * Real.pi * Complex.I)⁻¹ * c₀ r * (-Complex.exp (-2 * Real.pi * w * a r)) *
          Complex.exp (2 * Real.pi * Complex.I * a r * z)
        = (2 * Real.pi * Complex.I)⁻¹ * (c₀ r *
            (Complex.exp (-2 * Real.pi * w * b r) *
              Complex.exp (2 * Real.pi * Complex.I * b r * z) -
              Complex.exp (-2 * Real.pi * w * a r) *
              Complex.exp (2 * Real.pi * Complex.I * a r * z))) := by ring
      _ = _ := by rw [hb_exp, ha_exp]
  refine ⟨N, c, ν, fun j ↦ ?_, ?_, ?_⟩
  · have h1 : |ν₁ (e j).1| ≤ (2 * α)⁻¹ := by
      dsimp only [ν₁]; split_ifs
      · exact (abs_of_pos (inv_pos.mpr (mul_pos two_pos hα))).le
      · rw [abs_neg]; exact (abs_of_pos (inv_pos.mpr (mul_pos two_pos hα))).le
    have h2 : |ν₂ (e j).2| ≤ (2 * α)⁻¹ := by
      dsimp only [ν₂]; split_ifs
      · exact abs_le.mpr ⟨(hab _).1.trans (hab _).2.1.le, (hab _).2.2⟩
      · exact abs_le.mpr ⟨(hab _).1, (hab _).2.1.le.trans (hab _).2.2⟩
    have htwo : (2 * α)⁻¹ + (2 * α)⁻¹ = α⁻¹ := by field_simp [hα.ne']; ring
    exact (abs_add_le _ _).trans (by linarith)
  · rw [hQ_factor (-Complex.I * w), hP₁_eq (-Complex.I * w)]; simp [Complex.sin_zero]
  · refine (coeFn_canonicalDualWindowLp_cauchyKernelLp_ae hα hβ hαβ hw).trans
      (.of_forall fun t ↦ ?_)
    have hFour : 𝓕⁻ (cauchyDualSymbol α β w) t =
        ∑ r : Fin K, c₀ r * 𝓕⁻ (Set.indicator (Set.Ioo (a r) (b r))
          (fun x ↦ Complex.exp (-2 * Real.pi * w * x))) t := by
      rw [Real.fourierInv_eq']
      have hcongr : (fun ξ : ℝ ↦ Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
            cauchyDualSymbol α β w ξ) =ᵐ[volume]
          fun ξ : ℝ ↦ ∑ r : Fin K, c₀ r *
            (Complex.exp (↑(2 * Real.pi * ⟪ξ, t⟫_ℝ) * Complex.I) •
              Set.indicator (Set.Ioo (a r) (b r))
                (fun x ↦ Complex.exp (-2 * Real.pi * w * x)) ξ) := by
        filter_upwards [hae_sym] with ξ hξ
        rw [hξ, smul_eq_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hm : ξ ∈ Set.Ioo (a r) (b r)
        · simp [Set.indicator_of_mem hm, smul_eq_mul]; ring
        · simp [Set.indicator_of_notMem hm]
      rw [integral_congr_ae hcongr,
        integral_finsetSum _ fun r _ ↦
          (integrable_exp_mul_indicator_Ioo (a r) (b r) w t).const_mul _]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [integral_const_mul, ← Real.fourierInv_eq']
    dsimp only; rw [hFour, hQ_factor (t : ℂ), hP₁_eq (t : ℂ), hP₂_eq (t : ℂ), ← sinShiftPos_apply]
    have hsum_Ioo : (∑ r : Fin K, c₀ r * 𝓕⁻ (Set.indicator (Set.Ioo (a r) (b r))
          (fun x ↦ Complex.exp (-2 * Real.pi * w * x))) t) =
        ∑ r : Fin K, c₀ r *
          ((Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w) * b r) -
            Complex.exp (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w) * a r)) /
            (2 * Real.pi * Complex.I * ((t : ℂ) + Complex.I * w))) :=
      Finset.sum_congr rfl fun r _ ↦ by rw [fourierInv_indicator_Ioo_exp (hab r).2.1.le hw t]
    rw [hsum_Ioo, mul_div_assoc]; congr 1
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hz : (t : ℂ) + Complex.I * w ≠ 0 :=
      fun h0 ↦ by have him := congrArg Complex.im h0; simp [hw.ne'] at him
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero, hz]

private lemma exists_trigPoly_canonicalDualWindowLp_cauchyKernel_real {α β r : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hr : r ≠ 0) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (ν : Fin N → ℝ),
      (∀ j, |ν j| ≤ α⁻¹) ∧
      (∑ j : Fin N, c j * Complex.exp
        (2 * Real.pi * Complex.I * ν j * (-Complex.I * r)) = 0) ∧
      (⇑(canonicalDualWindowLp
          (isGaborFrameLp_cauchyKernelLp (w := (r : ℂ)) hα hβ hαβ
            (by simpa using hr))) : ℝ → ℂ) =ᵐ[volume]
        fun t : ℝ ↦
          (∑ j : Fin N, c j * Complex.exp (2 * Real.pi * Complex.I * ν j * (t : ℂ))) /
            ((t : ℂ) + Complex.I * r) := by
  rcases lt_or_gt_of_ne hr with hneg | hpos
  · let u : ℝ := -r
    have hu : 0 < u := neg_pos.mpr hneg
    have hru : ((-u : ℝ) : ℂ) = (r : ℂ) := by dsimp only [u]; rw [neg_neg]
    obtain ⟨N, c₀, ν₀, hν₀, hzero₀, hae₀⟩ :=
      exists_trigPoly_canonicalDualWindowLp_cauchyKernel hα hβ hαβ hu
    let c : Fin N → ℂ := fun j ↦ starRingEnd ℂ (c₀ j)
    let ν : Fin N → ℝ := fun j ↦ -ν₀ j
    refine ⟨N, c, ν, fun j ↦ by dsimp only [ν]; rw [abs_neg]; exact hν₀ j, ?_, ?_⟩
    · have hsum : ∑ j : Fin N, c j * Complex.exp
            (2 * Real.pi * Complex.I * ν j * (-Complex.I * (r : ℂ))) =
          starRingEnd ℂ (∑ j : Fin N, c₀ j * Complex.exp
            (2 * Real.pi * Complex.I * ν₀ j * (-Complex.I * (u : ℂ)))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [c, ν, u]
        rw [map_mul, ← Complex.exp_conj]
        congr 2
        simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
          Complex.ofReal_neg]
        ring
      rw [hsum, hzero₀, map_zero]
    · let hf_u := isGaborFrameLp_cauchyKernelLp (w := (u : ℂ)) hα hβ hαβ (by simpa using hu.ne')
      have hswap : ∀ {z₁ z₂ : ℂ} (hz₁ : z₁.re ≠ 0) (hz₂ : z₂.re ≠ 0), z₁ = z₂ →
          canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hz₁) =
            canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hz₂) := by
        rintro z₁ z₂ hz₁ hz₂ rfl; rfl
      have heq : canonicalDualWindowLp
            (isGaborFrameLp_cauchyKernelLp (w := (r : ℂ)) hα hβ hαβ (by simpa using hr)) =
          star (canonicalDualWindowLp hf_u) :=
        (hswap _ _ hru.symm).trans
          (canonicalDualWindowLp_cauchyKernel_neg_eq_star hα hβ hαβ hu)
      rw [heq]
      filter_upwards [Lp.coeFn_star (canonicalDualWindowLp hf_u), hae₀] with t hstar ht
      rw [hstar, Pi.star_apply, ht, Complex.star_def, map_div₀]
      congr 1
      · rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, ← Complex.exp_conj]
        congr 2
        dsimp only [ν]
        simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
        ring
      · dsimp only [u]
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
          map_neg]
        ring
  · exact exists_trigPoly_canonicalDualWindowLp_cauchyKernel hα hβ hαβ hpos

/-- **Rational trigonometric-polynomial representation for complex $w \in \mathbb{C} \setminus
i\mathbb{R}$**: for all $\alpha, \beta > 0$ with $\alpha\beta \le 1$ and $w \in \mathbb{C}$ with
`w.re ≠ 0`, there exist finitely many coefficients `c : Fin N → ℂ` and frequencies
`ν : Fin N → ℝ` with `∀ j, |ν j| ≤ α⁻¹` such that
`Q z := ∑ j, c j * exp (2π i ν j z)` satisfies `Q (-i starRingEnd ℂ w) = 0` and
`(canonicalDualWindowLp hf : ℝ → ℂ) =ᵐ[volume] fun t ↦ Q t / (t + i starRingEnd ℂ w)`. -/
theorem exists_trigPoly_canonicalDualWindowLp_cauchyKernel_complex {α β : ℝ} {w : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α * β ≤ 1) (hw : w.re ≠ 0) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (ν : Fin N → ℝ),
      (∀ j, |ν j| ≤ α⁻¹) ∧
      (∑ j : Fin N, c j * Complex.exp
        (2 * Real.pi * Complex.I * ν j * (-Complex.I * starRingEnd ℂ w)) = 0) ∧
      (⇑(canonicalDualWindowLp (isGaborFrameLp_cauchyKernelLp hα hβ hαβ hw)) : ℝ → ℂ) =ᵐ[volume]
        fun t : ℝ ↦
          (∑ j : Fin N, c j * Complex.exp (2 * Real.pi * Complex.I * ν j * (t : ℂ))) /
            ((t : ℂ) + Complex.I * starRingEnd ℂ w) := by
  obtain ⟨N, c₀, ν, hν, hzero₀, hae₀⟩ :=
    exists_trigPoly_canonicalDualWindowLp_cauchyKernel_real hα hβ hαβ hw
  let c : Fin N → ℂ := fun j ↦ c₀ j * Complex.exp (2 * Real.pi * Complex.I * ν j * w.im)
  have hIw : Complex.I * starRingEnd ℂ w = (w.im : ℂ) + Complex.I * (w.re : ℂ) := by
    apply Complex.ext <;> simp
  refine ⟨N, c, ν, hν, ?_, ?_⟩
  · calc ∑ j : Fin N, c j * Complex.exp
          (2 * Real.pi * Complex.I * ν j * (-Complex.I * starRingEnd ℂ w))
        = ∑ j : Fin N, c₀ j * Complex.exp
            (2 * Real.pi * Complex.I * ν j * (-Complex.I * w.re)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [c]
          rw [mul_assoc (c₀ j), ← Complex.exp_add, neg_mul, hIw]
          congr 2; ring
      _ = 0 := hzero₀
  · rw [canonicalDualWindowLp_cauchyKernel_eq_translate hα hβ hαβ hw]
    let γre := canonicalDualWindowLp
      (isGaborFrameLp_cauchyKernelLp (w := (w.re : ℂ)) hα hβ hαβ (by simpa using hw))
    have hae_comp : (fun t : ℝ ↦ (⇑γre : ℝ → ℂ) (t + w.im)) =ᵐ[volume] fun t : ℝ ↦
        (∑ j : Fin N, c₀ j * Complex.exp
          (2 * Real.pi * Complex.I * ν j * ((t + w.im : ℝ) : ℂ))) /
          (((t + w.im : ℝ) : ℂ) + Complex.I * (w.re : ℂ)) :=
      (measurePreserving_add_right (volume : Measure ℝ) w.im).quasiMeasurePreserving.ae_eq_comp
        hae₀
    filter_upwards [Gabor.coeFn_translateLp (-w.im) γre, hae_comp] with t htr hval
    rw [htr, Gabor.translateFun_apply, sub_neg_eq_add, hval]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c]
      rw [mul_assoc (c₀ j), ← Complex.exp_add]
      congr 2; push_cast; ring
    · rw [hIw]; push_cast; ring

/-! ### 3. Concrete non-vacuity witness at `(α, β, w) = (1 / 2, 1, 1)` -/

/-- Explicit evaluation of `cauchyDualHalf (1 / 2) 1 1` and verification of its Paley–Wiener
support `Set.Icc (-2) 2` and non-vanishing at `t = 0`. -/
theorem canonicalDualWindowLp_half_one_one_witness :
    let hα : (0 : ℝ) < 1 / 2 := by norm_num
    let hβ : (0 : ℝ) < 1 := zero_lt_one
    let hαβ : (1 / 2 : ℝ) * 1 ≤ 1 := by norm_num
    let hf := isGaborFrameLp_cauchyKernelLp (w := (1 : ℂ)) hα hβ hαβ (by simp)
    Lp.IsPaleyWienerOn (Set.Icc (-2 : ℝ) 2) (canonicalDualWindowLp hf) ∧
    (⇑(canonicalDualWindowLp hf) : ℝ → ℂ) =ᵐ[volume] cauchyDualHalf (1 / 2) 1 1 ∧
    cauchyDualHalf (1 / 2) 1 1 0 =
      Complex.I * (((Real.sinh (2 * Real.pi) * Real.sinh Real.pi * Real.cosh Real.pi) /
        (2 * Real.pi ^ 2 * Real.cosh (2 * Real.pi)) : ℝ) : ℂ) ∧
    cauchyDualHalf (1 / 2) 1 1 0 ≠ 0 := by
  intro hα hβ hαβ hf
  have hw : (0 : ℝ) < 1 := zero_lt_one
  have hpw := isPaleyWienerOn_canonicalDualWindowLp_cauchyKernel hα hβ hαβ hw
  have hae := coeFn_canonicalDualWindowLp_of_half_le_mul hα hβ (by norm_num) hαβ hw
  have hhalf_zero : cauchyDualHalf (1 / 2) 1 1 0 =
      Complex.I * (((Real.sinh (2 * Real.pi) * Real.sinh Real.pi * Real.cosh Real.pi) /
        (2 * Real.pi ^ 2 * Real.cosh (2 * Real.pi)) : ℝ) : ℂ) := by
    rw [cauchyDualHalf_apply]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_one, zero_add, zero_sub]
    norm_num [show (1 / 2 : ℝ)⁻¹ - 1 = 1 by norm_num]
    rw [show (Real.pi : ℂ) / (1 / 2) * Complex.I = ((2 * Real.pi : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.sin_mul_I, Complex.cos_mul_I, Complex.sin_mul_I,
      show (2 : ℂ) * Real.pi = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sinh, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cosh]
    have hcosh_ne : ((Real.cosh (2 * Real.pi) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, hcosh_ne, Complex.I_ne_zero]
  have hne : cauchyDualHalf (1 / 2) 1 1 0 ≠ 0 := by
    rw [hhalf_zero]
    refine mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ?_)
    have h1 : 0 < Real.sinh (2 * Real.pi) := by
      rw [Real.sinh_eq]
      linarith [Real.exp_lt_exp.mpr (by linarith [Real.pi_pos] : -(2 * Real.pi) < 2 * Real.pi)]
    have h2 : 0 < Real.sinh Real.pi := by
      rw [Real.sinh_eq]
      linarith [Real.exp_lt_exp.mpr (by linarith [Real.pi_pos] : -Real.pi < Real.pi)]
    have h3 : 0 < Real.cosh Real.pi := Real.cosh_pos _
    have h4 : 0 < Real.cosh (2 * Real.pi) := Real.cosh_pos _
    positivity
  refine ⟨?_, ?_, hhalf_zero, hne⟩
  · simpa only [show -((1 / 2 : ℝ)⁻¹) = (-2 : ℝ) by norm_num,
      show (1 / 2 : ℝ)⁻¹ = (2 : ℝ) by norm_num] using hpw
  · simpa only [Complex.ofReal_one] using hae

end Papers.arxiv_2212_08915
