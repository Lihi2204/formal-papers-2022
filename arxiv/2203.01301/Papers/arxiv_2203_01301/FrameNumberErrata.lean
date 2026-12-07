module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Cabrelli, Ursula Molter, Daniel
   Suárez, "Frames of iterations and vector-valued model spaces", arXiv:2203.01301,
   https://arxiv.org/abs/2203.01301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01301.UnilateralFrameNumber
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Full Frame-Number Invariance, Counterexamples, and Sharp Repairs

This module completes the full `Option ℕ∞` frame-number results and formalizes compiling
counterexamples and sharp repairs for two Section 2.2 formalization notes in
*Frames of iterations and vector-valued model spaces* by Carlos Cabrelli, Ursula Molter, and Daniel
Suárez (`arXiv:2203.01301v3`):

1. **Full `Option ℕ∞` Frame Numbers**: similarity invariance of `unilateralFrameNumber` and
   `bilateralFrameNumber`, and `unilateralFrameNumber (rankOneCLM f g) = none` when
   $f, g \ne 0$ and $\|\langle g, f \rangle\| \ge 1$ (Example 2.11, lines 735–737).
2. **Note 1 (Example 2.11 / `exx3`, lines 733–734)**: when $\langle f, g \rangle = 0$, the
   paper states that $\{T^n x_j : n \in \mathbb{N}_0, j \in J\}$ is a frame if and only if
   $\{x_j : j \in J\}$ is a frame. Because $T^1 x = \langle x, g \rangle f$ is nonzero whenever
   $x \not\perp g$, the "only if" direction fails: on $\mathbb{C}^2$ with $f = e_0$, $g = e_1$,
   and $x_0 = e_1$, the single orbit $\{T^n x_0 : n \ge 0\}$ is a Parseval frame whereas $\{x_0\}$
   is not a frame (`rankOneCLM_inner_eq_zero_orbit_frame_not_generator_frame`). The sharp
   characterization is proved in `unilateralOrbit_rankOneCLM_isHilbertFrame_iff_of_inner_eq_zero`.
3. **Note 2 (Section 2.2, lines 836–864)**: in "Proof that it is enough to assume that
   $\Theta$ is inner", the paper claims that multiplying a rigid matrix $\Theta$ on the right by a
   constant unitary $V$ mapping $\mathbb{C}^{m_1} \times \{0\}^{m-m_1}$ onto its common initial
   space $E$ yields a block-diagonal matrix $\Theta V = \mathrm{diag}(\Theta_1, 0)$ with
   $\Theta_1 \in (H^\infty)^{m_1 \times m_1}$ inner. In fact, $\Theta V$ only annihilates the last
   $m - m_1$ columns (`exists_unitary_mul_rigidMatrix_eq_isometric_cols`), yielding an
   $m \times m_1$ isometric block $[\widetilde{\Theta}_1 \;\; 0]$. The genuine rigid matrix
   $\Theta(z) = \begin{bmatrix} z/\sqrt{2} & 0 \\ 1/\sqrt{2} & 0 \end{bmatrix}$ has $K_\Theta \ne 0$
   yet admits no invertible $W, V \in \mathbb{C}^{2 \times 2}$ with
   $W \Theta V = \mathrm{diag}(\Theta_1, 0)$
   (`not_exists_two_sided_invertible_counterexampleRigidMatrix_eq_blockDiag`).
-/

public section
noncomputable section

namespace Papers.arxiv_2203_01301

open MeasureTheory Complex TauCeti InnerProductSpace Filter Topology
open scoped ENNReal ComplexConjugate Matrix

/-! ### Section 1: Full `Option ℕ∞` Frame-Number Similarity Invariance -/

theorem hasCountableUnilateralOrbitFrame_conj_iff
    {H₀ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H →L[ℂ] H) :
    HasCountableUnilateralOrbitFrame
        (V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap) ↔
      HasCountableUnilateralOrbitFrame T := by
  rw [hasCountableUnilateralOrbitFrame_iff, hasCountableUnilateralOrbitFrame_iff]
  constructor
  · rintro ⟨f₀, A, B, hf₀⟩
    refine ⟨fun n ↦ V (f₀ n), ?_⟩
    apply (unilateralOrbit_isHilbertFrame_conj_iff V T (fun n ↦ V (f₀ n))).mpr
    have hsymm : (fun n : ℕ ↦ V.symm (V (f₀ n))) = f₀ := funext fun n ↦ V.symm_apply_apply _
    rw [hsymm]; exact ⟨A, B, hf₀⟩
  · rintro ⟨f, A, B, hf⟩
    exact ⟨fun n ↦ V.symm (f n), (unilateralOrbit_isHilbertFrame_conj_iff V T f).mp ⟨A, B, hf⟩⟩

/-- Similarity invariance of the full unilateral frame number
$\vartheta_+(T) \in \mathrm{Option}\, \mathbb{N}_\infty$. -/
theorem unilateralFrameNumber_conj
    {H₀ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H →L[ℂ] H) :
    unilateralFrameNumber (V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap) =
      unilateralFrameNumber T := by
  let T₀ := V.symm.toContinuousLinearMap ∘L T ∘L V.toContinuousLinearMap
  have hfin_iff : (∃ k : ℕ, HasUnilateralOrbitFrameOfCard T₀ k) ↔
      ∃ k : ℕ, HasUnilateralOrbitFrameOfCard T k :=
    exists_congr fun k ↦ hasUnilateralOrbitFrameOfCard_conj_iff V T k
  have hcnt_iff : HasCountableUnilateralOrbitFrame T₀ ↔ HasCountableUnilateralOrbitFrame T :=
    hasCountableUnilateralOrbitFrame_conj_iff V T
  by_cases hfin : ∃ k : ℕ, HasUnilateralOrbitFrameOfCard T k
  · rw [unilateralFrameNumber_eq_some_nat (hfin_iff.mpr hfin),
      unilateralFrameNumber_eq_some_nat hfin, unilateralFrameNumberNat_conj V T]
  · by_cases hcnt : HasCountableUnilateralOrbitFrame T
    · rw [unilateralFrameNumber_eq_some_top (fun h ↦ hfin (hfin_iff.mp h)) (hcnt_iff.mpr hcnt),
        unilateralFrameNumber_eq_some_top hfin hcnt]
    · rw [unilateralFrameNumber_eq_none (fun h ↦ hfin (hfin_iff.mp h))
        (fun h ↦ hcnt (hcnt_iff.mp h)), unilateralFrameNumber_eq_none hfin hcnt]

theorem hasCountableBilateralOrbitFrame_conj_iff
    {H₀ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H ≃L[ℂ] H) :
    HasCountableBilateralOrbitFrame ((V.trans T).trans V.symm) ↔
      HasCountableBilateralOrbitFrame T := by
  rw [hasCountableBilateralOrbitFrame_iff, hasCountableBilateralOrbitFrame_iff]
  constructor
  · rintro ⟨f₀, A, B, hf₀⟩
    refine ⟨fun n ↦ V (f₀ n), ?_⟩
    apply (bilateralOrbit_isHilbertFrame_conj_iff V T (fun n ↦ V (f₀ n))).mpr
    have hsymm : (fun n : ℕ ↦ V.symm (V (f₀ n))) = f₀ := funext fun n ↦ V.symm_apply_apply _
    rw [hsymm]; exact ⟨A, B, hf₀⟩
  · rintro ⟨f, A, B, hf⟩
    exact ⟨fun n ↦ V.symm (f n), (bilateralOrbit_isHilbertFrame_conj_iff V T f).mp ⟨A, B, hf⟩⟩

/-- Similarity invariance of the full bilateral frame number
$\vartheta_-(T) \in \mathrm{Option}\, \mathbb{N}_\infty$. -/
theorem bilateralFrameNumber_conj
    {H₀ H : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H₀ ≃L[ℂ] H) (T : H ≃L[ℂ] H) :
    bilateralFrameNumber ((V.trans T).trans V.symm) = bilateralFrameNumber T := by
  let T₀ := (V.trans T).trans V.symm
  have hfin_iff : (∃ k : ℕ, HasBilateralOrbitFrameOfCard T₀ k) ↔
      ∃ k : ℕ, HasBilateralOrbitFrameOfCard T k :=
    exists_congr fun k ↦ hasBilateralOrbitFrameOfCard_conj_iff V T k
  have hcnt_iff : HasCountableBilateralOrbitFrame T₀ ↔ HasCountableBilateralOrbitFrame T :=
    hasCountableBilateralOrbitFrame_conj_iff V T
  by_cases hfin : ∃ k : ℕ, HasBilateralOrbitFrameOfCard T k
  · rw [bilateralFrameNumber_eq_some_nat (hfin_iff.mpr hfin),
      bilateralFrameNumber_eq_some_nat hfin, bilateralFrameNumberNat_conj V T]
  · by_cases hcnt : HasCountableBilateralOrbitFrame T
    · rw [bilateralFrameNumber_eq_some_top (fun h ↦ hfin (hfin_iff.mp h)) (hcnt_iff.mpr hcnt),
        bilateralFrameNumber_eq_some_top hfin hcnt]
    · rw [bilateralFrameNumber_eq_none (fun h ↦ hfin (hfin_iff.mp h))
        (fun h ↦ hcnt (hcnt_iff.mp h)), bilateralFrameNumber_eq_none hfin hcnt]

/-- **Example 2.11 (`exx3`, Case 2, lines 735–737)**: a rank-1 operator
$Tx = \langle g, x \rangle f$ with $f, g \ne 0$ and $\|\langle g, f \rangle\| \ge 1$ has no
unilateral frame number ($\vartheta_+(T) = \mathrm{none}$). -/
theorem unilateralFrameNumber_rankOneCLM_eq_none_of_one_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : H} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : 1 ≤ ‖⟪g, f⟫_ℂ‖) :
    unilateralFrameNumber (rankOneCLM f g) = none := by
  refine unilateralFrameNumber_eq_none ?_ ?_
  · rintro ⟨k, hk⟩
    exact not_hasUnilateralOrbitFrameOfCard_rankOneCLM_of_one_le hfg hf hg k hk
  · rw [hasCountableUnilateralOrbitFrame_iff]
    rintro ⟨x, A, B, hx⟩
    exact not_isHilbertFrame_unilateralOrbit_rankOneCLM_of_one_le hfg hf hg x ⟨A, B, hx⟩

/-! ### Section 2: Erratum 1 — Example 2.11 (`exx3`, lines 733–734) -/

/-- **Counterexample to Example 2.11 (`exx3`, Case $\langle f, g \rangle = 0$, lines 733–734)**:
on $H = \mathbb{C}^2$ with $f = e_0$, $g = e_1$ (so $f, g \ne 0$ and $\langle g, f \rangle = 0$)
and single generator $x_0 = e_1$, the orbit $\{T^n x_0 : n \ge 0\} = \{e_1, e_0, 0, \dots\}$ is a
Parseval frame (`A = B = 1`) and $\vartheta_+(T) = 1$, yet $\{x_0\}$ is not a frame for
$\mathbb{C}^2$. -/
theorem rankOneCLM_inner_eq_zero_orbit_frame_not_generator_frame :
    let H := EuclideanSpace ℂ (Fin 2)
    let f : H := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let g : H := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    let x : Fin 1 → H := fun _ ↦ g
    f ≠ 0 ∧ g ≠ 0 ∧ ⟪g, f⟫_ℂ = 0 ∧
      IsHilbertFrame ℂ (unilateralOrbit (rankOneCLM f g) x) 1 1 ∧
      (¬ ∃ A B : ℝ, IsHilbertFrame ℂ x A B) ∧
      unilateralFrameNumberNat (rankOneCLM f g) = 1 := by
  intro H f g x
  have hsingle (i j : Fin 2) :
      (EuclideanSpace.single i (1 : ℂ)).ofLp j = if j = i then 1 else 0 := by
    simp [EuclideanSpace.single]
  have hf0 : f ≠ 0 := by
    intro h; have h0 := congrArg (fun v : H ↦ v.ofLp 0) h
    rw [hsingle] at h0; simp at h0
  have hg0 : g ≠ 0 := by
    intro h; have h1 := congrArg (fun v : H ↦ v.ofLp 1) h
    rw [hsingle] at h1; simp at h1
  have hgf : ⟪g, f⟫_ℂ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [f, g]
  have hgf_lt : ‖⟪g, f⟫_ℂ‖ < 1 := by rw [hgf, norm_zero]; exact zero_lt_one
  have hgg : ⟪g, g⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [g]
  have hfnorm : ‖f‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [f]
  have horbit_frame : IsHilbertFrame ℂ (unilateralOrbit (rankOneCLM f g) x) 1 1 := by
    rw [isHilbertFrame_iff]
    refine ⟨zero_lt_one, le_rfl, fun h ↦ ?_⟩
    have hsum1 := tsum_norm_inner_rankOneCLM_pow_sq hgf_lt g h
    let e : ℕ ≃ ℕ × Fin 1 := (Equiv.prodUnique ℕ (Fin 1)).symm
    have hcomp_eq : (fun p : ℕ × Fin 1 ↦ ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2) ∘ e =
        fun n : ℕ ↦ ‖⟪(rankOneCLM f g ^ n) g, h⟫_ℂ‖ ^ 2 := by
      ext n; simp [e, x, unilateralOrbit_apply]
    have hsum_prod : Summable (fun p : ℕ × Fin 1 ↦
        ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2) :=
      e.summable_iff.mp (hcomp_eq ▸ hsum1.1)
    have htsum_eq : (∑' p : ℕ × Fin 1,
        ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2) = ‖h‖ ^ 2 := by
      rw [← e.tsum_eq, show (∑' n : ℕ, ‖⟪unilateralOrbit (rankOneCLM f g) x (e n), h⟫_ℂ‖ ^ 2) =
          ∑' n : ℕ, ‖⟪(rankOneCLM f g ^ n) g, h⟫_ℂ‖ ^ 2 from
        tsum_congr fun n ↦ congrFun hcomp_eq n]
      rw [hsum1.2, hgg, hgf, norm_one, norm_zero, one_pow, one_mul, zero_pow two_ne_zero, sub_zero,
        inv_one, mul_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      have hinner0 : ‖⟪f, h⟫_ℂ‖ ^ 2 = ‖h.ofLp 0‖ ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [f]
      have hinner1 : ‖⟪g, h⟫_ℂ‖ ^ 2 = ‖h.ofLp 1‖ ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [g]
      rw [hinner0, hinner1, add_comm]
    exact ⟨hsum_prod, by rw [htsum_eq, one_mul], by rw [htsum_eq, one_mul]⟩
  have hnot_x : ¬ ∃ A B : ℝ, IsHilbertFrame ℂ x A B := by
    rintro ⟨A, B, hAB⟩
    rw [isHilbertFrame_iff] at hAB
    have hlow := (hAB.2.2 f).2.1
    have htsum0 : (∑' j : Fin 1, ‖⟪x j, f⟫_ℂ‖ ^ 2) = 0 := by
      rw [tsum_fintype, Fin.sum_univ_one]; simp [x, hgf]
    rw [htsum0, hfnorm, mul_one] at hlow
    linarith [hAB.1]
  have hcard1 : HasUnilateralOrbitFrameOfCard (rankOneCLM f g) 1 :=
    hasUnilateralOrbitFrameOfCard_iff.mpr ⟨x, 1, 1, horbit_frame⟩
  have hnot0 : ¬ HasUnilateralOrbitFrameOfCard (rankOneCLM f g) 0 := by
    rw [hasUnilateralOrbitFrameOfCard_iff]
    rintro ⟨y, A, B, hy⟩
    rw [isHilbertFrame_iff] at hy
    have hlow := (hy.2.2 f).2.1
    have h0 : (∑' p : ℕ × Fin 0, ‖⟪unilateralOrbit (rankOneCLM f g) y p, f⟫_ℂ‖ ^ 2) = 0 :=
      tsum_empty
    rw [h0, hfnorm, mul_one] at hlow
    linarith [hy.1]
  have hnum1 : unilateralFrameNumberNat (rankOneCLM f g) = 1 := by
    rw [unilateralFrameNumberNat_def]
    refine le_antisymm (Nat.sInf_le hcard1) (le_csInf ⟨1, hcard1⟩ fun k hk ↦ ?_)
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact absurd hk hnot0
    · exact hkpos
  exact ⟨hf0, hg0, hgf, horbit_frame, hnot_x, hnum1⟩

/-- **Sharp repair of Example 2.11 (`exx3`, Case $\langle f, g \rangle = 0$)**: when
$\langle g, f \rangle = 0$, $\{T^n x_j : n \in \mathbb{N}, j \in J\}$ is a Hilbert frame for $H$
if and only if $\{x_j : j \in J\}$ is a Bessel family and satisfies the augmented lower frame bound
$A \|h\|^2 \le \sum_j |\langle x_j, h \rangle|^2 + (\sum_j |\langle g, x_j \rangle|^2)
|\langle f, h \rangle|^2$. -/
theorem unilateralOrbit_rankOneCLM_isHilbertFrame_iff_of_inner_eq_zero
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : H} (hfg : ⟪g, f⟫_ℂ = 0) (x : J → H) :
    (∃ A B : ℝ, IsHilbertFrame ℂ (unilateralOrbit (rankOneCLM f g) x) A B) ↔
      (∃ B : ℝ, IsBesselFamily ℂ x B) ∧
        ∃ A : ℝ, 0 < A ∧ ∀ h : H,
          A * ‖h‖ ^ 2 ≤
            (∑' j : J, ‖⟪x j, h⟫_ℂ‖ ^ 2) +
              (∑' j : J, ‖⟪g, x j⟫_ℂ‖ ^ 2) * ‖⟪f, h⟫_ℂ‖ ^ 2 := by
  have hfg_lt : ‖⟪g, f⟫_ℂ‖ < 1 := by rw [hfg, norm_zero]; exact zero_lt_one
  have htsum_eq : ∀ {B : ℝ}, IsBesselFamily ℂ x B → ∀ h : H,
      (∑' p : ℕ × J, ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2) =
        (∑' j : J, ‖⟪x j, h⟫_ℂ‖ ^ 2) +
          (∑' j : J, ‖⟪g, x j⟫_ℂ‖ ^ 2) * ‖⟪f, h⟫_ℂ‖ ^ 2 := by
    intro B hB h
    rw [isBesselFamily_iff] at hB
    have hsum_h := (hB.2 h).1
    have hsum_gx : Summable (fun j : J ↦ ‖⟪g, x j⟫_ℂ‖ ^ 2) :=
      (hB.2 g).1.congr fun j ↦ by rw [← inner_conj_symm (x j) g, RCLike.norm_conj]
    let φ : ℕ × J → ℝ := fun p ↦ ‖⟪unilateralOrbit (rankOneCLM f g) x p, h⟫_ℂ‖ ^ 2
    have hsum_n : ∀ j : J, Summable (fun n : ℕ ↦ φ (n, j)) := fun j ↦ by
      simpa [φ, unilateralOrbit_apply] using (tsum_norm_inner_rankOneCLM_pow_sq hfg_lt (x j) h).1
    have htsum_n : ∀ j : J, (∑' n : ℕ, φ (n, j)) =
        ‖⟪x j, h⟫_ℂ‖ ^ 2 + ‖⟪g, x j⟫_ℂ‖ ^ 2 * ‖⟪f, h⟫_ℂ‖ ^ 2 := fun j ↦ by
      have h1 := (tsum_norm_inner_rankOneCLM_pow_sq hfg_lt (x j) h).2
      rw [hfg, norm_zero, zero_pow two_ne_zero, sub_zero, inv_one, mul_one] at h1
      simpa [φ, unilateralOrbit_apply] using h1
    have hsum_tot : Summable (fun j : J ↦ ∑' n : ℕ, φ (n, j)) := by
      simp_rw [htsum_n]; exact hsum_h.add (hsum_gx.mul_right _)
    have hsum_comm : Summable (φ ∘ Equiv.prodComm J ℕ) :=
      (summable_prod_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨hsum_n, hsum_tot⟩
    change (∑' p : ℕ × J, φ p) = _
    rw [← (Equiv.prodComm J ℕ).tsum_eq φ]
    change (∑' p : J × ℕ, (φ ∘ Equiv.prodComm J ℕ) p) = _
    rw [hsum_comm.tsum_prod' hsum_n]
    have hfun : (fun j : J ↦ ∑' n : ℕ, (φ ∘ Equiv.prodComm J ℕ) (j, n)) =
        fun j : J ↦ ‖⟪x j, h⟫_ℂ‖ ^ 2 + ‖⟪g, x j⟫_ℂ‖ ^ 2 * ‖⟪f, h⟫_ℂ‖ ^ 2 :=
      funext fun j ↦ htsum_n j
    rw [hfun, hsum_h.tsum_add (hsum_gx.mul_right _), tsum_mul_right]
  constructor
  · rintro ⟨A, B, hAB⟩
    obtain ⟨B₀, hB₀⟩ := (unilateralOrbit_rankOneCLM_isBesselFamily_iff_of_norm_inner_lt_one
      hfg_lt x).mp ⟨B, hAB.isBesselFamily⟩
    rw [isHilbertFrame_iff] at hAB
    refine ⟨⟨B₀, hB₀⟩, A, hAB.1, fun h ↦ ?_⟩
    rw [← htsum_eq hB₀ h]
    exact (hAB.2.2 h).2.1
  · rintro ⟨⟨B₀, hB₀⟩, A, hA, hlow⟩
    obtain ⟨B, hB⟩ := (unilateralOrbit_rankOneCLM_isBesselFamily_iff_of_norm_inner_lt_one
      hfg_lt x).mpr ⟨B₀, hB₀⟩
    rw [isBesselFamily_iff] at hB
    refine ⟨A, max A B, isHilbertFrame_iff.mpr ⟨hA, le_max_left A B, fun h ↦ ?_⟩⟩
    obtain ⟨hsum, hupper⟩ := hB.2 h
    refine ⟨hsum, (htsum_eq hB₀ h) ▸ hlow h,
      hupper.trans (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg _))⟩

/-! ### Section 3: Erratum 2 — Rigid Matrix Reduction (Section 2.2, lines 836–864) -/

private lemma ae_coeFn_algebraMap_hardyMultiplier (c : ℂ) :
    ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      ((algebraMap ℂ TauCeti.hardyMultiplierAlgebra c).1 : UnitAddCircle → ℂ) t = c := by
  have heq : (algebraMap ℂ TauCeti.hardyMultiplierAlgebra c).1 = c • (1 : CircleLInfty) := by
    change algebraMap ℂ CircleLInfty c = c • (1 : CircleLInfty)
    exact Algebra.algebraMap_eq_smul_one c
  rw [heq]
  filter_upwards [Lp.coeFn_smul c (1 : CircleLInfty),
    Lp.coeFn_one (E := ℂ) (μ := AddCircle.haarAddCircle (T := 1))] with t hsmul h1
  rw [hsmul, Pi.smul_apply, h1, Pi.one_apply, smul_eq_mul, mul_one]

/-- The coordinate multiplier $z \in H^\infty(\mathbb{T})$. -/
private noncomputable def coordMultiplier : TauCeti.hardyMultiplierAlgebra :=
  ⟨fourierLp (T := 1) ∞ (1 : ℤ),
    (TauCeti.fourierLp_mem_hardyMultiplierAlgebra_iff 1).mpr zero_le_one⟩

private lemma evalHInftyDisk_coordMultiplier (z : ℂ) :
    evalHInftyDisk coordMultiplier z = z := by
  rw [evalHInftyDisk_def]
  have h1 : TauCeti.toeplitz coordMultiplier.1 (TauCeti.hardyBasis 0) = TauCeti.hardyBasis 1 := by
    change TauCeti.toeplitz (fourierLp (T := 1) ∞ (1 : ℤ)) (TauCeti.hardyBasis 0) = _
    rw [← TauCeti.hardyShift_def]
    exact TauCeti.hardyShift_hardyBasis 0
  rw [h1, TauCeti.HardySpace.diskFunction_hardyBasis, pow_one]

/-- The $2 \times 2$ rigid matrix
$\Theta(z) = \begin{bmatrix} z/\sqrt{2} & 0 \\ 1/\sqrt{2} & 0 \end{bmatrix}$ in
$(H^\infty)^{2 \times 2}$, which has constant initial space $\mathbb{C} \times \{0\}$
($m_1 = 1 < 2$) and non-constant final space $\mathrm{span}\{(e^{it}, 1)^{\mathsf{T}}\}$. -/
noncomputable def counterexampleRigidMatrix : HInftyMatrix 2 2 :=
  let c : TauCeti.hardyMultiplierAlgebra :=
    algebraMap ℂ TauCeti.hardyMultiplierAlgebra ((Real.sqrt 2 : ℂ)⁻¹)
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then c * coordMultiplier else c) else 0

/-- `counterexampleRigidMatrix` is a rigid matrix with initial-space projection
$P = \mathrm{diag}(1, 0)$. -/
theorem isRigidMatrix_counterexampleRigidMatrix : IsRigidMatrix counterexampleRigidMatrix := by
  rw [isRigidMatrix_iff]
  let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 0]
  refine ⟨P, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  · have hsqrt2 : ((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      have hreal : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      rw [hreal, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      simp
    have hc_ae := ae_coeFn_algebraMap_hardyMultiplier ((Real.sqrt 2 : ℂ)⁻¹)
    have hcz_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (((algebraMap ℂ TauCeti.hardyMultiplierAlgebra ((Real.sqrt 2 : ℂ)⁻¹) *
            coordMultiplier).1 : CircleLInfty) : UnitAddCircle → ℂ) t =
          (Real.sqrt 2 : ℂ)⁻¹ * fourier (T := 1) (1 : ℤ) t := by
      filter_upwards [Lp.coeFn_mul
          (algebraMap ℂ TauCeti.hardyMultiplierAlgebra ((Real.sqrt 2 : ℂ)⁻¹)).1
          coordMultiplier.1, hc_ae, coeFn_fourierLp (T := 1) ∞ (1 : ℤ)] with t hmul hc hf
      change (((algebraMap ℂ TauCeti.hardyMultiplierAlgebra ((Real.sqrt 2 : ℂ)⁻¹)).1 *
          coordMultiplier.1 : CircleLInfty) : UnitAddCircle → ℂ) t = _
      rw [hmul, Pi.mul_apply, hc]
      change _ * ((fourierLp (T := 1) ∞ (1 : ℤ) : CircleLInfty) : UnitAddCircle → ℂ) t = _
      rw [hf]
    have h0_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        ((0 : CircleLInfty) : UnitAddCircle → ℂ) t = 0 :=
      Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))
    filter_upwards [hc_ae, hcz_ae, h0_ae] with t hct hczt h0t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        evalHInftyMatrixCircle_apply, counterexampleRigidMatrix, Matrix.of_apply,
        Fin.isValue, ↓reduceIte, P, Matrix.diagonal_apply, Fin.zero_eta, Fin.mk_one,
        zero_ne_one, one_ne_zero]
    · rw [hczt, hct, star_mul]
      have hfour : star (fourier (T := 1) (1 : ℤ) t) * fourier (T := 1) (1 : ℤ) t = 1 := by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          fourier_apply]
        have h1 : ‖(((1 : ℤ) • t).toCircle : ℂ)‖ = 1 := Circle.norm_coe _
        rw [h1, one_pow, Complex.ofReal_one]
      calc star (fourier (T := 1) (1 : ℤ) t) * star ((Real.sqrt 2 : ℂ)⁻¹) *
              ((Real.sqrt 2 : ℂ)⁻¹ * fourier (T := 1) (1 : ℤ) t) +
            star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹
          = (star (fourier (T := 1) (1 : ℤ) t) * fourier (T := 1) (1 : ℤ) t) *
              (((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹)) +
            (((Real.sqrt 2 : ℂ)⁻¹) * star ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
        _ = 1 * (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ := by rw [hfour, hsqrt2]
        _ = 1 := by ring
    · change star _ * ((0 : CircleLInfty) : UnitAddCircle → ℂ) t +
          star _ * ((0 : CircleLInfty) : UnitAddCircle → ℂ) t = 0
      rw [h0t]; ring
    · change star (((0 : CircleLInfty) : UnitAddCircle → ℂ) t) * _ +
          star (((0 : CircleLInfty) : UnitAddCircle → ℂ) t) * _ = 0
      rw [h0t, star_zero]; ring
    · change star (((0 : CircleLInfty) : UnitAddCircle → ℂ) t) *
          ((0 : CircleLInfty) : UnitAddCircle → ℂ) t +
        star (((0 : CircleLInfty) : UnitAddCircle → ℂ) t) *
          ((0 : CircleLInfty) : UnitAddCircle → ℂ) t = 0
      rw [h0t, star_zero]; ring

/-- The model space $K_\Theta$ for `counterexampleRigidMatrix` is nontrivial (contains
$(e_0, 0)$). -/
theorem vecModelSpace_counterexampleRigidMatrix_ne_bot :
    vecModelSpace counterexampleRigidMatrix ≠ ⊥ := by
  let v : FinHardySpace 2 := lp.single 2 (0 : Fin 2) (TauCeti.hardyBasis 0)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := congrArg (fun u : FinHardySpace 2 ↦ u 0) hv0
    rw [lp.single_apply_self] at h0
    have hnorm := congrArg norm h0
    rw [(TauCeti.hardyBasis.orthonormal).1 0] at hnorm
    change (1 : ℝ) = ‖(0 : TauCeti.HardySpace)‖ at hnorm
    rw [norm_zero] at hnorm
    norm_num at hnorm
  have hv_mem : v ∈ vecModelSpace counterexampleRigidMatrix := by
    rw [vecModelSpace_eq_ker_matrixToeplitzStar, LinearMap.mem_ker]
    ext1; ext1 j
    change matrixToeplitzStar counterexampleRigidMatrix v j = 0
    rw [matrixToeplitzStar_apply, Fin.sum_univ_two]
    have hv1 : v 1 = 0 := lp.single_apply_ne 2 (0 : Fin 2) _ (by decide)
    rw [hv1, map_zero, add_zero]
    fin_cases j
    · change TauCeti.toeplitz (star ((algebraMap ℂ TauCeti.hardyMultiplierAlgebra
        ((Real.sqrt 2 : ℂ)⁻¹) * coordMultiplier).1)) (TauCeti.hardyBasis 0) = 0
      rw [← TauCeti.adjoint_toeplitz]
      have hcomp : TauCeti.toeplitz ((algebraMap ℂ TauCeti.hardyMultiplierAlgebra
            ((Real.sqrt 2 : ℂ)⁻¹) * coordMultiplier).1) =
          (TauCeti.toeplitz (algebraMap ℂ TauCeti.hardyMultiplierAlgebra
            ((Real.sqrt 2 : ℂ)⁻¹)).1).comp TauCeti.hardyShift := by
        change TauCeti.toeplitz ((algebraMap ℂ TauCeti.hardyMultiplierAlgebra
            ((Real.sqrt 2 : ℂ)⁻¹)).1 * coordMultiplier.1) = _
        rw [← TauCeti.toeplitz_comp_of_analytic _ _
          ((TauCeti.mem_hardyMultiplierAlgebra_iff _).mp coordMultiplier.2)]
        congr 1
        exact TauCeti.hardyShift_def.symm
      rw [hcomp, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
      have hadj_c : (TauCeti.toeplitz (algebraMap ℂ TauCeti.hardyMultiplierAlgebra
            ((Real.sqrt 2 : ℂ)⁻¹)).1).adjoint (TauCeti.hardyBasis 0) =
          star ((Real.sqrt 2 : ℂ)⁻¹) • TauCeti.hardyBasis 0 := by
        refine ext_inner_left ℂ fun y ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right]
        change ⟪TauCeti.toeplitz (algebraMap ℂ CircleLInfty ((Real.sqrt 2 : ℂ)⁻¹)) y,
          TauCeti.hardyBasis 0⟫_ℂ = _
        rw [TauCeti.toeplitz_algebraMap, smul_apply,
          ContinuousLinearMap.id_apply, inner_smul_left]
        rfl
      rw [hadj_c, map_smul]
      have hker : TauCeti.hardyShift.adjoint (TauCeti.hardyBasis 0) = 0 := by
        apply TauCeti.hardyBasis.repr.injective
        ext n
        rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, inner_zero_right,
          ContinuousLinearMap.adjoint_inner_right, TauCeti.hardyShift_hardyBasis]
        rw [orthonormal_iff_ite.mp TauCeti.hardyBasis.orthonormal (n + 1) 0]
        simp
      rw [hker, smul_zero]
    · change TauCeti.toeplitz (star (0 : CircleLInfty)) (v 0) = 0
      rw [star_zero, map_zero, zero_apply]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hv_mem
  exact hv_ne hv_mem

/-- **Counterexample to Section 2.2 ("Proof that it is enough to assume that $\Theta$ is inner",
lines 836–864)**: there exist NO invertible constant matrices $W, V \in \mathbb{C}^{2 \times 2}$
(in particular no unitary $V$ with $W = I_2$) and $\Theta_1 \in (H^\infty)^{1 \times 1}$ such that
$W \Theta V = \mathrm{diag}(\Theta_1, 0)$ for `counterexampleRigidMatrix`. -/
theorem not_exists_two_sided_invertible_counterexampleRigidMatrix_eq_blockDiag :
    ¬ ∃ (W V : Matrix (Fin 2) (Fin 2) ℂ) (Θ₁ : HInftyMatrix 1 1),
        IsUnit W.det ∧ IsUnit V.det ∧
          constHInftyMatrix W * counterexampleRigidMatrix * constHInftyMatrix V =
            blockDiagHInftyMatrix Θ₁ (0 : HInftyMatrix 1 1) := by
  rintro ⟨W, V, Θ₁, hW, hV, heq⟩
  have heval {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      W * evalHInftyMatrixDisk counterexampleRigidMatrix z * V =
        evalHInftyMatrixDisk (blockDiagHInftyMatrix Θ₁ (0 : HInftyMatrix 1 1)) z := by
    have h := congrArg (fun M : HInftyMatrix 2 2 ↦ evalHInftyMatrixDisk M z) heq
    rw [evalHInftyMatrixDisk_mul _ _ hz, evalHInftyMatrixDisk_mul _ _ hz] at h
    have hconst (A : Matrix (Fin 2) (Fin 2) ℂ) :
        evalHInftyMatrixDisk (constHInftyMatrix A) z = A := by
      ext i j
      rw [evalHInftyMatrixDisk_apply, constHInftyMatrix_apply, evalHInftyDisk_algebraMap _ hz]
    rwa [hconst W, hconst V] at h
  have hrow1 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (j : Fin 2) :
      (W * evalHInftyMatrixDisk counterexampleRigidMatrix z * V) 1 j = 0 := by
    rw [heval hz, evalHInftyMatrixDisk_apply]
    fin_cases j
    · change evalHInftyDisk
        (blockDiagHInftyMatrix Θ₁ (0 : HInftyMatrix 1 1) (Fin.natAdd 1 0) (Fin.castAdd 1 0)) z = 0
      rw [blockDiagHInftyMatrix_natAdd_castAdd, evalHInftyDisk_zero]
    · change evalHInftyDisk
        (blockDiagHInftyMatrix Θ₁ (0 : HInftyMatrix 1 1) (Fin.natAdd 1 0) (Fin.natAdd 1 0)) z = 0
      rw [blockDiagHInftyMatrix_natAdd_natAdd, Matrix.zero_apply, evalHInftyDisk_zero]
  have hmulV_row1 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      ∀ j : Fin 2, (W * evalHInftyMatrixDisk counterexampleRigidMatrix z) 1 j = 0 := by
    let Vinv : Matrix (Fin 2) (Fin 2) ℂ := V⁻¹
    have hVVinv : V * Vinv = 1 := Matrix.mul_nonsing_inv V hV
    intro j
    have h1 : ((W * evalHInftyMatrixDisk counterexampleRigidMatrix z * V) * Vinv) 1 j = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ ↦ by rw [hrow1 hz r, zero_mul]
    rwa [Matrix.mul_assoc, hVVinv, Matrix.mul_one] at h1
  have hcol0 {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      W 1 0 * ((Real.sqrt 2 : ℂ)⁻¹ * z) + W 1 1 * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by
    have h := hmulV_row1 hz 0
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    have h00 : evalHInftyMatrixDisk counterexampleRigidMatrix z 0 0 = (Real.sqrt 2 : ℂ)⁻¹ * z := by
      rw [evalHInftyMatrixDisk_apply]
      change evalHInftyDisk
        (algebraMap ℂ TauCeti.hardyMultiplierAlgebra ((Real.sqrt 2 : ℂ)⁻¹) * coordMultiplier) z = _
      rw [evalHInftyDisk_mul _ _ hz, evalHInftyDisk_algebraMap _ hz,
        evalHInftyDisk_coordMultiplier]
    have h10 : evalHInftyMatrixDisk counterexampleRigidMatrix z 1 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
      rw [evalHInftyMatrixDisk_apply]
      change evalHInftyDisk
        (algebraMap ℂ TauCeti.hardyMultiplierAlgebra ((Real.sqrt 2 : ℂ)⁻¹)) z = _
      rw [evalHInftyDisk_algebraMap _ hz]
    rwa [h00, h10] at h
  have hsqrt_ne : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
  have hW11 : W 1 1 = 0 := by
    have h0 := hcol0 (Metric.mem_ball_self zero_lt_one)
    rw [mul_zero, mul_zero, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right hsqrt_ne
  have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hW10 : W 1 0 = 0 := by
    have h1 := hcol0 hhalf_mem
    rw [hW11, zero_mul, add_zero] at h1
    have hfac_ne : (Real.sqrt 2 : ℂ)⁻¹ * ((1 / 2 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero hsqrt_ne (by norm_num)
    exact (mul_eq_zero.mp h1).resolve_right hfac_ne
  have hdet0 : W.det = 0 := by
    rw [Matrix.det_fin_two, hW10, hW11]; ring
  exact hW.ne_zero hdet0

/-- **Sharp repair of the rigid matrix column reduction (Section 2.2, lines 836–852)**:
for any rigid matrix $\Theta \in (H^\infty)^{m \times m}$ with initial-space projection $P$,
there exist $m_1, m_2 \in \mathbb{N}$ with $m_1 + m_2 = m$, a unitary matrix
$V \in \mathbb{C}^{m \times m}$, and a rectangular isometric ($m \times m_1$ inner) matrix
$\widetilde{\Theta}_1 \in (H^\infty)^{m \times m_1}$ (satisfying
$\widetilde{\Theta}_1(t)^* \widetilde{\Theta}_1(t) = I_{m_1}$ a.e. on $\mathbb{T}$) such that
the first $m_1$ columns of $\Theta V$ equal $\widetilde{\Theta}_1$ and the remaining $m_2$ columns
vanish identically. -/
theorem exists_unitary_mul_rigidMatrix_eq_isometric_cols {m : ℕ}
    {Θ : HInftyMatrix m m} (hΘ : IsRigidMatrix Θ) :
    ∃ (m₁ m₂ : ℕ) (hsum : m₁ + m₂ = m) (V : Matrix (Fin m) (Fin m) ℂ)
      (Θ₁ : HInftyMatrix m m₁),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        (evalHInftyMatrixCircle Θ₁ t)ᴴ * evalHInftyMatrixCircle Θ₁ t = 1) ∧
      (∀ (i : Fin m) (j : Fin m₁),
        (Θ * constHInftyMatrix V) i (Fin.cast hsum (Fin.castAdd m₂ j)) = Θ₁ i j) ∧
      (∀ (i : Fin m) (j : Fin m₂),
        (Θ * constHInftyMatrix V) i (Fin.cast hsum (Fin.natAdd m₁ j)) = 0) := by
  classical
  obtain ⟨P, hP2, hPH, hae⟩ := isRigidMatrix_iff.mp hΘ
  have hPherm : P.IsHermitian := hPH
  let ev : Fin m → ℝ := hPherm.eigenvalues
  have hev_bool : ∀ k : Fin m, ev k = 1 ∨ ev k = 0 := by
    intro k
    have hmul : P *ᵥ ⇑(hPherm.eigenvectorBasis k) = (ev k : ℂ) • ⇑(hPherm.eigenvectorBasis k) :=
      hPherm.mulVec_eigenvectorBasis k
    have hsq : (ev k : ℂ) ^ 2 • ⇑(hPherm.eigenvectorBasis k) =
        (ev k : ℂ) • ⇑(hPherm.eigenvectorBasis k) := by
      calc (ev k : ℂ) ^ 2 • ⇑(hPherm.eigenvectorBasis k)
          = (ev k : ℂ) • ((ev k : ℂ) • ⇑(hPherm.eigenvectorBasis k)) := by
            rw [smul_smul, sq]
        _ = (ev k : ℂ) • (P *ᵥ ⇑(hPherm.eigenvectorBasis k)) := by rw [← hmul]
        _ = P *ᵥ ((ev k : ℂ) • ⇑(hPherm.eigenvectorBasis k)) := by rw [Matrix.mulVec_smul]
        _ = P *ᵥ (P *ᵥ ⇑(hPherm.eigenvectorBasis k)) := by rw [← hmul]
        _ = (P * P) *ᵥ ⇑(hPherm.eigenvectorBasis k) := by rw [Matrix.mulVec_mulVec]
        _ = P *ᵥ ⇑(hPherm.eigenvectorBasis k) := by rw [hP2]
        _ = (ev k : ℂ) • ⇑(hPherm.eigenvectorBasis k) := hmul
    have hne : (⇑(hPherm.eigenvectorBasis k) : Fin m → ℂ) ≠ 0 := by
      intro h0
      have h1 := (hPherm.eigenvectorBasis.orthonormal).1 k
      have h0' : hPherm.eigenvectorBasis k = 0 := by ext i; exact congrFun h0 i
      rw [h0', norm_zero] at h1; norm_num at h1
    have hcoeff : (ev k : ℂ) ^ 2 = (ev k : ℂ) := by
      by_contra hne_c
      have hsub : ((ev k : ℂ) ^ 2 - (ev k : ℂ)) • ⇑(hPherm.eigenvectorBasis k) = 0 := by
        rw [sub_smul, hsq, sub_self]
      rcases smul_eq_zero.mp hsub with hc | hv
      · exact hne_c (sub_eq_zero.mp hc)
      · exact hne hv
    have hreal : ev k ^ 2 = ev k := by exact_mod_cast hcoeff
    have hfac : ev k * (ev k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inr h0
    · exact Or.inl (sub_eq_zero.mp h1)
  let S₁ : Finset (Fin m) := Finset.univ.filter fun k ↦ ev k = 1
  let S₂ : Finset (Fin m) := Finset.univ.filter fun k ↦ ev k ≠ 1
  let m₁ := S₁.card
  let m₂ := S₂.card
  have hsum : m₁ + m₂ = m := by
    have hdisj : Disjoint S₁ S₂ :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext k; simp [S₁, S₂, em]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  let e₁ : Fin m₁ ≃ S₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
  let e₂ : Fin m₂ ≃ S₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm
  let perm : Fin (m₁ + m₂) ≃ Fin m :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr e₁ e₂)).trans
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun k ↦
          if hk : ev k = 1 then Sum.inl ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
          else Sum.inr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
        left_inv := fun s ↦ by
          rcases s with ⟨k, hk⟩ | ⟨k, hk⟩
          · simp [(Finset.mem_filter.mp hk).2]
          · simp [(Finset.mem_filter.mp hk).2]
        right_inv := fun k ↦ by by_cases hk : ev k = 1 <;> simp [hk] }
  let U : Matrix (Fin m) (Fin m) ℂ := (hPherm.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  let σ : Fin m ≃ Fin m := (finCongr hsum.symm).trans perm
  let V : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j ↦ U i (σ j)
  have hU_mem := hPherm.eigenvectorUnitary.2
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hV1 : Vᴴ * V = 1 := by
    ext i j
    have h := congrFun (congrFun hU1 (σ i)) (σ j)
    simpa [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, σ.injective.eq_iff]
      using h
  have hV2 : V * Vᴴ = 1 := by
    ext i j
    have h := congrFun (congrFun hU2 i) j
    rw [Matrix.mul_apply] at h ⊢
    rw [← h]
    exact Equiv.sum_comp σ fun r ↦ U i r * star (U j r)
  have hVPV : Vᴴ * P * V = Matrix.diagonal (fun j : Fin m ↦ (ev (σ j) : ℂ)) := by
    have hspec := hPherm.spectral_theorem
    have hUPU : Uᴴ * P * U = Matrix.diagonal (RCLike.ofReal ∘ ev) := by
      have h1 : P = U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hspec
      calc Uᴴ * P * U
          = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ ev) * Uᴴ) * U := by rw [← h1]
        _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ ev) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (RCLike.ofReal ∘ ev) := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    ext i j
    have hij := congrFun (congrFun hUPU (σ i)) (σ j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hij ⊢
    have hlhs : (∑ x : Fin m, (∑ x_1 : Fin m, star (U x_1 (σ i)) * P x_1 x) * U x (σ j)) =
        (Matrix.diagonal (RCLike.ofReal ∘ ev)) (σ i) (σ j) := hij
    simpa [V, Matrix.diagonal_apply, σ.injective.eq_iff] using hlhs
  have hev_left : ∀ j : Fin m₁, ev (σ (Fin.cast hsum (Fin.castAdd m₂ j))) = 1 := fun j ↦ by
    have hcast : finCongr hsum.symm (Fin.cast hsum (Fin.castAdd m₂ j)) = Fin.castAdd m₂ j := by
      ext; simp
    change ev (perm (finCongr hsum.symm (Fin.cast hsum (Fin.castAdd m₂ j)))) = 1
    rw [hcast]
    have hmem : (e₁ j).1 ∈ S₁ := (e₁ j).2
    simpa [perm, finSumFinEquiv] using (Finset.mem_filter.mp hmem).2
  have hev_right : ∀ j : Fin m₂, ev (σ (Fin.cast hsum (Fin.natAdd m₁ j))) = 0 := fun j ↦ by
    have hcast : finCongr hsum.symm (Fin.cast hsum (Fin.natAdd m₁ j)) = Fin.natAdd m₁ j := by
      ext; simp
    change ev (perm (finCongr hsum.symm (Fin.cast hsum (Fin.natAdd m₁ j)))) = 0
    rw [hcast]
    have hmem : (e₂ j).1 ∈ S₂ := (e₂ j).2
    have hne1 : ev (e₂ j).1 ≠ 1 := (Finset.mem_filter.mp hmem).2
    have hval : perm (Fin.natAdd m₁ j) = (e₂ j).1 := by simp [perm, finSumFinEquiv]
    rw [hval]
    exact (hev_bool _).resolve_left hne1
  let Ψ : HInftyMatrix m m := Θ * constHInftyMatrix V
  let Θ₁ : HInftyMatrix m m₁ := Matrix.of fun i j ↦ Ψ i (Fin.cast hsum (Fin.castAdd m₂ j))
  have hΨ_ae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      evalHInftyMatrixCircle Ψ t = evalHInftyMatrixCircle Θ t * V := by
    have hentry : ∀ i j : Fin m, ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
        evalHInftyMatrixCircle Ψ t i j = (evalHInftyMatrixCircle Θ t * V) i j := by
      intro i j
      simp only [evalHInftyMatrixCircle_apply, Ψ, Matrix.mul_apply, constHInftyMatrix_apply]
      have hsum_ae : ∀ s : Finset (Fin m), ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
          ((∑ r ∈ s, Θ i r * algebraMap ℂ TauCeti.hardyMultiplierAlgebra (V r j)).1 :
            UnitAddCircle → ℂ) t =
            ∑ r ∈ s, ((Θ i r).1 : UnitAddCircle → ℂ) t * V r j := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht
          change ((0 : CircleLInfty) : UnitAddCircle → ℂ) t = 0
          rw [ht, Pi.zero_apply]
        | @insert r s hr ih =>
          filter_upwards [ih,
            Lp.coeFn_add (Θ i r * algebraMap ℂ TauCeti.hardyMultiplierAlgebra (V r j)).1
              (∑ q ∈ s, Θ i q * algebraMap ℂ TauCeti.hardyMultiplierAlgebra (V q j)).1,
            Lp.coeFn_mul (Θ i r).1
              (algebraMap ℂ TauCeti.hardyMultiplierAlgebra (V r j)).1,
            ae_coeFn_algebraMap_hardyMultiplier (V r j)] with t hih hadd hmul hc
          rw [Finset.sum_insert hr, Finset.sum_insert hr]
          change ((_ + _ : CircleLInfty) : UnitAddCircle → ℂ) t = _
          rw [hadd, Pi.add_apply, hih]
          congr 1
          change (((Θ i r).1 * (algebraMap ℂ TauCeti.hardyMultiplierAlgebra (V r j)).1 :
            CircleLInfty) : UnitAddCircle → ℂ) t = _
          rw [hmul, Pi.mul_apply, hc]
      exact hsum_ae Finset.univ
    exact (MeasureTheory.ae_all_iff.mpr fun i ↦
      MeasureTheory.ae_all_iff.mpr fun j ↦ hentry i j).mono fun _ ht ↦ Matrix.ext fun i j ↦ ht i j
  have hΨ_gram : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 1),
      (evalHInftyMatrixCircle Ψ t)ᴴ * evalHInftyMatrixCircle Ψ t =
        Matrix.diagonal (fun j : Fin m ↦ (ev (σ j) : ℂ)) := by
    filter_upwards [hΨ_ae, hae] with t hΨt hΘt
    calc (evalHInftyMatrixCircle Ψ t)ᴴ * evalHInftyMatrixCircle Ψ t
        = (evalHInftyMatrixCircle Θ t * V)ᴴ * (evalHInftyMatrixCircle Θ t * V) := by rw [hΨt]
      _ = Vᴴ * ((evalHInftyMatrixCircle Θ t)ᴴ * evalHInftyMatrixCircle Θ t) * V := by
          rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * P * V := by rw [hΘt]
      _ = Matrix.diagonal (fun j : Fin m ↦ (ev (σ j) : ℂ)) := hVPV
  refine ⟨m₁, m₂, hsum, V, Θ₁, hV1, hV2, ?_, fun _ _ ↦ rfl, ?_⟩
  · filter_upwards [hΨ_gram] with t ht
    ext j₁ j₂
    have h12 := congrFun (congrFun ht (Fin.cast hsum (Fin.castAdd m₂ j₁)))
      (Fin.cast hsum (Fin.castAdd m₂ j₂))
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at h12 ⊢
    by_cases hij : j₁ = j₂
    · subst hij
      simpa [Θ₁, hev_left j₁] using h12
    · have hne : Fin.cast hsum (Fin.castAdd m₂ j₁) ≠ Fin.cast hsum (Fin.castAdd m₂ j₂) :=
        fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))
      simpa [Θ₁, hij, hne] using h12
  · intro i j
    apply Subtype.ext; apply Lp.ext
    filter_upwards [hΨ_gram, Lp.coeFn_zero ℂ ∞ (AddCircle.haarAddCircle (T := 1))] with t ht h0t
    have hdiag := congrFun (congrFun ht (Fin.cast hsum (Fin.natAdd m₁ j)))
      (Fin.cast hsum (Fin.natAdd m₁ j))
    rw [Matrix.diagonal_apply_eq, hev_right j, Complex.ofReal_zero] at hdiag
    have hre := congrArg RCLike.re hdiag
    rw [Matrix.mul_apply, map_sum, RCLike.zero_re] at hre
    have hsum_norm : ∑ r : Fin m, ‖((Ψ r (Fin.cast hsum (Fin.natAdd m₁ j))).1 :
        UnitAddCircle → ℂ) t‖ ^ 2 = 0 := by
      rw [← hre]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.conjTranspose_apply, evalHInftyMatrixCircle_apply,
        Complex.star_def, ← Complex.normSq_eq_conj_mul_self, RCLike.re_eq_complex_re,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hi0 : ‖((Ψ i (Fin.cast hsum (Fin.natAdd m₁ j))).1 : UnitAddCircle → ℂ) t‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ sq_nonneg _).mp hsum_norm i (Finset.mem_univ i)
    change ((Ψ i (Fin.cast hsum (Fin.natAdd m₁ j))).1 : UnitAddCircle → ℂ) t =
      ((0 : CircleLInfty) : UnitAddCircle → ℂ) t
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hi0), h0t, Pi.zero_apply]

end Papers.arxiv_2203_01301
