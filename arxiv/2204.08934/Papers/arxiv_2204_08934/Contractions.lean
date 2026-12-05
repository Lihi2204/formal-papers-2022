module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Mohamed Rossafi,
   "$\varphi-$fixed point theorems in $C^{\ast}-$algebra valued partial metric spaces",
   arXiv:2204.08934, https://arxiv.org/abs/2204.08934. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08934.Defs
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Tactic

/-!
# $\varphi$-Fixed Point Theorems for $(F, \varphi)$-Contractions (`arXiv:2204.08934v1`, §3.1)

Formalization of Theorems 3.7, 3.11, and 3.13, Remark 3.9, and Examples 3.8 and 3.14 of Hafida
Massit and Mohamed Rossafi, *$\varphi$-fixed point theorems in $C^{\ast}$-algebra valued partial
metric spaces* (`arXiv:2204.08934v1`, `main.tex` lines 212–519), under standard Lean axioms.

## Main declarations

- **Theorem 3.7** (`main.tex`, lines 212–289): `theorem_3_7_subset`, `theorem_3_7_isPhiPicard`,
  `theorem_3_7_error_bound`, `theorem_3_7`.
- **Example 3.8 & Remark 3.9** (`main.tex`, lines 290–309): `example_3_8_rawDist`,
  `erratum_example_3_8_not_isCStarMetric`, `example_3_8_repairedDist`, `example_3_8_phi`,
  `example_3_8_T`, `isCStarMetric_example_3_8_repairedDist`,
  `isComplete_example_3_8_repairedDist`, `isSeqLowerSemicontinuous_example_3_8_phi`,
  `isFPhiContraction_example_3_8`, `example_3_8_repaired`, `remark_3_9_banach_contraction`.
- **Theorem 3.11** (`main.tex`, lines 317–397): `theorem_3_11_subset`,
  `theorem_3_11_isWeaklyPhiPicard`, `theorem_3_11_error_bound`, `theorem_3_11`,
  `erratum_theorem_3_11_proof_not_unique`.
- **Theorem 3.13 & Example 3.14** (`main.tex`, lines 408–519): `theorem_3_13_subset`,
  `theorem_3_13_isWeaklyPhiPicard`, `theorem_3_13_error_bound`, `theorem_3_13`,
  `isPhiPicard_of_isFPhiWeakContraction_of_add_lt_one`, `erratum_theorem_3_13_proof_not_unique`,
  `example_3_14_dist`, `example_3_14_F`, `example_3_14_phi`, `example_3_14_T`,
  `isCStarMetric_example_3_14_dist`, `isComplete_example_3_14_dist`,
  `isSeqLowerSemicontinuous_example_3_14_phi`, `isFPhiWeakContraction_example_3_14`,
  `isPhiFixedPoint_example_3_14_zero`, `erratum_example_3_14_not_controlFunction`,
  `example_3_14_repaired`, `isPhiPicard_example_3_14`.

## Source correspondence

- `main.tex`:
  - Theorem 3.7 (lines 212–289), Example 3.8 (lines 290–306), Remark 3.9 (lines 307–309).
  - Theorem 3.11 (lines 317–397).
  - Theorem 3.13 (lines 408–492), Example 3.14 (lines 493–519).

## Source discrepancies

- Example 3.8 (`main.tex`, line 292): $d(x, y) = (0, x + y)$ on $[0, 1]$ fails $d(x, x) = 0$
  (`erratum_example_3_8_not_isCStarMetric`); repaired by $d(x, y) = (0, |x - y|)$
  (`example_3_8_repaired`).
- Theorem 3.11 proof (`main.tex`, lines 369–389): the proof applies full contraction and claims
  uniqueness, which fails for graphic contractions (`erratum_theorem_3_11_proof_not_unique`);
  the theorem statement itself holds verbatim (`theorem_3_11`).
- Theorem 3.13 proof (`main.tex`, lines 475–484): the proof claims uniqueness by dropping the
  $\alpha$-term, which fails when $k + \alpha \ge 1$ (`erratum_theorem_3_13_proof_not_unique`);
  the theorem statement itself holds verbatim (`theorem_3_13`), and uniqueness holds under
  $k + \alpha < 1$ (`isPhiPicard_of_isFPhiWeakContraction_of_add_lt_one`).
- Example 3.14 (`main.tex`, line 504): $F(A, B, C) = A^2 + B + C$ fails `(F1)` at
  $A = \frac{1}{2} I$ (`erratum_example_3_14_not_controlFunction`); repaired by
  $F(A, B, C) = A + B + C$ (`example_3_14_repaired`).
See `Papers/arxiv_2204_08934/README.md`.
-/

public section

namespace Papers.arxiv_2204_08934

open CStarValuedMetric Filter Set
open scoped Topology ComplexOrder MatrixOrder Matrix.Norms.L2Operator Papers.arxiv_2204_08934

/-! ### 2. Theorem 3.7: $(F, \varphi)$-Contractions -/

section Theorem37

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma graphic_orbit_bound {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} (hk0 : 0 ≤ k) (hT : IsGraphicFPhiContraction d φ F k T) (x : X) (n : ℕ) :
    F (d (T^[n + 1] x) (T^[n] x)) (φ (T^[n + 1] x)) (φ (T^[n] x)) ≤
      (k ^ n) • F (d (T x) x) (φ (T x)) (φ x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := isGraphicFPhiContraction_iff.mp hT (T^[n] x)
    simp only [Function.iterate_succ_apply'] at hstep ih ⊢
    calc
      F (d (T (T (T^[n] x))) (T (T^[n] x))) (φ (T (T (T^[n] x)))) (φ (T (T^[n] x)))
        ≤ k • F (d (T (T^[n] x)) (T^[n] x)) (φ (T (T^[n] x))) (φ (T^[n] x)) := hstep
      _ ≤ k • ((k ^ n) • F (d (T x) x) (φ (T x)) (φ x)) := smul_le_smul_of_nonneg_left ih hk0
      _ = (k ^ (n + 1)) • F (d (T x) x) (φ (T x)) (φ x) := by rw [smul_smul, pow_succ']

omit [StarOrderedRing A] in
/-- Every $(F, \varphi)$-contraction is a graphic $(F, \varphi)$-contraction. -/
theorem IsFPhiContraction.isGraphicFPhiContraction {d : X → X → A} {φ : X → A}
    {F : A → A → A → A} {k : ℝ} {T : X → X} (hT : IsFPhiContraction d φ F k T) :
    IsGraphicFPhiContraction d φ F k T :=
  isGraphicFPhiContraction_iff.mpr fun x ↦ isFPhiContraction_iff.mp hT (T x) x

/-- **Theorem 3.7(i)** (`main.tex`, line 222): $F_T \subseteq Z_\varphi$ for any
$(F, \varphi)$-contraction with $k < 1$. -/
theorem theorem_3_7_subset {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ} {T : X → X}
    (hd : IsCStarMetric d) (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F) (hk1 : k < 1)
    (hT : IsFPhiContraction d φ F k T) : fixedPointSet T ⊆ zeroSet φ := by
  intro u hu
  rw [mem_fixedPointSet_iff] at hu; rw [mem_zeroSet_iff]
  have h1 := isFPhiContraction_iff.mp hT u u
  rw [hu, hd.self] at h1
  exact phi_eq_zero_of_self_le_smul hφ hF hk1 h1

private lemma eq_of_isPhiFixedPoint_of_isFPhiContraction {d : X → X → A} {φ : X → A}
    {F : A → A → A → A} {k : ℝ} {T : X → X} (hd : IsCStarMetric d) (hF : IsControlFunction F)
    (hk1 : k < 1) (hT : IsFPhiContraction d φ F k T) {z v : X}
    (hz : IsPhiFixedPoint T φ z) (hv : IsPhiFixedPoint T φ v) : z = v := by
  obtain ⟨hTz, hφz⟩ := isPhiFixedPoint_iff.mp hz
  obtain ⟨hTv, hφv⟩ := isPhiFixedPoint_iff.mp hv
  have h1 := isFPhiContraction_iff.mp hT z v
  rw [hTz, hTv, hφz, hφv] at h1
  have hF0 := eq_zero_of_nonneg_of_le_smul (hF.nonneg (hd.nonneg z v) le_rfl le_rfl) hk1 h1
  exact hd.eq_of_eq_zero
    (le_antisymm ((hF.le_first (hd.nonneg z v) le_rfl le_rfl).trans_eq hF0) (hd.nonneg z v))

private lemma orbit_limit_of_isFPhiContraction {d : X → X → A} {φ : X → A} {F : A → A → A → A}
    {k : ℝ} {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hF : IsControlFunction F) (hlsc : IsSeqLowerSemicontinuous d φ) (hk0 : 0 < k) (hk1 : k < 1)
    (hT : IsFPhiContraction d φ F k T) (x : X) :
    ∃ z : X, IsPhiFixedPoint T φ z ∧ ConvergesTo d (fun n ↦ T^[n] x) z ∧
      ∀ n : ℕ, d (T^[n] x) z ≤ (k ^ n / (1 - k)) • F (d (T x) x) (φ (T x)) (φ x) := by
  have hb := hF.nonneg (hd.nonneg (T x) x) (hφ (T x)) (hφ x)
  have horbit := graphic_orbit_bound hk0.le hT.isGraphicFPhiContraction x
  obtain ⟨z, hz_conv, hphi_succ, hφz, herr⟩ :=
    exists_orbit_limit_and_zero_of_step hd hcomp hφ hlsc hb hk0.le hk1
      (fun n ↦ (hF.le_first (hd.nonneg _ _) (hφ _) (hφ _)).trans (horbit n))
      (fun n ↦ (hF.le_second (hd.nonneg _ _) (hφ _) (hφ _)).trans (horbit n))
  have hphi_n : Tendsto (fun n ↦ φ (T^[n] x)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hphi_succ
  have hz_shift : ConvergesTo d (fun n ↦ T^[n + 1] x) z :=
    (convergesTo_add_iff (u := fun n ↦ T^[n] x) 1).mpr hz_conv
  have hlhs : Tendsto (fun n ↦ F (d (T^[n + 1] x) (T z)) (φ (T^[n + 1] x)) (φ (T z)))
      atTop (𝓝 (F (d z (T z)) 0 (φ (T z)))) :=
    hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ _) (fun _ ↦ hφ (T z))
      (hd.tendsto_dist_of_convergesTo hz_shift (hd.convergesTo_const (T z)))
      hphi_succ tendsto_const_nhds
  have hrhs0 : Tendsto (fun n ↦ F (d (T^[n] x) z) (φ (T^[n] x)) (φ z))
      atTop (𝓝 (F 0 0 0)) :=
    hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ _) (fun _ ↦ hφ z)
      (convergesTo_iff.mp hz_conv) hphi_n (by simp [hφz])
  have hrhs : Tendsto (fun n ↦ k • F (d (T^[n] x) z) (φ (T^[n] x)) (φ z)) atTop (𝓝 0) := by
    simpa [hF.zero] using hrhs0.const_smul k
  have hlim_le : F (d z (T z)) 0 (φ (T z)) ≤ 0 :=
    le_of_tendsto_of_tendsto hlhs hrhs <| Filter.Eventually.of_forall fun n ↦ by
      simpa only [Function.iterate_succ_apply'] using isFPhiContraction_iff.mp hT (T^[n] x) z
  have hTz : T z = z := (hd.eq_of_eq_zero (le_antisymm
    ((hF.le_first (hd.nonneg z (T z)) le_rfl (hφ (T z))).trans hlim_le)
    (hd.nonneg z (T z)))).symm
  exact ⟨z, isPhiFixedPoint_iff.mpr ⟨hTz, hφz⟩, hz_conv, herr⟩

/-- **Theorem 3.7(ii)** (`main.tex`, line 223): $T$ is a $\varphi$-Picard operator. -/
theorem theorem_3_7_isPhiPicard [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A}
    {k : ℝ} {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hF : IsControlFunction F) (hlsc : IsSeqLowerSemicontinuous d φ) (hk0 : 0 < k) (hk1 : k < 1)
    (hT : IsFPhiContraction d φ F k T) : IsPhiPicard d φ T := by
  obtain ⟨z, hz_fix, _, _⟩ :=
    orbit_limit_of_isFPhiContraction hd hcomp hφ hF hlsc hk0 hk1 hT (Classical.arbitrary X)
  rw [isPhiPicard_iff]
  refine ⟨z, ?_, fun x ↦ ?_⟩
  · ext v
    simp only [Set.mem_inter_iff, mem_fixedPointSet_iff, mem_zeroSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hv ↦ (eq_of_isPhiFixedPoint_of_isFPhiContraction hd hF hk1 hT hz_fix
      (isPhiFixedPoint_iff.mpr hv)).symm, fun hv ↦ hv ▸ isPhiFixedPoint_iff.mp hz_fix⟩
  · obtain ⟨w, hw_fix, hw_conv, _⟩ :=
      orbit_limit_of_isFPhiContraction hd hcomp hφ hF hlsc hk0 hk1 hT x
    exact (eq_of_isPhiFixedPoint_of_isFPhiContraction hd hF hk1 hT hw_fix hz_fix) ▸ hw_conv

/-- **Theorem 3.7(iii)** (`main.tex`, lines 224–226): geometric error estimate
$d(T^n x, z) \le \frac{k^n}{1 - k} F(d(Tx, x), \varphi(Tx), \varphi(x))$. -/
theorem theorem_3_7_error_bound {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hF : IsControlFunction F) (hlsc : IsSeqLowerSemicontinuous d φ) (hk0 : 0 < k) (hk1 : k < 1)
    (hT : IsFPhiContraction d φ F k T) (x z : X) (hz : z ∈ fixedPointSet T ∩ zeroSet φ) (n : ℕ) :
    d (T^[n] x) z ≤ (k ^ n / (1 - k)) • F (d (T x) x) (φ (T x)) (φ x) := by
  obtain ⟨w, hw_fix, _, herr⟩ :=
    orbit_limit_of_isFPhiContraction hd hcomp hφ hF hlsc hk0 hk1 hT x
  exact (eq_of_isPhiFixedPoint_of_isFPhiContraction hd hF hk1 hT hw_fix
    (by rwa [isPhiFixedPoint_def])) ▸ herr n

/-- **Theorem 3.7** (`main.tex`, lines 212–289): combined statement of (i), (ii), and (iii). -/
theorem theorem_3_7 [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hF : IsControlFunction F) (hlsc : IsSeqLowerSemicontinuous d φ) (hk0 : 0 < k) (hk1 : k < 1)
    (hT : IsFPhiContraction d φ F k T) :
    fixedPointSet T ⊆ zeroSet φ ∧ fixedPointSet T ∩ zeroSet φ = fixedPointSet T ∧
      IsPhiPicard d φ T ∧
      ∀ x z : X, z ∈ fixedPointSet T ∩ zeroSet φ → ∀ n : ℕ,
        d (T^[n] x) z ≤ (k ^ n / (1 - k)) • F (d (T x) x) (φ (T x)) (φ x) := by
  have hsub := theorem_3_7_subset hd hφ hF hk1 hT
  exact ⟨hsub, Set.inter_eq_self_of_subset_left hsub,
    theorem_3_7_isPhiPicard hd hcomp hφ hF hlsc hk0 hk1 hT,
    fun x z hz n ↦ theorem_3_7_error_bound hd hcomp hφ hF hlsc hk0 hk1 hT x z hz n⟩

end Theorem37

/-! ### 3. Example 3.8 and Remark 3.9 -/

section Example38AndRemark39

/-- **Example 3.8 (printed formula)** (`main.tex`, line 292): $d(x, y) = (0, x + y)$ on $[0, 1]$
into $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def example_3_8_rawDist (x y : Set.Icc (0 : ℝ) 1) : ℂ × ℂ :=
  (0, Complex.ofReal ((x : ℝ) + (y : ℝ)))

lemma example_3_8_rawDist_def :
    example_3_8_rawDist = fun x y : Set.Icc (0 : ℝ) 1 ↦
      (0, Complex.ofReal ((x : ℝ) + (y : ℝ))) := by rfl

@[simp]
lemma example_3_8_rawDist_apply (x y : Set.Icc (0 : ℝ) 1) :
    example_3_8_rawDist x y = (0, Complex.ofReal ((x : ℝ) + (y : ℝ))) := by rfl

/-- **Erratum counterexample for Example 3.8** (`main.tex`, line 292): the printed formula
$d(x, y) = (0, x + y)$ on $[0, 1]$ fails $d(x, x) = 0$ at $x = 1$. -/
theorem erratum_example_3_8_not_isCStarMetric : ¬ IsCStarMetric example_3_8_rawDist := by
  intro hd
  let oneIcc : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  have hself := hd.self oneIcc
  simp only [example_3_8_rawDist_apply, Prod.mk_eq_zero, true_and,
    Complex.ofReal_eq_zero] at hself
  norm_num [oneIcc] at hself

/-- **Example 3.8 (repaired distance)** (`main.tex`, lines 290–306): $d(x, y) = (0, |x - y|)$ on
$[0, 1]$ into $\mathbb{C} \times \mathbb{C}$. -/
noncomputable def example_3_8_repairedDist (x y : Set.Icc (0 : ℝ) 1) : ℂ × ℂ :=
  (0, Complex.ofReal |(x : ℝ) - (y : ℝ)|)

lemma example_3_8_repairedDist_def :
    example_3_8_repairedDist = fun x y : Set.Icc (0 : ℝ) 1 ↦
      (0, Complex.ofReal |(x : ℝ) - (y : ℝ)|) := by rfl

@[simp]
lemma example_3_8_repairedDist_apply (x y : Set.Icc (0 : ℝ) 1) :
    example_3_8_repairedDist x y = (0, Complex.ofReal |(x : ℝ) - (y : ℝ)|) := by rfl

/-- **Example 3.8 ($\varphi$)** (`main.tex`, line 294): $\varphi(x) = (x, x)$ on $[0, 1]$. -/
noncomputable def example_3_8_phi (x : Set.Icc (0 : ℝ) 1) : ℂ × ℂ :=
  (Complex.ofReal (x : ℝ), Complex.ofReal (x : ℝ))

lemma example_3_8_phi_def :
    example_3_8_phi = fun x : Set.Icc (0 : ℝ) 1 ↦
      (Complex.ofReal (x : ℝ), Complex.ofReal (x : ℝ)) := by rfl

@[simp]
lemma example_3_8_phi_apply (x : Set.Icc (0 : ℝ) 1) :
    example_3_8_phi x = (Complex.ofReal (x : ℝ), Complex.ofReal (x : ℝ)) := by rfl

/-- **Example 3.8 ($T$)** (`main.tex`, line 298): $T x = x / 2$ on $[0, 1]$. -/
noncomputable def example_3_8_T (x : Set.Icc (0 : ℝ) 1) : Set.Icc (0 : ℝ) 1 :=
  ⟨(x : ℝ) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩

lemma example_3_8_T_def :
    example_3_8_T = fun x : Set.Icc (0 : ℝ) 1 ↦
      ⟨(x : ℝ) / 2, by linarith [x.2.1], by linarith [x.2.2]⟩ := by rfl

@[simp]
lemma example_3_8_T_coe (x : Set.Icc (0 : ℝ) 1) :
    ((example_3_8_T x : Set.Icc (0 : ℝ) 1) : ℝ) = (x : ℝ) / 2 := by rfl

private lemma norm_example_3_8_repairedDist (x y : Set.Icc (0 : ℝ) 1) :
    ‖example_3_8_repairedDist x y‖ = |(x : ℝ) - (y : ℝ)| := by
  rw [example_3_8_repairedDist_apply, Prod.norm_def, norm_zero, Complex.norm_real,
    Real.norm_of_nonneg (abs_nonneg _), max_eq_right (abs_nonneg _)]

/-- Repaired Example 3.8 defines a C⋆-algebra valued metric on $[0, 1]$. -/
theorem isCStarMetric_example_3_8_repairedDist : IsCStarMetric example_3_8_repairedDist := by
  rw [isCStarMetric_iff]
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [example_3_8_repairedDist_apply, Prod.le_def, Prod.fst_zero, Prod.snd_zero, le_rfl,
      true_and]; exact_mod_cast abs_nonneg _
  · simp only [example_3_8_repairedDist_apply, Prod.mk_eq_zero, true_and, Complex.ofReal_eq_zero,
      abs_eq_zero, sub_eq_zero, Subtype.ext_iff]
  · simp only [example_3_8_repairedDist_apply, abs_sub_comm]
  · simp only [example_3_8_repairedDist_apply, Prod.mk_add_mk, add_zero, Prod.le_def, le_rfl,
      true_and, ← Complex.ofReal_add, Complex.real_le_real]
    exact abs_sub_le (x : ℝ) (z : ℝ) (y : ℝ)

/-- Completeness of $([0, 1], \mathbb{C} \times \mathbb{C}, d)$ in repaired Example 3.8. -/
theorem isComplete_example_3_8_repairedDist : IsComplete example_3_8_repairedDist := by
  rw [isComplete_iff]
  intro u hu
  rw [isCauchySeq_iff] at hu
  have hreal : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn m hm ↦ ?_⟩
    have hnm := hN n hn m hm
    rw [norm_example_3_8_repairedDist] at hnm
    have hdist : dist (u n) (u m) = |(u n : ℝ) - (u m : ℝ)| := rfl
    linarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hreal
  refine ⟨x, convergesTo_iff_norm.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hx ε hε
  exact ⟨N, fun n hn ↦ by rw [norm_example_3_8_repairedDist]; exact (hN n hn).le⟩

/-- Sequential lower semicontinuity of $\varphi(x) = (x, x)$ in repaired Example 3.8. -/
theorem isSeqLowerSemicontinuous_example_3_8_phi :
    IsSeqLowerSemicontinuous example_3_8_repairedDist example_3_8_phi := by
  rw [isSeqLowerSemicontinuous_iff]
  intro u z l hu hl
  have hreal : Tendsto (fun n ↦ (u n : ℝ)) atTop (𝓝 (z : ℝ)) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := convergesTo_iff_norm.mp hu (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 := hN n hn; rw [norm_example_3_8_repairedDist] at h1; rw [Real.dist_eq]; linarith
  have hphi_conv : Tendsto (fun n ↦ example_3_8_phi (u n)) atTop (𝓝 (example_3_8_phi z)) := by
    simp only [example_3_8_phi_apply]
    exact (Complex.continuous_ofReal.tendsto _ |>.comp hreal).prodMk_nhds
      (Complex.continuous_ofReal.tendsto _ |>.comp hreal)
  exact (tendsto_nhds_unique hphi_conv hl).le

/-- $T(x) = x / 2$ is an $(F, \varphi)$-contraction with $k = 1 / 2$ in repaired Example 3.8. -/
theorem isFPhiContraction_example_3_8 :
    IsFPhiContraction example_3_8_repairedDist example_3_8_phi sumControl (1 / 2 : ℝ)
      example_3_8_T := by
  rw [isFPhiContraction_iff]
  intro x y
  have hdiv : |(x : ℝ) / 2 - (y : ℝ) / 2| = |(x : ℝ) - (y : ℝ)| / 2 := by
    rw [show (x : ℝ) / 2 - (y : ℝ) / 2 = ((x : ℝ) - (y : ℝ)) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (show sumControl (example_3_8_repairedDist (example_3_8_T x) (example_3_8_T y))
      (example_3_8_phi (example_3_8_T x)) (example_3_8_phi (example_3_8_T y)) =
    (1 / 2 : ℝ) • sumControl (example_3_8_repairedDist x y)
      (example_3_8_phi x) (example_3_8_phi y) by
    ext <;> simp [sumControl_apply, example_3_8_repairedDist_apply, example_3_8_phi_apply,
      example_3_8_T_coe, hdiv, Complex.real_smul] <;> ring).le

/-- **Example 3.8 (repaired)** (`main.tex`, lines 290–306): $T(x) = x / 2$ satisfies Theorem 3.7
with $k = 1 / 2$ and unique $\varphi$-fixed point $0 \in [0, 1]$. -/
theorem example_3_8_repaired :
    let zeroIcc : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    IsPhiPicard example_3_8_repairedDist example_3_8_phi example_3_8_T ∧
      fixedPointSet example_3_8_T ∩ zeroSet example_3_8_phi = {zeroIcc} := by
  intro zeroIcc
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨zeroIcc⟩
  have hpic : IsPhiPicard example_3_8_repairedDist example_3_8_phi example_3_8_T :=
    theorem_3_7_isPhiPicard isCStarMetric_example_3_8_repairedDist
      isComplete_example_3_8_repairedDist
      (fun x ↦ by
        simp only [example_3_8_phi_apply, Prod.le_def, Prod.fst_zero, Prod.snd_zero]
        exact ⟨by exact_mod_cast x.2.1, by exact_mod_cast x.2.1⟩)
      isControlFunction_sumControl_prod_complex isSeqLowerSemicontinuous_example_3_8_phi
      (by norm_num) (by norm_num) isFPhiContraction_example_3_8
  refine ⟨hpic, ?_⟩
  obtain ⟨z, hz, _⟩ := isPhiPicard_iff.mp hpic
  have h0 : zeroIcc ∈ fixedPointSet example_3_8_T ∩ zeroSet example_3_8_phi := by
    simp [zeroIcc, Subtype.ext_iff, example_3_8_T_coe, example_3_8_phi_apply]
  rw [hz, Set.mem_singleton_iff] at h0
  exact h0 ▸ hz

/-- **Remark 3.9** (`main.tex`, lines 307–309): taking $\varphi = 0$ and $F(a, b, c) = a + b + c$
in Theorem 3.7 recovers the Banach contraction principle in $(X, A, d)$. -/
theorem remark_3_9_banach_contraction {X A : Type*} [Nonempty X] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d : X → X → A} {T : X → X} {k : ℝ}
    (hd : IsCStarMetric d) (hcomp : IsComplete d) (hk0 : 0 < k) (hk1 : k < 1)
    (hcontr : ∀ x y : X, d (T x) (T y) ≤ k • d x y) :
    ∃ z : X, fixedPointSet T = {z} ∧ (∀ x : X, ConvergesTo d (fun n ↦ T^[n] x) z) ∧
      (∀ x : X, ∀ n : ℕ, d (T^[n] x) z ≤ (k ^ n / (1 - k)) • d (T x) x) := by
  have hT : IsFPhiContraction d (fun _ : X ↦ (0 : A)) sumControl k T :=
    isFPhiContraction_iff.mpr fun x y ↦ by simpa [sumControl_apply] using hcontr x y
  obtain ⟨_, hinter, hpic, herr⟩ :=
    theorem_3_7 hd hcomp (fun _ ↦ le_rfl) isControlFunction_sumControl
      (isSeqLowerSemicontinuous_const d 0) hk0 hk1 hT
  obtain ⟨z, hz, hconv⟩ := isPhiPicard_iff.mp hpic
  refine ⟨z, hinter.symm.trans hz, hconv, fun x n ↦ ?_⟩
  simpa [sumControl_apply] using herr x z (by simp [hz]) n

end Example38AndRemark39

/-! ### 4. Theorem 3.11: Graphic $(F, \varphi)$-Contractions -/

section Theorem311

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Theorem 3.11(i)** (`main.tex`, line 328): $F_T \subseteq Z_\varphi$ for any graphic
$(F, \varphi)$-contraction with $k < 1$. -/
theorem theorem_3_11_subset {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ} {T : X → X}
    (hd : IsCStarMetric d) (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F) (hk1 : k < 1)
    (hT : IsGraphicFPhiContraction d φ F k T) : fixedPointSet T ⊆ zeroSet φ := by
  intro u hu
  rw [mem_fixedPointSet_iff] at hu; rw [mem_zeroSet_iff]
  have h1 := isGraphicFPhiContraction_iff.mp hT u
  rw [hu, hu, hd.self] at h1
  exact phi_eq_zero_of_self_le_smul hφ hF hk1 h1

/-- **Theorem 3.11(ii)** (`main.tex`, line 329): a continuous graphic $(F, \varphi)$-contraction
on a nonempty complete C⋆-algebra valued metric space is weakly $\varphi$-Picard. -/
theorem theorem_3_11_isWeaklyPhiPicard [Nonempty X] {d : X → X → A} {φ : X → A}
    {F : A → A → A → A} {k : ℝ} {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d)
    (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F) (hlsc : IsSeqLowerSemicontinuous d φ)
    (hk0 : 0 < k) (hk1 : k < 1) (hT : IsGraphicFPhiContraction d φ F k T)
    (hcont : IsMetricContinuous d T) : IsWeaklyPhiPicard d φ T := by
  have horbit_lim : ∀ x : X, ∃ z : X, IsPhiFixedPoint T φ z ∧ ConvergesTo d (fun n ↦ T^[n] x) z :=
    fun x ↦ by
      have hb := hF.nonneg (hd.nonneg (T x) x) (hφ (T x)) (hφ x)
      have horbit := graphic_orbit_bound hk0.le hT x
      obtain ⟨z, hz_conv, _, hφz, _⟩ :=
        exists_orbit_limit_and_zero_of_step hd hcomp hφ hlsc hb hk0.le hk1
          (fun n ↦ (hF.le_first (hd.nonneg _ _) (hφ _) (hφ _)).trans (horbit n))
          (fun n ↦ (hF.le_second (hd.nonneg _ _) (hφ _) (hφ _)).trans (horbit n))
      have hz_shift : ConvergesTo d (fun n ↦ T^[n + 1] x) z :=
        (convergesTo_add_iff (u := fun n ↦ T^[n] x) 1).mpr hz_conv
      have hz_T : ConvergesTo d (fun n ↦ T^[n + 1] x) (T z) := by
        simpa only [Function.iterate_succ_apply'] using (isMetricContinuous_iff.mp hcont) hz_conv
      exact ⟨z, isPhiFixedPoint_iff.mpr ⟨hd.convergesTo_unique hz_T hz_shift, hφz⟩, hz_conv⟩
  obtain ⟨z₀, hz₀, _⟩ := horbit_lim (Classical.arbitrary X)
  exact isWeaklyPhiPicard_iff.mpr ⟨⟨z₀, isPhiFixedPoint_def T φ z₀ ▸ hz₀⟩, horbit_lim⟩

/-- **Theorem 3.11(iii)** (`main.tex`, lines 330–334): geometric error estimate for graphic
$(F, \varphi)$-contractions. -/
theorem theorem_3_11_error_bound {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F)
    (hk0 : 0 < k) (hk1 : k < 1) (hT : IsGraphicFPhiContraction d φ F k T) {x z : X}
    (hconv : ConvergesTo d (fun n ↦ T^[n] x) z) (n : ℕ) :
    d (T^[n] x) z ≤ (k ^ n / (1 - k)) • F (d (T x) x) (φ (T x)) (φ x) :=
  hd.dist_limit_le_geometric hk0.le hk1
    (fun m ↦ (hF.le_first (hd.nonneg _ _) (hφ _) (hφ _)).trans
      (graphic_orbit_bound hk0.le hT x m))
    hconv n

/-- **Theorem 3.11** (`main.tex`, lines 317–397): combined statement of (i), (ii), and (iii). -/
theorem theorem_3_11 [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hF : IsControlFunction F) (hlsc : IsSeqLowerSemicontinuous d φ) (hk0 : 0 < k) (hk1 : k < 1)
    (hT : IsGraphicFPhiContraction d φ F k T) (hcont : IsMetricContinuous d T) :
    fixedPointSet T ⊆ zeroSet φ ∧ IsWeaklyPhiPicard d φ T ∧
      ∀ x z : X, ConvergesTo d (fun n ↦ T^[n] x) z → ∀ n : ℕ,
        d (T^[n] x) z ≤ (k ^ n / (1 - k)) • F (d (T x) x) (φ (T x)) (φ x) :=
  ⟨theorem_3_11_subset hd hφ hF hk1 hT,
    theorem_3_11_isWeaklyPhiPicard hd hcomp hφ hF hlsc hk0 hk1 hT hcont,
    fun _ _ hconv n ↦ theorem_3_11_error_bound hd hφ hF hk0 hk1 hT hconv n⟩

/-- Non-uniqueness witness for the proof of Theorem 3.11 (`main.tex`, lines 379–388):
$T = \mathrm{id}$ on $[0, 1]$ with $\varphi = 0$, $F = \text{sumControl}$, and $k = 1 / 2$
satisfies all hypotheses of Theorem 3.11 yet is not $\varphi$-Picard ($0 \ne 1$ are both
$\varphi$-fixed points). -/
theorem erratum_theorem_3_11_proof_not_unique :
    let d := example_3_8_repairedDist
    let φ : Set.Icc (0 : ℝ) 1 → ℂ × ℂ := fun _ ↦ 0
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := id
    IsCStarMetric d ∧ IsComplete d ∧ IsSeqLowerSemicontinuous d φ ∧
      IsGraphicFPhiContraction d φ sumControl (1 / 2 : ℝ) T ∧ IsMetricContinuous d T ∧
      IsWeaklyPhiPicard d φ T ∧ ¬ IsPhiPicard d φ T := by
  intro d φ T
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have hd : IsCStarMetric d := isCStarMetric_example_3_8_repairedDist
  have hcomp : IsComplete d := isComplete_example_3_8_repairedDist
  have hlsc : IsSeqLowerSemicontinuous d φ := isSeqLowerSemicontinuous_const d 0
  have hgraph : IsGraphicFPhiContraction d φ sumControl (1 / 2 : ℝ) T :=
    isGraphicFPhiContraction_iff.mpr fun x ↦ by simp [T, φ, sumControl_apply, hd.self]
  have hcont : IsMetricContinuous d T := isMetricContinuous_iff.mpr fun _ _ h ↦ h
  refine ⟨hd, hcomp, hlsc, hgraph, hcont,
    theorem_3_11_isWeaklyPhiPicard hd hcomp (fun _ ↦ le_rfl)
      isControlFunction_sumControl_prod_complex hlsc (by norm_num) (by norm_num) hgraph hcont,
    ?_⟩
  intro hpic
  obtain ⟨z, hz, _⟩ := isPhiPicard_iff.mp hpic
  let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let x1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  have hx0 : x0 ∈ fixedPointSet T ∩ zeroSet φ := by simp [T, φ]
  have hx1 : x1 ∈ fixedPointSet T ∩ zeroSet φ := by simp [T, φ]
  rw [hz, Set.mem_singleton_iff] at hx0 hx1
  have h01 : (x0 : ℝ) = (x1 : ℝ) := congrArg Subtype.val (hx0.trans hx1.symm)
  norm_num [x0, x1] at h01

end Theorem311

/-! ### 5. Theorem 3.13: $(F, \varphi)$-Weak Contractions -/

section Theorem313

variable {X A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma weak_orbit_bound {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k α : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hk0 : 0 ≤ k)
    (hT : IsFPhiWeakContraction d φ F k α T) (x : X) (n : ℕ) :
    F (d (T^[n + 1] x) (T^[n] x)) (φ (T^[n] x)) (φ (T^[n + 1] x)) ≤
      (k ^ n) • F (d (T x) x) (φ x) (φ (T x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep := isFPhiWeakContraction_iff.mp hT (T^[n] x) (T^[n + 1] x)
    simp only [Function.iterate_succ_apply'] at hstep ih ⊢
    rw [hd.self, sub_self, smul_zero, add_zero, hd.symm (T (T^[n] x)) (T (T (T^[n] x))),
      hd.symm (T^[n] x) (T (T^[n] x))] at hstep
    calc
      F (d (T (T (T^[n] x))) (T (T^[n] x))) (φ (T (T^[n] x))) (φ (T (T (T^[n] x))))
        ≤ k • F (d (T (T^[n] x)) (T^[n] x)) (φ (T^[n] x)) (φ (T (T^[n] x))) := hstep
      _ ≤ k • ((k ^ n) • F (d (T x) x) (φ x) (φ (T x))) := smul_le_smul_of_nonneg_left ih hk0
      _ = (k ^ (n + 1)) • F (d (T x) x) (φ x) (φ (T x)) := by rw [smul_smul, pow_succ']

/-- **Theorem 3.13(i)** (`main.tex`, line 419): $F_T \subseteq Z_\varphi$ for any
$(F, \varphi)$-weak contraction with $k < 1$. -/
theorem theorem_3_13_subset {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k α : ℝ} {T : X → X}
    (hd : IsCStarMetric d) (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F) (hk1 : k < 1)
    (hT : IsFPhiWeakContraction d φ F k α T) : fixedPointSet T ⊆ zeroSet φ := by
  intro u hu
  rw [mem_fixedPointSet_iff] at hu; rw [mem_zeroSet_iff]
  have h1 := isFPhiWeakContraction_iff.mp hT u u
  rw [hu, hd.self, sub_self, smul_zero, add_zero] at h1
  exact phi_eq_zero_of_self_le_smul hφ hF hk1 h1

/-- **Theorem 3.13(ii)** (`main.tex`, line 420): an $(F, \varphi)$-weak contraction with
$k \in (0, 1)$ (and arbitrary $\alpha \in \mathbb{R}$, generalizing the paper's $\alpha \ge 0$)
is weakly $\varphi$-Picard. -/
theorem theorem_3_13_isWeaklyPhiPicard [Nonempty X] {d : X → X → A} {φ : X → A}
    {F : A → A → A → A} {k α : ℝ} {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d)
    (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F) (hlsc : IsSeqLowerSemicontinuous d φ)
    (hk0 : 0 < k) (hk1 : k < 1) (hT : IsFPhiWeakContraction d φ F k α T) :
    IsWeaklyPhiPicard d φ T := by
  have horbit_lim : ∀ x : X, ∃ z : X, IsPhiFixedPoint T φ z ∧ ConvergesTo d (fun n ↦ T^[n] x) z :=
    fun x ↦ by
      let b := F (d (T x) x) (φ x) (φ (T x))
      have hb : 0 ≤ b := hF.nonneg (hd.nonneg (T x) x) (hφ x) (hφ (T x))
      have horbit := weak_orbit_bound hd hk0.le hT x
      obtain ⟨z, hz_conv, hphi_succ, hφz, _⟩ :=
        exists_orbit_limit_and_zero_of_step hd hcomp hφ hlsc hb hk0.le hk1
          (fun n ↦ (hF.le_first (hd.nonneg _ _) (hφ _) (hφ _)).trans (horbit n))
          (fun n ↦ ((hF.le_second (hd.nonneg _ _) (hφ _) (hφ _)).trans (horbit (n + 1))).trans
            (smul_le_smul_of_nonneg_right
              (pow_le_pow_of_le_one hk0.le hk1.le (Nat.le_succ n)) hb))
      have hphi_n : Tendsto (fun n ↦ φ (T^[n] x)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat 1).mp hphi_succ
      have hz_shift : ConvergesTo d (fun n ↦ T^[n + 1] x) z :=
        (convergesTo_add_iff (u := fun n ↦ T^[n] x) 1).mpr hz_conv
      have hlhs : Tendsto (fun n ↦ F (d (T^[n + 1] x) (T z)) (φ (T^[n + 1] x)) (φ (T z)))
          atTop (𝓝 (F (d z (T z)) 0 (φ (T z)))) :=
        hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ _) (fun _ ↦ hφ (T z))
          (hd.tendsto_dist_of_convergesTo hz_shift (hd.convergesTo_const (T z)))
          hphi_succ tendsto_const_nhds
      have hφz_t : Tendsto (fun _ : ℕ ↦ φ z) atTop (𝓝 0) := by simp [hφz]
      have hrhs1 := hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ _) (fun _ ↦ hφ z)
        (convergesTo_iff.mp hz_conv) hphi_n hφz_t
      have hrhs2a := hF.tendsto_apply (fun _ ↦ hd.nonneg _ _) (fun _ ↦ hφ z) (fun _ ↦ hφ _)
        ((convergesTo_iff.mp hz_shift).congr fun n ↦ hd.symm (T^[n + 1] x) z) hφz_t hphi_succ
      have hrhs2b := hF.tendsto_apply (fun _ ↦ le_rfl) (fun _ ↦ hφ z) (fun _ ↦ hφ _)
        tendsto_const_nhds hφz_t hphi_succ
      have hrhs : Tendsto
          (fun n ↦ k • F (d (T^[n] x) z) (φ (T^[n] x)) (φ z) +
            α • (F (d z (T^[n + 1] x)) (φ z) (φ (T^[n + 1] x)) -
              F 0 (φ z) (φ (T^[n + 1] x)))) atTop (𝓝 0) := by
        simpa [hF.zero] using (hrhs1.const_smul k).add ((hrhs2a.sub hrhs2b).const_smul α)
      have hlim_le : F (d z (T z)) 0 (φ (T z)) ≤ 0 :=
        le_of_tendsto_of_tendsto hlhs hrhs <| Filter.Eventually.of_forall fun n ↦ by
          simpa only [Function.iterate_succ_apply'] using
            isFPhiWeakContraction_iff.mp hT (T^[n] x) z
      have hTz : T z = z := (hd.eq_of_eq_zero (le_antisymm
        ((hF.le_first (hd.nonneg z (T z)) le_rfl (hφ (T z))).trans hlim_le)
        (hd.nonneg z (T z)))).symm
      exact ⟨z, isPhiFixedPoint_iff.mpr ⟨hTz, hφz⟩, hz_conv⟩
  obtain ⟨z₀, hz₀, _⟩ := horbit_lim (Classical.arbitrary X)
  exact isWeaklyPhiPicard_iff.mpr ⟨⟨z₀, isPhiFixedPoint_def T φ z₀ ▸ hz₀⟩, horbit_lim⟩

/-- **Theorem 3.13(iii)** (`main.tex`, lines 421–426): geometric error estimate for
$(F, \varphi)$-weak contractions. -/
theorem theorem_3_13_error_bound {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k α : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F)
    (hk0 : 0 < k) (hk1 : k < 1) (hT : IsFPhiWeakContraction d φ F k α T) {x z : X}
    (hconv : ConvergesTo d (fun n ↦ T^[n] x) z) (n : ℕ) :
    d (T^[n] x) z ≤ (k ^ n / (1 - k)) • F (d (T x) x) (φ x) (φ (T x)) :=
  hd.dist_limit_le_geometric hk0.le hk1
    (fun m ↦ (hF.le_first (hd.nonneg _ _) (hφ _) (hφ _)).trans
      (weak_orbit_bound hd hk0.le hT x m))
    hconv n

/-- **Theorem 3.13** (`main.tex`, lines 408–492): combined statement of (i), (ii), and (iii) for
arbitrary $\alpha \in \mathbb{R}$ (generalizing the paper's $\alpha \ge 0$). -/
theorem theorem_3_13 [Nonempty X] {d : X → X → A} {φ : X → A} {F : A → A → A → A} {k α : ℝ}
    {T : X → X} (hd : IsCStarMetric d) (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x)
    (hF : IsControlFunction F) (hlsc : IsSeqLowerSemicontinuous d φ) (hk0 : 0 < k) (hk1 : k < 1)
    (hT : IsFPhiWeakContraction d φ F k α T) :
    fixedPointSet T ⊆ zeroSet φ ∧ IsWeaklyPhiPicard d φ T ∧
      ∀ x z : X, ConvergesTo d (fun n ↦ T^[n] x) z → ∀ n : ℕ,
        d (T^[n] x) z ≤ (k ^ n / (1 - k)) • F (d (T x) x) (φ x) (φ (T x)) :=
  ⟨theorem_3_13_subset hd hφ hF hk1 hT,
    theorem_3_13_isWeaklyPhiPicard hd hcomp hφ hF hlsc hk0 hk1 hT,
    fun _ _ hconv n ↦ theorem_3_13_error_bound hd hφ hF hk0 hk1 hT hconv n⟩

/-- When $k \in (0, 1)$ and $k + \alpha < 1$, an $(F, \varphi)$-weak contraction has a unique
$\varphi$-fixed point and is therefore a full $\varphi$-Picard operator. -/
theorem isPhiPicard_of_isFPhiWeakContraction_of_add_lt_one [Nonempty X] {d : X → X → A}
    {φ : X → A} {F : A → A → A → A} {k α : ℝ} {T : X → X} (hd : IsCStarMetric d)
    (hcomp : IsComplete d) (hφ : ∀ x, 0 ≤ φ x) (hF : IsControlFunction F)
    (hlsc : IsSeqLowerSemicontinuous d φ) (hk0 : 0 < k) (hk1 : k < 1)
    (hkα : k + α < 1) (hT : IsFPhiWeakContraction d φ F k α T) : IsPhiPicard d φ T := by
  obtain ⟨⟨z, hz⟩, horbit⟩ := isWeaklyPhiPicard_iff.mp
    (theorem_3_13_isWeaklyPhiPicard hd hcomp hφ hF hlsc hk0 hk1 hT)
  have hz_fix : IsPhiFixedPoint T φ z := by rwa [isPhiFixedPoint_def]
  have huniq : ∀ v : X, IsPhiFixedPoint T φ v → v = z := fun v hv ↦ by
    obtain ⟨hTz, hφz⟩ := isPhiFixedPoint_iff.mp hz_fix
    obtain ⟨hTv, hφv⟩ := isPhiFixedPoint_iff.mp hv
    have h1 := isFPhiWeakContraction_iff.mp hT z v
    rw [hTz, hTv, hφz, hφv, hF.zero, sub_zero, hd.symm v z, ← add_smul] at h1
    have hF0 := eq_zero_of_nonneg_of_le_smul (hF.nonneg (hd.nonneg z v) le_rfl le_rfl) hkα h1
    exact (hd.eq_of_eq_zero
      (le_antisymm ((hF.le_first (hd.nonneg z v) le_rfl le_rfl).trans_eq hF0)
        (hd.nonneg z v))).symm
  rw [isPhiPicard_iff]
  refine ⟨z, ?_, fun x ↦ ?_⟩
  · ext v
    simp only [Set.mem_inter_iff, mem_fixedPointSet_iff, mem_zeroSet_iff, Set.mem_singleton_iff]
    exact ⟨fun hv ↦ huniq v (isPhiFixedPoint_iff.mpr hv),
      fun hv ↦ hv ▸ isPhiFixedPoint_iff.mp hz_fix⟩
  · obtain ⟨w, hw_fix, hw_conv⟩ := horbit x
    exact (huniq w hw_fix) ▸ hw_conv

/-- Non-uniqueness witness for the proof of Theorem 3.13 (`main.tex`, lines 475–484):
$T = \mathrm{id}$ on $[0, 1]$ with $\varphi = 0$, $F = \text{sumControl}$, $k = 1 / 2$, and
$\alpha = 1 / 2$ satisfies all hypotheses of Theorem 3.13 yet is not $\varphi$-Picard ($0 \ne 1$
are both $\varphi$-fixed points). -/
theorem erratum_theorem_3_13_proof_not_unique :
    let d := example_3_8_repairedDist
    let φ : Set.Icc (0 : ℝ) 1 → ℂ × ℂ := fun _ ↦ 0
    let T : Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := id
    IsCStarMetric d ∧ IsComplete d ∧ IsSeqLowerSemicontinuous d φ ∧
      IsFPhiWeakContraction d φ sumControl (1 / 2 : ℝ) (1 / 2 : ℝ) T ∧
      IsWeaklyPhiPicard d φ T ∧ ¬ IsPhiPicard d φ T := by
  intro d φ T
  have : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, by norm_num, by norm_num⟩⟩
  have hd : IsCStarMetric d := isCStarMetric_example_3_8_repairedDist
  have hcomp : IsComplete d := isComplete_example_3_8_repairedDist
  have hlsc : IsSeqLowerSemicontinuous d φ := isSeqLowerSemicontinuous_const d 0
  have hweak : IsFPhiWeakContraction d φ sumControl (1 / 2 : ℝ) (1 / 2 : ℝ) T :=
    isFPhiWeakContraction_iff.mpr fun x y ↦ by
      simp only [T, φ, id_eq, sumControl_apply, add_zero, sub_zero, hd.symm y x, ← add_smul]
      norm_num
  refine ⟨hd, hcomp, hlsc, hweak,
    theorem_3_13_isWeaklyPhiPicard hd hcomp (fun _ ↦ le_rfl)
      isControlFunction_sumControl_prod_complex hlsc (by norm_num) (by norm_num) hweak,
    ?_⟩
  intro hpic
  obtain ⟨z, hz, _⟩ := isPhiPicard_iff.mp hpic
  let x0 : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  let x1 : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num, by norm_num⟩
  have hx0 : x0 ∈ fixedPointSet T ∩ zeroSet φ := by simp [T, φ]
  have hx1 : x1 ∈ fixedPointSet T ∩ zeroSet φ := by simp [T, φ]
  rw [hz, Set.mem_singleton_iff] at hx0 hx1
  have h01 : (x0 : ℝ) = (x1 : ℝ) := congrArg Subtype.val (hx0.trans hx1.symm)
  norm_num [x0, x1] at h01

end Theorem313

/-! ### 6. Example 3.14 -/

section Example314

private def example_3_14_distCoord (a b : ℂ) (i : Fin 2) : ℝ :=
  if i = 0 then |a.re - b.re| else |a.im - b.im|

/-- **Example 3.14 (distance)** (`main.tex`, lines 496–502): on $\mathbb{C}$ into
$M_2(\mathbb{C})$, $d(a, b) = \mathrm{diag}(|a_1 - b_1|, |a_2 - b_2|)$. -/
noncomputable def example_3_14_dist (a b : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun i : Fin 2 ↦
    if i = 0 then Complex.ofReal |a.re - b.re| else Complex.ofReal |a.im - b.im|)

lemma example_3_14_dist_def :
    example_3_14_dist = fun a b : ℂ ↦ Matrix.diagonal (fun i : Fin 2 ↦
      if i = 0 then Complex.ofReal |a.re - b.re| else Complex.ofReal |a.im - b.im|) := by rfl

@[simp]
lemma example_3_14_dist_apply (a b : ℂ) :
    example_3_14_dist a b = Matrix.diagonal (fun i : Fin 2 ↦
      if i = 0 then Complex.ofReal |a.re - b.re| else Complex.ofReal |a.im - b.im|) := by rfl

private lemma example_3_14_dist_eq_ofReal (a b : ℂ) :
    example_3_14_dist a b =
      Matrix.diagonal (fun i : Fin 2 ↦ Complex.ofReal (example_3_14_distCoord a b i)) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example_3_14_dist_apply, example_3_14_distCoord]

/-- **Example 3.14 ($F$)** (`main.tex`, line 504): $F(A, B, C) = A^2 + B + C$ on
$M_2(\mathbb{C})$. -/
def example_3_14_F (A B C : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A ^ 2 + B + C

lemma example_3_14_F_def :
    example_3_14_F = fun A B C : Matrix (Fin 2) (Fin 2) ℂ ↦ A ^ 2 + B + C := by rfl

@[simp]
lemma example_3_14_F_apply (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    example_3_14_F A B C = A ^ 2 + B + C := by rfl

/-- **Example 3.14 ($\varphi$)** (`main.tex`, lines 506–512):
$\varphi(x_1, x_2) = \mathrm{diag}(2|x_1 - x_2|, 2|x_1 - x_2|)$. -/
noncomputable def example_3_14_phi (x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun _ : Fin 2 ↦ Complex.ofReal (2 * |x.re - x.im|))

lemma example_3_14_phi_def :
    example_3_14_phi = fun x : ℂ ↦
      Matrix.diagonal (fun _ : Fin 2 ↦ Complex.ofReal (2 * |x.re - x.im|)) := by rfl

@[simp]
lemma example_3_14_phi_apply (x : ℂ) :
    example_3_14_phi x =
      Matrix.diagonal (fun _ : Fin 2 ↦ Complex.ofReal (2 * |x.re - x.im|)) := by rfl

/-- **Example 3.14 ($T$)** (`main.tex`, line 514): $T(z) = z / 2$ on $\mathbb{C}$. -/
noncomputable def example_3_14_T (x : ℂ) : ℂ := x / 2

lemma example_3_14_T_def : example_3_14_T = fun x : ℂ ↦ x / 2 := by rfl

@[simp]
lemma example_3_14_T_apply (x : ℂ) : example_3_14_T x = x / 2 := by rfl

private lemma diagonal_ofReal_le_iff (f g : Fin 2 → ℝ) :
    (Matrix.diagonal (fun i ↦ Complex.ofReal (f i)) : Matrix (Fin 2) (Fin 2) ℂ) ≤
      Matrix.diagonal (fun i ↦ Complex.ofReal (g i)) ↔ ∀ i, f i ≤ g i := by
  rw [Matrix.le_iff]
  have hsub : (Matrix.diagonal (fun i ↦ Complex.ofReal (g i)) : Matrix (Fin 2) (Fin 2) ℂ) -
      Matrix.diagonal (fun i ↦ Complex.ofReal (f i)) =
      Matrix.diagonal (fun i ↦ Complex.ofReal (g i - f i)) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hsub, Matrix.posSemidef_diagonal_iff]; simp [Complex.real_le_real, sub_nonneg]

private lemma norm_diagonal_ofReal (f : Fin 2 → ℝ) :
    ‖(Matrix.diagonal (fun i ↦ Complex.ofReal (f i)) : Matrix (Fin 2) (Fin 2) ℂ)‖ =
      max |f 0| |f 1| := by
  rw [Matrix.l2_opNorm_diagonal, Pi.norm_def]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sup_insert, Finset.sup_singleton, NNReal.coe_max]
  simp [Real.norm_eq_abs]

private lemma norm_example_3_14_dist (a b : ℂ) :
    ‖example_3_14_dist a b‖ = max |a.re - b.re| |a.im - b.im| := by
  rw [example_3_14_dist_eq_ofReal, norm_diagonal_ofReal]; simp [example_3_14_distCoord]

/-- **Example 3.14**: $d(a, b) = \mathrm{diag}(|a_1 - b_1|, |a_2 - b_2|)$ is a C⋆-algebra valued
metric on $\mathbb{C}$ valued in $M_2(\mathbb{C})$. -/
theorem isCStarMetric_example_3_14_dist : IsCStarMetric example_3_14_dist := by
  rw [isCStarMetric_iff]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b c ↦ ?_⟩
  · rw [example_3_14_dist_eq_ofReal, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [example_3_14_distCoord]
  · refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    have h0 : (example_3_14_dist a b) 0 0 = 0 := by rw [h]; rfl
    have h1 : (example_3_14_dist a b) 1 1 = 0 := by rw [h]; rfl
    simp only [example_3_14_dist_apply, Matrix.diagonal_apply_eq, reduceIte, one_ne_zero,
      Complex.ofReal_eq_zero, abs_eq_zero, sub_eq_zero] at h0 h1
    exact Complex.ext h0 h1
  · ext i j; fin_cases i <;> fin_cases j <;> simp [example_3_14_dist_apply, abs_sub_comm]
  · rw [example_3_14_dist_eq_ofReal a b, example_3_14_dist_eq_ofReal a c,
      example_3_14_dist_eq_ofReal c b]
    have hadd : (Matrix.diagonal (fun i ↦ Complex.ofReal (example_3_14_distCoord a c i)) :
          Matrix (Fin 2) (Fin 2) ℂ) +
        Matrix.diagonal (fun i ↦ Complex.ofReal (example_3_14_distCoord c b i)) =
        Matrix.diagonal (fun i ↦ Complex.ofReal
          (example_3_14_distCoord a c i + example_3_14_distCoord c b i)) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.diagonal_apply_ne _ hij]
    rw [hadd, diagonal_ofReal_le_iff]
    intro i; fin_cases i <;> simp [example_3_14_distCoord, abs_sub_le]

/-- Completeness of $(\mathbb{C}, M_2(\mathbb{C}), d)$ in Example 3.14. -/
theorem isComplete_example_3_14_dist : IsComplete example_3_14_dist := by
  rw [isComplete_iff]; intro u hu; rw [isCauchySeq_iff] at hu
  have hcauchy : ∀ (proj : ℂ → ℝ) (hproj : ∀ a b, |proj a - proj b| ≤ ‖example_3_14_dist a b‖),
      CauchySeq (fun n ↦ proj (u n)) := fun proj hproj ↦
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
      refine ⟨N, fun n hn m hm ↦ ?_⟩
      rw [Real.dist_eq]; linarith [hproj (u n) (u m), hN n hn m hm]
  obtain ⟨r, hr⟩ := cauchySeq_tendsto_of_complete <| hcauchy Complex.re fun a b ↦ by
    rw [norm_example_3_14_dist]; exact le_max_left _ _
  obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete <| hcauchy Complex.im fun a b ↦ by
    rw [norm_example_3_14_dist]; exact le_max_right _ _
  refine ⟨⟨r, s⟩, convergesTo_iff_norm.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hr ε hε
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hs ε hε
  exact ⟨max N1 N2, fun n hn ↦ by
    rw [norm_example_3_14_dist, max_le_iff]
    exact ⟨(hN1 n (le_of_max_le_left hn)).le, (hN2 n (le_of_max_le_right hn)).le⟩⟩

private lemma example_3_14_coord_halve (x y : ℂ) (i : Fin 2) :
    example_3_14_distCoord (example_3_14_T x) (example_3_14_T y) i =
      example_3_14_distCoord x y i / 2 := by
  fin_cases i
  · simp only [example_3_14_distCoord, example_3_14_T_apply, Complex.div_ofNat_re, Fin.zero_eta,
      ↓reduceIte]
    rw [show x.re / 2 - y.re / 2 = (x.re - y.re) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  · simp only [example_3_14_distCoord, example_3_14_T_apply, Complex.div_ofNat_im, Fin.mk_one,
      one_ne_zero, ↓reduceIte]
    rw [show x.im / 2 - y.im / 2 = (x.im - y.im) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma example_3_14_phi_halve (x : ℂ) :
    |(example_3_14_T x).re - (example_3_14_T x).im| = |x.re - x.im| / 2 := by
  simp only [example_3_14_T_apply, Complex.div_ofNat_re, Complex.div_ofNat_im]
  rw [show x.re / 2 - x.im / 2 = (x.re - x.im) / 2 by ring, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma example_3_14_weak_pow (p : ℕ) (hp : 1 ≤ p) :
    IsFPhiWeakContraction example_3_14_dist example_3_14_phi
      (fun A B C : Matrix (Fin 2) (Fin 2) ℂ ↦ A ^ p + B + C) (1 / 2 : ℝ) 4 example_3_14_T := by
  rw [isFPhiWeakContraction_iff]; intro x y
  let lhsVec : Fin 2 → ℝ := fun i ↦
    (example_3_14_distCoord (example_3_14_T x) (example_3_14_T y) i) ^ p +
      2 * |(example_3_14_T x).re - (example_3_14_T x).im| +
      2 * |(example_3_14_T y).re - (example_3_14_T y).im|
  let rhsVec : Fin 2 → ℝ := fun i ↦
    (1 / 2 : ℝ) * ((example_3_14_distCoord x y i) ^ p + 2 * |x.re - x.im| + 2 * |y.re - y.im|) +
      4 * (example_3_14_distCoord y (example_3_14_T x) i) ^ p
  have hdiag_pow : ∀ a b : ℂ, (example_3_14_dist a b) ^ p =
      Matrix.diagonal (fun i ↦ Complex.ofReal ((example_3_14_distCoord a b i) ^ p)) := by
    intro a b
    rw [example_3_14_dist_eq_ofReal, Matrix.diagonal_pow]
    ext i j; by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hlhs : (example_3_14_dist (example_3_14_T x) (example_3_14_T y)) ^ p +
      example_3_14_phi (example_3_14_T x) + example_3_14_phi (example_3_14_T y) =
      Matrix.diagonal (fun i ↦ Complex.ofReal (lhsVec i)) := by
    rw [hdiag_pow, example_3_14_phi_apply, example_3_14_phi_apply]
    ext i j; by_cases hij : i = j
    · subst hij; simp [lhsVec]
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hrhs : (1 / 2 : ℝ) • ((example_3_14_dist x y) ^ p + example_3_14_phi x +
        example_3_14_phi y) +
      (4 : ℝ) • (((example_3_14_dist y (example_3_14_T x)) ^ p + example_3_14_phi y +
        example_3_14_phi (example_3_14_T x)) -
        ((0 : Matrix (Fin 2) (Fin 2) ℂ) ^ p + example_3_14_phi y +
          example_3_14_phi (example_3_14_T x))) =
      Matrix.diagonal (fun i ↦ Complex.ofReal (rhsVec i)) := by
    have hsub : ((example_3_14_dist y (example_3_14_T x)) ^ p + example_3_14_phi y +
        example_3_14_phi (example_3_14_T x)) -
        ((0 : Matrix (Fin 2) (Fin 2) ℂ) ^ p + example_3_14_phi y +
          example_3_14_phi (example_3_14_T x)) =
        (example_3_14_dist y (example_3_14_T x)) ^ p := by
      rw [zero_pow (by omega), zero_add]; abel
    rw [hsub, hdiag_pow, hdiag_pow, example_3_14_phi_apply, example_3_14_phi_apply]
    ext i j; by_cases hij : i = j
    · subst hij; simp [rhsVec, Complex.real_smul]; ring
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hlhs, hrhs, diagonal_ofReal_le_iff]; intro i
  have hnn1 : 0 ≤ example_3_14_distCoord x y i := by fin_cases i <;> simp [example_3_14_distCoord]
  have hnn2 : 0 ≤ example_3_14_distCoord y (example_3_14_T x) i := by
    fin_cases i <;> simp [example_3_14_distCoord]
  have hpow2 : (1 / 2 : ℝ) ^ p ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hp).trans_eq (pow_one _)
  have hdivp : (example_3_14_distCoord x y i / 2) ^ p ≤
      (1 / 2 : ℝ) * (example_3_14_distCoord x y i) ^ p := by
    rw [div_eq_mul_inv, mul_pow, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_right (by simpa [one_div] using hpow2) (pow_nonneg hnn1 p)
  simp only [lhsVec, rhsVec, example_3_14_coord_halve, example_3_14_phi_halve]
  linarith [pow_nonneg hnn2 p]

/-- **Example 3.14 (condition (15))** (`main.tex`, line 516): $T(z) = z / 2$ satisfies (15) with
$F(A, B, C) = A^2 + B + C$, $k = 1 / 2$, and $\alpha = 4$. -/
theorem isFPhiWeakContraction_example_3_14 :
    IsFPhiWeakContraction example_3_14_dist example_3_14_phi example_3_14_F (1 / 2 : ℝ) 4
      example_3_14_T := by
  rw [example_3_14_F_def]; exact example_3_14_weak_pow 2 (by norm_num)

/-- **Example 3.14 ($\varphi$-fixed point)** (`main.tex`, line 518): $0$ is the unique
$\varphi$-fixed point of $T(z) = z / 2$ on $\mathbb{C}$. -/
theorem isPhiFixedPoint_example_3_14_zero :
    IsPhiFixedPoint example_3_14_T example_3_14_phi 0 ∧
      fixedPointSet example_3_14_T ∩ zeroSet example_3_14_phi = {0} := by
  have h0 : IsPhiFixedPoint example_3_14_T example_3_14_phi 0 :=
    isPhiFixedPoint_iff.mpr ⟨by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  refine ⟨h0, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, mem_fixedPointSet_iff, mem_zeroSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hTz, _⟩ ↦ ?_, fun h ↦ h ▸ isPhiFixedPoint_iff.mp h0⟩
  rw [example_3_14_T_apply] at hTz
  have hsub : z / 2 - z = 0 := sub_eq_zero.mpr hTz
  linear_combination -2 * hsub

/-- **Erratum counterexample for Example 3.14** (`main.tex`, line 504): $F(A, B, C) = A^2 + B + C$
fails `(F1)` ($A \le F(A, 0, 0) = A^2$) at $A = \frac{1}{2} I \in M_2(\mathbb{C})_+$. -/
theorem erratum_example_3_14_not_controlFunction : ¬ IsControlFunction example_3_14_F := by
  intro hF
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal (fun _ : Fin 2 ↦ Complex.ofReal (1 / 2 : ℝ))
  have hA0 : 0 ≤ A := by
    rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro _; exact_mod_cast (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hle : A ≤ example_3_14_F A 0 0 := hF.le_first hA0 le_rfl le_rfl
  have hF_eq : example_3_14_F A 0 0 =
      Matrix.diagonal (fun _ : Fin 2 ↦ Complex.ofReal (1 / 4 : ℝ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, example_3_14_F_apply, sq, Matrix.diagonal_mul_diagonal] <;> norm_num
  rw [hF_eq, diagonal_ofReal_le_iff] at hle
  linarith [hle 0]

/-- Sequential lower semicontinuity of $\varphi$ in Example 3.14. -/
theorem isSeqLowerSemicontinuous_example_3_14_phi :
    IsSeqLowerSemicontinuous example_3_14_dist example_3_14_phi := by
  rw [isSeqLowerSemicontinuous_iff]; intro u z l hu hl
  have hconv_c : Tendsto u atTop (𝓝 z) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := convergesTo_iff_norm.mp hu (ε / 3) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn; rw [norm_example_3_14_dist, max_le_iff] at h1
    have hle := Complex.norm_le_abs_re_add_abs_im (u n - z)
    simp only [Complex.sub_re, Complex.sub_im] at hle
    rw [Complex.dist_eq]; linarith [h1.1, h1.2]
  have hphi_conv : Tendsto (fun n ↦ example_3_14_phi (u n)) atTop (𝓝 (example_3_14_phi z)) := by
    have hscalar : Tendsto (fun n ↦ 2 * |(u n).re - (u n).im|) atTop (𝓝 (2 * |z.re - z.im|)) :=
      ((by fun_prop : Continuous fun w : ℂ ↦ 2 * |w.re - w.im|).tendsto z).comp hconv_c
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_sub : ∀ n : ℕ, ‖example_3_14_phi (u n) - example_3_14_phi z‖ =
        abs (2 * |(u n).re - (u n).im| - 2 * |z.re - z.im|) := fun n ↦ by
      have hsub : example_3_14_phi (u n) - example_3_14_phi z = Matrix.diagonal (fun _ : Fin 2 ↦
          Complex.ofReal (2 * |(u n).re - (u n).im| - 2 * |z.re - z.im|)) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [example_3_14_phi_apply]
        · simp [example_3_14_phi_apply, Matrix.diagonal_apply_ne _ hij]
      rw [hsub, norm_diagonal_ofReal, max_self]
    simp_rw [hnorm_sub]
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hscalar
  exact (tendsto_nhds_unique hphi_conv hl).le

/-- **Example 3.14 (repaired control function)** (`main.tex`, lines 493–519): replacing $A^2 + B
+ C$ by `sumControl` ($A + B + C \in \mathcal{F}$) preserves (15) with $k = 1 / 2$, $\alpha = 4$
and satisfies all hypotheses of Theorem 3.13, yielding `IsWeaklyPhiPicard`. -/
theorem example_3_14_repaired :
    IsFPhiWeakContraction example_3_14_dist example_3_14_phi sumControl (1 / 2 : ℝ) 4
      example_3_14_T ∧
      IsWeaklyPhiPicard example_3_14_dist example_3_14_phi example_3_14_T := by
  have hweak_contr : IsFPhiWeakContraction example_3_14_dist example_3_14_phi sumControl
      (1 / 2 : ℝ) 4 example_3_14_T := by
    simpa [sumControl_def, pow_one] using example_3_14_weak_pow 1 le_rfl
  have hphi_nonneg : ∀ z : ℂ, 0 ≤ example_3_14_phi z := fun z ↦ by
    rw [example_3_14_phi_apply, Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
    intro _; exact_mod_cast mul_nonneg zero_le_two (abs_nonneg _)
  exact ⟨hweak_contr,
    theorem_3_13_isWeaklyPhiPicard isCStarMetric_example_3_14_dist isComplete_example_3_14_dist
      hphi_nonneg isControlFunction_sumControl isSeqLowerSemicontinuous_example_3_14_phi
      (by norm_num) (by norm_num) hweak_contr⟩

/-- **Example 3.14 ($\varphi$-Picard property)** (`main.tex`, lines 493–519): since $0$ is the
unique $\varphi$-fixed point of $T(z) = z / 2$ and every orbit converges to a $\varphi$-fixed
point under `sumControl`, $T$ is a full $\varphi$-Picard operator on $(\mathbb{C}, M_2(\mathbb{C}),
d)$. -/
theorem isPhiPicard_example_3_14 :
    IsPhiPicard example_3_14_dist example_3_14_phi example_3_14_T := by
  rw [isPhiPicard_iff]
  refine ⟨0, isPhiFixedPoint_example_3_14_zero.2, fun x ↦ ?_⟩
  obtain ⟨z, hz_fix, hz_conv⟩ := (isWeaklyPhiPicard_iff.mp example_3_14_repaired.2).2 x
  have hz_mem : z ∈ fixedPointSet example_3_14_T ∩ zeroSet example_3_14_phi :=
    isPhiFixedPoint_def example_3_14_T example_3_14_phi z ▸ hz_fix
  rw [isPhiFixedPoint_example_3_14_zero.2, Set.mem_singleton_iff] at hz_mem
  exact hz_mem ▸ hz_conv

end Example314

end Papers.arxiv_2204_08934
