module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michio Seto, "A Fock space approach to the
   theory of strictly positive kernels", arXiv:2208.02980, https://arxiv.org/abs/2208.02980.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02980.StrictPositivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Universal Approximation Theorem via Fock Space and Stone–Weierstrass

Formalization of Section 5 of Michio Seto, *An unbounded approach to the theory of kernel
functions* (`arXiv:2208.02980v2`):

## Main declarations

- `Papers.«arxiv-2208.02980».expCoeff`, `Papers.«arxiv-2208.02980».expCoeff_def`:
  power-series coefficients $a_n = 1 / n!$ for the exponential kernel $\exp(k)$.
- `Papers.«arxiv-2208.02980».continuous_exp_kernel`,
  `Papers.«arxiv-2208.02980».continuous_of_phiRKHS`: continuity of $\exp(k)$ and of every
  function in $\exp(\mathcal{H}_k)$ when $k$ is continuous.
- `Papers.«arxiv-2208.02980».fockFinSupp`, `Papers.«arxiv-2208.02980».fockTrunc_mem_fockFinSupp`,
  `Papers.«arxiv-2208.02980».exists_diagRKHS_mul`,
  `Papers.«arxiv-2208.02980».gammaProjection_fockFinSupp_mul`,
  `Papers.«arxiv-2208.02980».gammaFinSuppAlgebra`: the finitely supported Fock subspace
  $\mathcal{F}_0$ and the subalgebra $\Gamma(\mathcal{F}_0)$ proved via the Section 5
  commutative diagram (`mulDiagTensor_diagProjection`) and `constOnePhiRKHS`.
- `Papers.«arxiv-2208.02980».gammaFinSuppSubalgebra`,
  `Papers.«arxiv-2208.02980».fockPolySubalgebra`,
  `Papers.«arxiv-2208.02980».fockPolySubalgebra_le_gammaFinSuppSubalgebra`,
  `Papers.«arxiv-2208.02980».gammaFinSuppSubalgebra_separatesPoints`,
  `Papers.«arxiv-2208.02980».gammaFinSuppSubalgebra_topologicalClosure_eq_top`:
  the subalgebra $\{f|_K : f \in \Gamma(\mathcal{F}_0)\} \subseteq C(K, \mathbb{R})$ containing
  the RKHS polynomial algebra and dense in $C(K, \mathbb{R})$ by Stone–Weierstrass.
- `Papers.«arxiv-2208.02980».universal_approximation_rkhs_exp`,
  `Papers.«arxiv-2208.02980».universal_approximation_exp_kernel`,
  `Papers.«arxiv-2208.02980».universal_approximation_exp_kernel_norm`: Theorem 5.1 (`thm:5-1`),
  proving uniform density of finite linear combinations of $\exp(k(\cdot, a_j))$ in $C(K,
  \mathbb{R})$
  for every compact $K \subseteq X$.
- `Papers.«arxiv-2208.02980».universal_approximation_gaussian_rn`,
  `Papers.«arxiv-2208.02980».universal_approximation_gaussian_rn_norm`: Corollary 5.2 (`cor:5-1`),
  universal approximation for the Gaussian kernel $\exp(-\|x - a_j\|_{\mathbb{R}^n}^2)$ on every
  compact subset $K \subseteq \mathbb{R}^n$.
-/

public section

open scoped ENNReal InnerProductSpace TensorProduct Topology
open Filter

namespace Papers.arxiv_2208_02980

/-! ### Exponential power-series coefficients -/

/-- Power-series coefficients $a_n = 1 / n!$ for the exponential kernel $\exp(k)$. -/
noncomputable def expCoeff (n : ℕ) : ℝ :=
  1 / (n.factorial : ℝ)

theorem expCoeff_def (n : ℕ) : expCoeff n = 1 / (n.factorial : ℝ) := by
  unfold expCoeff
  rfl

theorem expCoeff_pos (n : ℕ) : 0 < expCoeff n :=
  one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))

@[simp]
theorem expCoeff_zero : expCoeff 0 = 1 := by
  simp [expCoeff_def]

@[simp]
theorem expCoeff_one : expCoeff 1 = 1 := by
  simp [expCoeff_def]

theorem summable_expCoeff_kernel {X : Type*} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (x : X) :
    Summable (fun n =>
      expCoeff n * (RCLike.re (RKHS.kernel (𝕜 := ℝ) (V := ℝ) (KernelRKHS hk) x x 1)) ^ n) := by
  have hterm : ∀ n : ℕ,
      expCoeff n * (RCLike.re (RKHS.kernel (𝕜 := ℝ) (V := ℝ) (KernelRKHS hk) x x 1)) ^ n =
        (RCLike.re (RKHS.kernel (𝕜 := ℝ) (V := ℝ) (KernelRKHS hk) x x 1)) ^ n /
          (n.factorial : ℝ) := fun n => by
    simp [expCoeff_def, div_eq_mul_inv, mul_comm]
  simp_rw [hterm]
  exact Real.summable_pow_div_factorial _

/-! ### Finitely supported Fock vectors and the algebra $\Gamma(\mathcal{F}_0)$ -/

section FockFinSupp

variable {H X : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H X ℝ]

theorem kerFun_expPhiRKHS_apply
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (y x : X) :
    RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) y 1 x =
      Real.exp (RKHS.kernel H x y 1) := by
  rw [kerFun_phiRKHS_apply, TauCeti.powerSeriesKernel_def]
  have hterm : ∀ n : ℕ, RCLike.ofReal (expCoeff n) * (RKHS.kernel H x y 1) ^ n =
      (RKHS.kernel H x y 1) ^ n / (n.factorial : ℝ) := fun n => by
    simp [expCoeff_def, div_eq_mul_inv, mul_comm]
  simp_rw [hterm]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem kernel_expPhiRKHS
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (x y : X) :
    RKHS.kernel (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) x y 1 =
      Real.exp (RKHS.kernel H x y 1) := by
  rw [← RKHS.kerFun_apply, kerFun_expPhiRKHS_apply]

theorem norm_kerFun_expPhiRKHS
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (x : X) :
    ‖RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) x 1‖ =
      Real.sqrt (Real.exp (RKHS.kernel H x x 1)) := by
  have hsq : ‖RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) x 1‖ ^ 2 =
      Real.exp (RKHS.kernel H x x 1) := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℝ), ← rkhs_kernel_apply_one, kernel_expPhiRKHS]
    simp
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem tsum_expCoeff_kernel_diag (x : X) :
    (∑' n : ℕ, expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n) =
      Real.exp (RKHS.kernel H x x 1) := by
  have hterm : ∀ n : ℕ, expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n =
      (RKHS.kernel H x x 1) ^ n / (n.factorial : ℝ) := fun n => by
    simp [expCoeff_def, div_eq_mul_inv, mul_comm]
  simp_rw [hterm]
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

variable (H X) in
/-- The subspace $\mathcal{F}_0 \subseteq \mathcal{F}$ of finitely supported Fock vectors
(Seto, Section 5). -/
noncomputable def fockFinSupp :
    Submodule ℝ (FockSpace ℝ H X expCoeff expCoeff_pos) where
  carrier := {F | ∃ N : ℕ, ∀ n : ℕ, N < n → F n = 0}
  zero_mem' := ⟨0, fun n _ => by simp⟩
  add_mem' := by
    rintro F G ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, hN₁ n (lt_of_le_of_lt (le_max_left N₁ N₂) hn),
      hN₂ n (lt_of_le_of_lt (le_max_right N₁ N₂) hn), add_zero]
  smul_mem' := by
    rintro c F ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, hN n hn, smul_zero]

@[simp]
theorem mem_fockFinSupp_iff (F : FockSpace ℝ H X expCoeff expCoeff_pos) :
    F ∈ fockFinSupp H X ↔ ∃ N : ℕ, ∀ n : ℕ, N < n → F n = 0 :=
  Iff.rfl

theorem fockTrunc_mem_fockFinSupp (N : ℕ) (F : FockSpace ℝ H X expCoeff expCoeff_pos) :
    fockTrunc N F ∈ fockFinSupp H X :=
  ⟨N, fun _ hn => fockTrunc_apply_of_gt N F hn⟩

theorem lp_single_mem_fockFinSupp (n : ℕ)
    (v : WeightedDiag ℝ (DiagRKHS ℝ H X) expCoeff expCoeff_pos n) :
    lp.single (2 : ℝ≥0∞) n v ∈ fockFinSupp H X := by
  refine ⟨n, fun m hm => ?_⟩
  simp [lp.single_apply, hm.ne']

private lemma gammaProjection_single_apply
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (k : ℕ) (w : WeightedDiag ℝ (DiagRKHS ℝ H X) expCoeff expCoeff_pos k) (x : X) :
    gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum (lp.single (2 : ℝ≥0∞) k w) x =
      expCoeff k * w.val x := by
  rw [gammaProjection_apply, gammaCLM_apply, tsum_eq_single k]
  · simp [lp.single_apply]
  · intro m hm
    simp [lp.single_apply, hm]

private lemma gammaProjection_apply_of_forall_gt
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (F : FockSpace ℝ H X expCoeff expCoeff_pos) {M : ℕ} (hM : ∀ m : ℕ, M < m → F m = 0)
    (x : X) :
    gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F x =
      ∑ m ∈ Finset.range (M + 1), expCoeff m * (F m).val x := by
  rw [gammaProjection_apply, gammaCLM_apply, tsum_eq_sum (s := Finset.range (M + 1))]
  · simp only [RCLike.ofReal_real_eq_id, id_eq]
  · intro m hm
    have hmM : M < m := Nat.not_le.mp fun h => hm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [hM m hmM, WeightedDiag.val_zero, RKHS.coe_zero, Pi.zero_apply, mul_zero]

private lemma phiRKHS_sum_apply
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    {ι : Type*} (s : Finset ι) (f : ι → PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  change RKHS.coeCLM (𝕜 := ℝ) (V := ℝ) (∑ i ∈ s, f i) x =
    ∑ i ∈ s, RKHS.coeCLM (𝕜 := ℝ) (V := ℝ) (f i) x
  rw [map_sum, Finset.sum_apply]

/-- Homogeneous mode multiplication via the Section 5 commutative diagram
(`mulDiagTensor_diagProjection`): the pointwise product of $f \in \mathcal{H}_k^m$ and
$g \in \mathcal{H}_k^n$ lies in $\mathcal{H}_k^{n+m}$. -/
theorem exists_diagRKHS_mul (m n : ℕ) (f : DiagRKHS ℝ H X m) (g : DiagRKHS ℝ H X n) :
    ∃ h : DiagRKHS ℝ H X (n + m), ∀ x : X, h x = f x * g x := by
  obtain ⟨Ψ, hΨ⟩ := exists_diag_rep_diagRKHS m f
  obtain ⟨Φ, hΦ⟩ := exists_diag_rep_diagRKHS n g
  refine ⟨diagProjection ℝ H X (n + m) (tensorMulCLM ℝ H X m n Ψ Φ), fun x => ?_⟩
  rw [← mulDiagTensor_diagProjection, mulDiagTensor_apply, hΨ, hΦ]

/-- Closure of $\Gamma(\mathcal{F}_0)$ under pointwise multiplication (Seto, Section 5). -/
theorem gammaProjection_fockFinSupp_mul
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    {F G : FockSpace ℝ H X expCoeff expCoeff_pos}
    (hF : F ∈ fockFinSupp H X) (hG : G ∈ fockFinSupp H X) :
    ∃ H₀ ∈ fockFinSupp H X, ∀ x : X,
      gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum H₀ x =
        gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F x *
          gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum G x := by
  classical
  rcases hF with ⟨M, hM⟩
  rcases hG with ⟨N, hN⟩
  let h : ∀ m n : ℕ, DiagRKHS ℝ H X (n + m) :=
    fun m n => Classical.choose (exists_diagRKHS_mul m n (F m).val (G n).val)
  have hh : ∀ m n : ℕ, ∀ x : X, h m n x = (F m).val x * (G n).val x :=
    fun m n => Classical.choose_spec (exists_diagRKHS_mul m n (F m).val (G n).val)
  let term : ℕ → ℕ → FockSpace ℝ H X expCoeff expCoeff_pos := fun m n =>
    lp.single (2 : ℝ≥0∞) (n + m) ⟨(expCoeff m * expCoeff n / expCoeff (n + m)) • h m n⟩
  let H₀ : FockSpace ℝ H X expCoeff expCoeff_pos :=
    ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1), term m n
  refine ⟨H₀, ?_, fun x => ?_⟩
  · exact Submodule.sum_mem _ fun m _ =>
      Submodule.sum_mem _ fun n _ => lp_single_mem_fockFinSupp (n + m) _
  · rw [gammaProjection_apply_of_forall_gt ha_sum F hM x,
      gammaProjection_apply_of_forall_gt ha_sum G hN x, Finset.sum_mul_sum]
    dsimp only [H₀]
    rw [map_sum, phiRKHS_sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_sum, phiRKHS_sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [term]
    rw [gammaProjection_single_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hh m n x,
      ← mul_assoc, mul_div_cancel₀ _ (expCoeff_pos (n + m)).ne']
    ring

theorem constOnePhiRKHS_apply_one
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (x : X) :
    constOnePhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum x = 1 := by
  rw [constOnePhiRKHS_apply, expCoeff_zero, RCLike.ofReal_one]

/-- The constant function `1` represented by `constOnePhiRKHS` lies in $\Gamma(\mathcal{F}_0)$. -/
theorem constOnePhiRKHS_mem_gammaFinSupp
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n)) :
    ∃ F ∈ fockFinSupp H X,
      gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F =
        constOnePhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum := by
  let v₀ : WeightedDiag ℝ (DiagRKHS ℝ H X) expCoeff expCoeff_pos 0 :=
    ⟨diagProjection ℝ H X 0
      ((ULift.up (1 : ℝ) : TensorPower ℝ H 0) : HilbertTensorPower ℝ H X 0)⟩
  refine ⟨lp.single (2 : ℝ≥0∞) 0 v₀, lp_single_mem_fockFinSupp 0 v₀, ?_⟩
  refine RKHS.ext fun x => ?_
  rw [gammaProjection_single_apply ha_sum 0 v₀ x, expCoeff_zero, one_mul,
    constOnePhiRKHS_apply_one ha_sum x]
  exact diagProjection_zero_kerFun x

variable (H X) in
/-- The image $\Gamma(\mathcal{F}_0) \subseteq (X \to \mathbb{R})$ as a real subalgebra
(Seto, Section 5). -/
noncomputable def gammaFinSuppAlgebra
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n)) :
    Subalgebra ℝ (X → ℝ) where
  carrier := {g : X → ℝ | ∃ F ∈ fockFinSupp H X,
    gammaCLM ℝ H X expCoeff expCoeff_pos ha_sum F = g}
  mul_mem' := by
    rintro g₁ g₂ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    obtain ⟨H₀, hH₀, hmul⟩ := gammaProjection_fockFinSupp_mul ha_sum hF hG
    refine ⟨H₀, hH₀, funext fun x => ?_⟩
    rw [← gammaProjection_apply ha_sum H₀ x, hmul x, gammaProjection_apply, gammaProjection_apply]
    rfl
  one_mem' := by
    obtain ⟨F₀, hF₀, hgamma⟩ := constOnePhiRKHS_mem_gammaFinSupp ha_sum
    refine ⟨F₀, hF₀, funext fun x => ?_⟩
    rw [← gammaProjection_apply ha_sum F₀ x, hgamma, constOnePhiRKHS_apply_one]
    rfl
  add_mem' := by
    rintro g₁ g₂ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    exact ⟨F + G, (fockFinSupp H X).add_mem hF hG, map_add _ F G⟩
  zero_mem' := ⟨0, (fockFinSupp H X).zero_mem, map_zero _⟩
  algebraMap_mem' r := by
    obtain ⟨F₀, hF₀, hgamma⟩ := constOnePhiRKHS_mem_gammaFinSupp ha_sum
    refine ⟨r • F₀, (fockFinSupp H X).smul_mem r hF₀, funext fun x => ?_⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul, ← gammaProjection_apply ha_sum F₀ x, hgamma,
      constOnePhiRKHS_apply_one, mul_one]
    rfl

theorem mem_gammaFinSuppAlgebra_iff
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (g : X → ℝ) :
    g ∈ gammaFinSuppAlgebra H X ha_sum ↔
      ∃ F ∈ fockFinSupp H X,
        ⇑(gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F) = g := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, funext fun x => gammaProjection_apply ha_sum F x⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, funext fun x => (gammaProjection_apply ha_sum F x).symm⟩

end FockFinSupp

/-! ### Continuity and Stone–Weierstrass algebra on compact sets -/

section FockUniversal

variable {H X : Type*} [TopologicalSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [RKHS ℝ H X ℝ]

private theorem continuous_kernel_of_apply_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [RKHS ℝ E X ℝ]
    (h : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) E p.1 p.2 1)) :
    Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) E p.1 p.2) := by
  have hclm : (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) E p.1 p.2) =
      fun p : X × X =>
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (RKHS.kernel (𝕜 := ℝ) (V := ℝ) E p.1 p.2 1) := by
    ext p
    simp
  rw [hclm]
  exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).continuous).comp h

/-- When $k$ is continuous on $X \times X$, so is $\exp(k)$ (Seto, Section 5). -/
theorem continuous_exp_kernel
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1)) :
    Continuous (fun p : X × X => Real.exp (RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1)) :=
  Real.continuous_exp.comp hk_cont

/-- Every function in $\exp(\mathcal{H}_k)$ is continuous when $k$ is continuous on
$X \times X$ (Seto, Section 5). -/
theorem continuous_of_phiRKHS
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (f : PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) :
    Continuous f := by
  have hexp : Continuous
      (fun p : X × X =>
        RKHS.kernel (𝕜 := ℝ) (V := ℝ) (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) p.1 p.2 1) := by
    have heq :
        (fun p : X × X =>
          RKHS.kernel (𝕜 := ℝ) (V := ℝ)
            (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) p.1 p.2 1) =
          fun p : X × X => Real.exp (RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1) := by
      ext p
      exact kernel_expPhiRKHS ha_sum p.1 p.2
    rw [heq]
    exact continuous_exp_kernel hk_cont
  exact RKHS.continuous_of_continuous_kernel (𝕜 := ℝ) (V := ℝ)
    (continuous_kernel_of_apply_one hexp) f

/-- Every function in the range of $\Gamma$ is continuous when $k$ is continuous on
$X \times X$ (Seto, Section 5). -/
theorem continuous_of_gammaCLM
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (F : FockSpace ℝ H X expCoeff expCoeff_pos) :
    Continuous (gammaCLM ℝ H X expCoeff expCoeff_pos ha_sum F) := by
  have heq : gammaCLM ℝ H X expCoeff expCoeff_pos ha_sum F =
      ⇑(gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F) :=
    funext fun x => (gammaProjection_apply ha_sum F x).symm
  rw [heq]
  exact continuous_of_phiRKHS hk_cont ha_sum _

variable (H) in
/-- Restriction of a function $\psi \in \mathcal{H}_k$ to a subset $K \subseteq X$. -/
noncomputable def rkhsRestrictToCompact
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (K : Set X) (ψ : H) : C(K, ℝ) where
  toFun x := ψ x.1
  continuous_toFun :=
    (RKHS.continuous_of_continuous_kernel (𝕜 := ℝ) (V := ℝ)
      (continuous_kernel_of_apply_one hk_cont) ψ).comp continuous_subtype_val

variable (H) in
/-- Restriction of a function $f \in \exp(\mathcal{H}_k)$ to a subset $K \subseteq X$. -/
noncomputable def phiRKHSRestrictToCompact
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (K : Set X) (f : PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) : C(K, ℝ) where
  toFun x := f x.1
  continuous_toFun := (continuous_of_phiRKHS hk_cont ha_sum f).comp continuous_subtype_val

/-- Sup-norm bound on compact $K \subseteq X$ (Seto, Section 5):
$\|(\Gamma F)|_K\|_{\infty, K} \le \|F\|_{\mathcal{F}} \sup_{x \in K} \exp(k(x,x)/2)$. -/
theorem norm_gammaRestrictToCompact_le
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    {K : Set X} [CompactSpace K] (hK_ne : K.Nonempty)
    (F : FockSpace ℝ H X expCoeff expCoeff_pos) :
    ∃ x₀ ∈ K,
      ‖phiRKHSRestrictToCompact H hk_cont ha_sum K
        (gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F)‖ ≤
        ‖F‖ * Real.exp (RKHS.kernel H x₀ x₀ 1 / 2) := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have hdiag_cont : Continuous (fun x : X => Real.exp (RKHS.kernel H x x 1 / 2)) :=
    Real.continuous_exp.comp ((hk_cont.comp (continuous_id.prodMk continuous_id)).div_const 2)
  obtain ⟨x₀, hx₀, hx₀_max⟩ := hK.exists_isMaxOn hK_ne hdiag_cont.continuousOn
  refine ⟨x₀, hx₀, (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg F)
    (Real.exp_pos _).le)).2 fun x => ?_⟩
  change |gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F x.1| ≤
    ‖F‖ * Real.exp (RKHS.kernel H x₀ x₀ 1 / 2)
  rw [gammaProjection_apply]
  have hpt : ‖gammaCLM ℝ H X expCoeff expCoeff_pos ha_sum F x.1‖ ≤
      ‖F‖ * Real.sqrt (Real.exp (RKHS.kernel H x.1 x.1 1)) := by
    rw [← tsum_expCoeff_kernel_diag x.1]
    exact norm_gammaCLM_apply_le ha_sum F x.1
  have hsqrt : Real.sqrt (Real.exp (RKHS.kernel H x.1 x.1 1)) =
      Real.exp (RKHS.kernel H x.1 x.1 1 / 2) := by
    have hsq : Real.exp (RKHS.kernel H x.1 x.1 1 / 2) ^ 2 = Real.exp (RKHS.kernel H x.1 x.1 1) := by
      rw [sq, ← Real.exp_add, add_halves]
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  rw [Real.norm_eq_abs, hsqrt] at hpt
  exact hpt.trans (mul_le_mul_of_nonneg_left (hx₀_max x.2) (norm_nonneg F))

variable (H) in
/-- The subalgebra of $C(K, \mathbb{R})$ generated by restrictions to $K$ of functions in
$\mathcal{H}_k$, which embeds into `gammaFinSuppSubalgebra`. -/
noncomputable def fockPolySubalgebra
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (K : Set X) : Subalgebra ℝ C(K, ℝ) :=
  Algebra.adjoin ℝ (Set.range (rkhsRestrictToCompact H hk_cont K))

variable (H) in
/-- The subalgebra $\{f|_K : f \in \Gamma(\mathcal{F}_0)\} \subseteq C(K, \mathbb{R})$
(Seto, Section 5). -/
noncomputable def gammaFinSuppSubalgebra
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (K : Set X) : Subalgebra ℝ C(K, ℝ) where
  carrier := {g : C(K, ℝ) | ∃ F ∈ fockFinSupp H X,
    g = phiRKHSRestrictToCompact H hk_cont ha_sum K
      (gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F)}
  mul_mem' := by
    rintro g₁ g₂ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    obtain ⟨H₀, hH₀, hmul⟩ := gammaProjection_fockFinSupp_mul ha_sum hF hG
    refine ⟨H₀, hH₀, ContinuousMap.ext fun x => ?_⟩
    change _ * _ = gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum H₀ x.1
    rw [hmul x.1]
    rfl
  one_mem' := by
    obtain ⟨F₀, hF₀, hgamma⟩ := constOnePhiRKHS_mem_gammaFinSupp ha_sum
    refine ⟨F₀, hF₀, ContinuousMap.ext fun x => ?_⟩
    change (1 : ℝ) = gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F₀ x.1
    rw [hgamma, constOnePhiRKHS_apply_one]
  add_mem' := by
    rintro g₁ g₂ ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
    refine ⟨F + G, (fockFinSupp H X).add_mem hF hG, ContinuousMap.ext fun x => ?_⟩
    change _ + _ = gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum (F + G) x.1
    rw [map_add, RKHS.coe_add, Pi.add_apply]
    rfl
  zero_mem' := by
    refine ⟨0, (fockFinSupp H X).zero_mem, ContinuousMap.ext fun x => ?_⟩
    change (0 : ℝ) = gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum 0 x.1
    rw [map_zero, RKHS.coe_zero, Pi.zero_apply]
  algebraMap_mem' r := by
    obtain ⟨F₀, hF₀, hgamma⟩ := constOnePhiRKHS_mem_gammaFinSupp ha_sum
    refine ⟨r • F₀, (fockFinSupp H X).smul_mem r hF₀, ContinuousMap.ext fun x => ?_⟩
    change (r : ℝ) = gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum (r • F₀) x.1
    rw [map_smul, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hgamma, constOnePhiRKHS_apply_one,
      mul_one]

@[simp]
theorem mem_gammaFinSuppSubalgebra_iff
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (K : Set X) (g : C(K, ℝ)) :
    g ∈ gammaFinSuppSubalgebra H hk_cont ha_sum K ↔
      ∃ F ∈ fockFinSupp H X,
        ∀ x : K, g x = gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum F x.1 := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, fun _ => rfl⟩
  · rintro ⟨F, hF, hFx⟩
    exact ⟨F, hF, ContinuousMap.ext hFx⟩

theorem rkhsRestrictToCompact_mem_gammaFinSuppSubalgebra
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (K : Set X) (ψ : H) :
    rkhsRestrictToCompact H hk_cont K ψ ∈ gammaFinSuppSubalgebra H hk_cont ha_sum K := by
  let u₀ : DiagRKHS ℝ H X 0 :=
    diagProjection ℝ H X 0
      ((ULift.up (1 : ℝ) : TensorPower ℝ H 0) : HilbertTensorPower ℝ H X 0)
  let u₁ : DiagRKHS ℝ H X 1 := mulDiag ℝ H X 0 ψ u₀
  let F₁ : FockSpace ℝ H X expCoeff expCoeff_pos := lp.single (2 : ℝ≥0∞) 1 ⟨u₁⟩
  refine (mem_gammaFinSuppSubalgebra_iff hk_cont ha_sum K _).mpr
    ⟨F₁, lp_single_mem_fockFinSupp 1 ⟨u₁⟩, fun x => ?_⟩
  rw [gammaProjection_single_apply ha_sum 1 ⟨u₁⟩ x.1, expCoeff_one, one_mul]
  change ψ x.1 = u₁ x.1
  dsimp only [u₁]
  rw [mulDiag_apply, diagProjection_zero_kerFun x.1, mul_one]

theorem fockPolySubalgebra_le_gammaFinSuppSubalgebra
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (K : Set X) :
    fockPolySubalgebra H hk_cont K ≤ gammaFinSuppSubalgebra H hk_cont ha_sum K := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨ψ, rfl⟩
  exact rkhsRestrictToCompact_mem_gammaFinSuppSubalgebra hk_cont ha_sum K ψ

theorem fockPolySubalgebra_separatesPoints
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (hsep : ∀ x y : X, x ≠ y → ∃ ψ : H, ψ x ≠ ψ y) (K : Set X) :
    (fockPolySubalgebra H hk_cont K).SeparatesPoints := by
  intro x y hxy
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
  obtain ⟨ψ, hψ⟩ := hsep x.1 y.1 hxy'
  refine ⟨⇑(rkhsRestrictToCompact H hk_cont K ψ),
    ⟨rkhsRestrictToCompact H hk_cont K ψ, Algebra.subset_adjoin (Set.mem_range_self ψ), rfl⟩,
    hψ⟩

theorem gammaFinSuppSubalgebra_separatesPoints
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (hsep : ∀ x y : X, x ≠ y → ∃ ψ : H, ψ x ≠ ψ y) (K : Set X) :
    (gammaFinSuppSubalgebra H hk_cont ha_sum K).SeparatesPoints := by
  intro x y hxy
  obtain ⟨f, ⟨g, hg, rfl⟩, hne⟩ := fockPolySubalgebra_separatesPoints hk_cont hsep K hxy
  exact ⟨⇑g, ⟨g, fockPolySubalgebra_le_gammaFinSuppSubalgebra hk_cont ha_sum K hg, rfl⟩, hne⟩

/-- Stone–Weierstrass density in Section 5 (`main.tex:669`): the uniform closure of
$\{f|_K : f \in \Gamma(\mathcal{F}_0)\}$ equals all of $C(K, \mathbb{R})$. -/
theorem gammaFinSuppSubalgebra_topologicalClosure_eq_top
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (hsep : ∀ x y : X, x ≠ y → ∃ ψ : H, ψ x ≠ ψ y)
    (K : Set X) [CompactSpace K] :
    (gammaFinSuppSubalgebra H hk_cont ha_sum K).topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (gammaFinSuppSubalgebra H hk_cont ha_sum K)
    (gammaFinSuppSubalgebra_separatesPoints hk_cont ha_sum hsep K)

/-- General RKHS version of Theorem 5.1 (Seto): if $\mathcal{H}_k$ has continuous kernel $k$
and separates points of $X$, then finite linear combinations of $\exp(k(\cdot, a_j))$ are
uniformly dense in $C(K, \mathbb{R})$ for every compact $K \subseteq X$. -/
theorem universal_approximation_rkhs_exp
    (hk_cont : Continuous (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) H p.1 p.2 1))
    (ha_sum : ∀ x, Summable (fun n => expCoeff n * (RCLike.re (RKHS.kernel H x x 1)) ^ n))
    (hsep : ∀ x y : X, x ≠ y → ∃ ψ : H, ψ x ≠ ψ y)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (f : C(K, ℝ)) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (a : Fin N → X),
      ∀ x : K, |f x - ∑ j : Fin N, c j * Real.exp (RKHS.kernel H x.1 (a j) 1)| < ε := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, Fin.elim0, Fin.elim0, fun x => False.elim (Set.notMem_empty x.1 x.2)⟩
  have hcomp : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have htop := gammaFinSuppSubalgebra_topologicalClosure_eq_top hk_cont ha_sum hsep K
  have hf_cl : f ∈ closure (gammaFinSuppSubalgebra H hk_cont ha_sum K : Set C(K, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, htop]
    trivial
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp hf_cl (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hg_dist
  obtain ⟨G, -, hG_eq⟩ := (mem_gammaFinSuppSubalgebra_iff hk_cont ha_sum K g).mp hg_mem
  let u : PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum :=
    gammaProjection ℝ H X expCoeff expCoeff_pos ha_sum G
  have hdiag_cont : Continuous (fun x : X => Real.exp (RKHS.kernel H x x 1)) :=
    Real.continuous_exp.comp (hk_cont.comp (continuous_id.prodMk continuous_id))
  obtain ⟨x₀, _, hx₀_max⟩ := hK.exists_isMaxOn hK_ne hdiag_cont.continuousOn
  let M : ℝ := 1 + Real.sqrt (Real.exp (RKHS.kernel H x₀ x₀ 1))
  have hM_pos : 0 < M := by positivity
  have hker_bound : ∀ x : K,
      ‖RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) x.1 1‖ ≤ M := by
    intro x
    rw [norm_kerFun_expPhiRKHS]
    have hle : Real.sqrt (Real.exp (RKHS.kernel H x.1 x.1 1)) ≤
        Real.sqrt (Real.exp (RKHS.kernel H x₀ x₀ 1)) :=
      Real.sqrt_le_sqrt (hx₀_max x.2)
    linarith
  have hdense :=
    RKHS.kerFun_dense (𝕜 := ℝ) (V := ℝ) (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum)
  have hset_eq : {w : PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum |
        ∃ x v, RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) x v = w} =
      Set.range (fun p : X × ℝ =>
        RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) p.1 p.2) := by
    ext w
    simp [Prod.exists]
  have hu_mem : u ∈ (Submodule.span ℝ (Set.range (fun p : X × ℝ =>
      RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) p.1 p.2))).topologicalClosure := by
    rw [← hset_eq, hdense]
    trivial
  have hδ : 0 < ε / (2 * M) := div_pos hε (by positivity)
  obtain ⟨h, hh_mem, hh_dist⟩ := Metric.mem_closure_iff.mp hu_mem (ε / (2 * M)) hδ
  rw [dist_eq_norm] at hh_dist
  obtain ⟨s, hs⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hh_mem
  let N := s.support.card
  let e : Fin N ≃ s.support := (Finset.equivFinOfCardEq rfl).symm
  let c : Fin N → ℝ := fun j => s (e j).1 * (e j).1.2
  let a : Fin N → X := fun j => (e j).1.1
  have hh_eq : h = ∑ j : Fin N,
      c j • RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) (a j) 1 := by
    rw [← hs, Finsupp.sum, ← Finset.sum_coe_sort s.support]
    refine (Finset.sum_equiv e (fun _ => by simp) fun j _ => ?_).symm
    have hy2 :
        (e j).1.2 • RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) (e j).1.1 1 =
          RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) (e j).1.1 (e j).1.2 := by
      rw [← map_smul, smul_eq_mul, mul_one]
    simp only [c, a]
    rw [mul_smul, hy2]
  refine ⟨N, c, a, fun x => ?_⟩
  have hfg_x : |f x - u x.1| < ε / 2 := by
    have h1 : ‖(f - g) x‖ ≤ ‖f - g‖ := ContinuousMap.norm_coe_le_norm _ x
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs, hG_eq x] at h1
    exact lt_of_le_of_lt h1 hg_dist
  have huh_x : |u x.1 - ∑ j : Fin N, c j * Real.exp (RKHS.kernel H x.1 (a j) 1)| < ε / 2 := by
    have hh_eval : h x.1 = ∑ j : Fin N, c j * Real.exp (RKHS.kernel H x.1 (a j) 1) := by
      rw [hh_eq]
      change RKHS.coeCLM ℝ (∑ j : Fin N, c j • _) x.1 = _
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
      exact congrArg (c j * ·) (kerFun_expPhiRKHS_apply ha_sum (a j) x.1)
    have hdiff : (u - h) x.1 = u x.1 - h x.1 := by
      change RKHS.coeCLM ℝ (u - h) x.1 = RKHS.coeCLM ℝ u x.1 - RKHS.coeCLM ℝ h x.1
      rw [map_sub, Pi.sub_apply]
    have hinner_eq :
        ⟪RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) x.1 1, u - h⟫_ℝ =
          (u - h) x.1 := by
      rw [RKHS.kerFun_inner]
      simp
    have hpt : |u x.1 - h x.1| ≤
        ‖u - h‖ * ‖RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) x.1 1‖ := by
      rw [← hdiff, ← hinner_eq, mul_comm]
      exact abs_real_inner_le_norm _ _
    rw [← hh_eval]
    calc
      |u x.1 - h x.1|
          ≤ ‖u - h‖ * ‖RKHS.kerFun (PhiRKHS ℝ H X expCoeff expCoeff_pos ha_sum) x.1 1‖ := hpt
      _ ≤ ‖u - h‖ * M := mul_le_mul_of_nonneg_left (hker_bound x) (norm_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hh_dist hM_pos
      _ = ε / 2 := by field_simp
  calc
    |f x - ∑ j : Fin N, c j * Real.exp (RKHS.kernel H x.1 (a j) 1)|
        ≤ |f x - u x.1| + |u x.1 - ∑ j : Fin N, c j * Real.exp (RKHS.kernel H x.1 (a j) 1)| :=
      abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hfg_x huh_x
    _ = ε := add_halves ε

end FockUniversal

section KernelUniversal

/-- Theorem 5.1 (Seto): let $k$ be a real-valued continuous kernel on $X \times X$ whose RKHS
$\mathcal{H}_k$ separates points of $X$. Then for every compact subset $K \subseteq X$, every
$\varepsilon > 0$, and every $f \in C(K, \mathbb{R})$, there exist $N \in \mathbb{N}$,
$c_1, \ldots, c_N \in \mathbb{R}$, and $a_1, \ldots, a_N \in X$ such that
$\sup_{x \in K} |f(x) - \sum_{j=1}^N c_j \exp k(x, a_j)| < \varepsilon$. -/
theorem universal_approximation_exp_kernel
    {X : Type*} [TopologicalSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hk_cont : Continuous (Function.uncurry k))
    (hsep : ∀ x y : X, x ≠ y → ∃ ψ : KernelRKHS hk, ψ x ≠ ψ y)
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) (f : C(K, ℝ)) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (a : Fin N → X),
      ∀ x : K, |f x - ∑ j : Fin N, c j * Real.exp (k x.1 (a j))| < ε := by
  have hk_cont' : Continuous
      (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) (KernelRKHS hk) p.1 p.2 1) := by
    have heq : (fun p : X × X => RKHS.kernel (𝕜 := ℝ) (V := ℝ) (KernelRKHS hk) p.1 p.2 1) =
        Function.uncurry k := by
      ext p
      exact kernel_kernelRKHS hk p.1 p.2
    rw [heq]
    exact hk_cont
  obtain ⟨N, c, a, happrox⟩ := universal_approximation_rkhs_exp (H := KernelRKHS hk)
    hk_cont' (summable_expCoeff_kernel hk) hsep hK hε f
  refine ⟨N, c, a, fun x => ?_⟩
  have hx := happrox x
  simp_rw [kernel_kernelRKHS hk] at hx
  exact hx

/-- Theorem 5.1 (Seto, $C(K, \mathbb{R})$ norm form):
$\|f - \sum_{j=1}^N c_j \exp k(\cdot, a_j)\|_{C(K, \mathbb{R})} < \varepsilon$. -/
theorem universal_approximation_exp_kernel_norm
    {X : Type*} [TopologicalSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hk_cont : Continuous (Function.uncurry k))
    (hsep : ∀ x y : X, x ≠ y → ∃ ψ : KernelRKHS hk, ψ x ≠ ψ y)
    {K : Set X} [CompactSpace K] {ε : ℝ} (hε : 0 < ε) (f : C(K, ℝ)) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (a : Fin N → X),
      ‖f - ∑ j : Fin N, c j • (⟨fun x : K => Real.exp (k x.1 (a j)),
        Real.continuous_exp.comp
          (hk_cont.comp (continuous_subtype_val.prodMk continuous_const))⟩ : C(K, ℝ))‖ < ε := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨N, c, a, hpt⟩ := universal_approximation_exp_kernel hk hk_cont hsep hK hε f
  refine ⟨N, c, a, (ContinuousMap.norm_lt_iff _ hε).mpr fun x => ?_⟩
  simpa only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_mk, Real.norm_eq_abs] using hpt x

/-! ### Corollary 5.2: Universal approximation for the Gaussian kernel on $\mathbb{R}^n$ -/

/-- Corollary 5.2 (Seto): for every compact subset $K \subseteq \mathbb{R}^n$, every
$\varepsilon > 0$, and every $f \in C(K, \mathbb{R})$, there exist $N \in \mathbb{N}$,
$c_1, \ldots, c_N \in \mathbb{R}$, and $a_1, \ldots, a_N \in \mathbb{R}^n$ such that
$\sup_{x \in K} |f(x) - \sum_{j=1}^N c_j \exp(-\|x - a_j\|_{\mathbb{R}^n}^2)| < \varepsilon$. -/
theorem universal_approximation_gaussian_rn
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) (f : C(K, ℝ)) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (a : Fin N → EuclideanSpace ℝ (Fin n)),
      ∀ x : K, |f x - ∑ j : Fin N, c j * Real.exp (-‖x.1 - a j‖ ^ 2)| < ε := by
  let k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x y => 2 * ⟪x, y⟫_ℝ
  have hk : Matrix.PosSemidef k := by
    have h1 := posSemidef_inner_swap (𝕜 := ℝ)
      (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    have h2 := h1.smul (show (0 : ℝ) ≤ 2 by norm_num)
    have heq : ((2 : ℝ) • fun x y : EuclideanSpace ℝ (Fin n) => ⟪y, x⟫_ℝ) = k := by
      ext x y
      simp [k, real_inner_comm]
    exact heq ▸ h2
  have hk_cont : Continuous (Function.uncurry k) := by
    change Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      2 * ⟪p.1, p.2⟫_ℝ)
    fun_prop
  have hsep : ∀ x y : EuclideanSpace ℝ (Fin n), x ≠ y → ∃ ψ : KernelRKHS hk, ψ x ≠ ψ y := by
    intro x y hxy
    refine ⟨RKHS.kerFun (𝕜 := ℝ) (V := ℝ) (KernelRKHS hk) (x - y) 1, fun heq => ?_⟩
    rw [kerFun_kernelRKHS_apply, kerFun_kernelRKHS_apply] at heq
    have hdiff : k x (x - y) - k y (x - y) = 0 := sub_eq_zero.mpr heq
    have hnorm : k x (x - y) - k y (x - y) = 2 * ‖x - y‖ ^ 2 := by
      dsimp only [k]
      rw [← mul_sub, ← inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hnorm] at hdiff
    have h0 : ‖x - y‖ = 0 := sq_eq_zero_iff.mp (by linarith)
    exact hxy (sub_eq_zero.mp (norm_eq_zero.mp h0))
  let g : C(K, ℝ) :=
    { toFun := fun x : K => Real.exp (‖x.1‖ ^ 2) * f x
      continuous_toFun := by fun_prop }
  obtain ⟨N, d, a, hd⟩ := universal_approximation_exp_kernel hk hk_cont hsep hK hε g
  refine ⟨N, fun j => d j * Real.exp (‖a j‖ ^ 2), a, fun x => ?_⟩
  have hfac : f x - ∑ j : Fin N, (d j * Real.exp (‖a j‖ ^ 2)) * Real.exp (-‖x.1 - a j‖ ^ 2) =
      Real.exp (-‖x.1‖ ^ 2) * (g x - ∑ j : Fin N, d j * Real.exp (k x.1 (a j))) := by
    have hterm : ∀ j : Fin N,
        (d j * Real.exp (‖a j‖ ^ 2)) * Real.exp (-‖x.1 - a j‖ ^ 2) =
          Real.exp (-‖x.1‖ ^ 2) * (d j * Real.exp (k x.1 (a j))) := by
      intro j
      have hnorm : ‖x.1 - a j‖ ^ 2 = ‖x.1‖ ^ 2 - 2 * ⟪x.1, a j⟫_ℝ + ‖a j‖ ^ 2 :=
        norm_sub_sq_real x.1 (a j)
      rw [hnorm]
      have hexp : Real.exp (‖a j‖ ^ 2) *
          Real.exp (-(‖x.1‖ ^ 2 - 2 * ⟪x.1, a j⟫_ℝ + ‖a j‖ ^ 2)) =
          Real.exp (-‖x.1‖ ^ 2) * Real.exp (k x.1 (a j)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [k]
        ring
      calc
        (d j * Real.exp (‖a j‖ ^ 2)) *
            Real.exp (-(‖x.1‖ ^ 2 - 2 * ⟪x.1, a j⟫_ℝ + ‖a j‖ ^ 2))
            = d j * (Real.exp (‖a j‖ ^ 2) *
                Real.exp (-(‖x.1‖ ^ 2 - 2 * ⟪x.1, a j⟫_ℝ + ‖a j‖ ^ 2))) := by ring
        _ = d j * (Real.exp (-‖x.1‖ ^ 2) * Real.exp (k x.1 (a j))) := by rw [hexp]
        _ = Real.exp (-‖x.1‖ ^ 2) * (d j * Real.exp (k x.1 (a j))) := by ring
    simp_rw [hterm, ← Finset.mul_sum, mul_sub]
    congr 1
    dsimp only [g, ContinuousMap.coe_mk]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-‖x.1‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x.1‖])
  calc
    Real.exp (-‖x.1‖ ^ 2) * |g x - ∑ j : Fin N, d j * Real.exp (k x.1 (a j))|
        ≤ 1 * |g x - ∑ j : Fin N, d j * Real.exp (k x.1 (a j))| :=
      mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
    _ = |g x - ∑ j : Fin N, d j * Real.exp (k x.1 (a j))| := one_mul _
    _ < ε := hd x

/-- Corollary 5.2 (Seto, $C(K, \mathbb{R})$ norm form):
$\|f - \sum_{j=1}^N c_j \exp(-\|\cdot - a_j\|_{\mathbb{R}^n}^2)\|_{C(K, \mathbb{R})} < \varepsilon$.
-/
theorem universal_approximation_gaussian_rn_norm
    {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} [CompactSpace K]
    {ε : ℝ} (hε : 0 < ε) (f : C(K, ℝ)) :
    ∃ (N : ℕ) (c : Fin N → ℝ) (a : Fin N → EuclideanSpace ℝ (Fin n)),
      ‖f - ∑ j : Fin N, c j • (⟨fun x : K => Real.exp (-‖x.1 - a j‖ ^ 2),
        by fun_prop⟩ : C(K, ℝ))‖ < ε := by
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨N, c, a, hpt⟩ := universal_approximation_gaussian_rn hK hε f
  refine ⟨N, c, a, (ContinuousMap.norm_lt_iff _ hε).mpr fun x => ?_⟩
  simpa only [ContinuousMap.sub_apply, ContinuousMap.coe_sum, Finset.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_mk, Real.norm_eq_abs] using hpt x

end KernelUniversal

end Papers.arxiv_2208_02980
