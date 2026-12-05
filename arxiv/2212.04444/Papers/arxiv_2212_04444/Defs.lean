module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radel Ben Av, Xuemei Chen, Assaf
   Goldberger, Shujie Kang, Kasso A. Okoudjou, "Phase transitions for the minimizers of the
   $p^{th}$ frame potentials in $\mathbb{R}^2$", arXiv:2212.04444v1,
   https://arxiv.org/abs/2212.04444. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.FramePotential
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2212_04444.LinearizedPotential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases

/-!
# Core Definitions and Planar Configuration Equivalences

Formalizes the paper's (`arXiv:2212.04444v1`, compiled source `pfptential221117.tex`) spherical
configuration space $S(N, d)$, discrete $p$-frame potentials $\mathrm{FP}_{p, N, d}$ (including
$p = \infty$), minimal potential $\mathcal{F}_{p, N, d}$, orthogonal/permutation/sign-flip
equivalence, unit-circle angle parameterization, special planar configurations ($X_N^\perp$,
$X_N^{(h)}$, $Y(\alpha)$, $Z(\alpha)$), configuration matrices $X_N X_N^T$, probabilistic
potential $\mathrm{PFP}_{p, d}$, and odd-point threshold exponent $p(N)$ on top of
`FiniteFrame` in `PaperLib.Analysis.InnerProductSpace.FramePotential`.

## Main declarations

* `Papers.arxiv_2212_04444.UnitSphereVec`, `Papers.arxiv_2212_04444.SphereConfig`,
  `Papers.arxiv_2212_04444.fp`, `Papers.arxiv_2212_04444.fpInf`,
  `Papers.arxiv_2212_04444.fpExt`, `Papers.arxiv_2212_04444.minFp`,
  `Papers.arxiv_2212_04444.IsOptimalConfig`: spherical configurations, finite and $p = \infty$
  frame potentials, and optimal-configuration predicates.
* `Papers.arxiv_2212_04444.ConfigEquiv`,
  `Papers.arxiv_2212_04444.IsUniqueOptimalConfig`: $O(d) \times S_N \times \{\pm 1\}^N$
  configuration equivalence, potential invariance (`fp_eq_of_configEquiv`,
  `fpInf_eq_of_configEquiv`), and uniqueness up to equivalence.
* `Papers.arxiv_2212_04444.circleVec`, `Papers.arxiv_2212_04444.rot2D`,
  `Papers.arxiv_2212_04444.refl2D`, `Papers.arxiv_2212_04444.angleConfig`: unit-circle angle
  parameterization $x(\theta) = (\cos\theta, \sin\theta)$, planar isometries, and
  `exists_angleConfig_configEquiv`.
* `Papers.arxiv_2212_04444.configPerp`, `Papers.arxiv_2212_04444.configHarmonic`,
  `Papers.arxiv_2212_04444.configY`, `Papers.arxiv_2212_04444.configZ`,
  `Papers.arxiv_2212_04444.configMatrix`, `Papers.arxiv_2212_04444.pfp`,
  `Papers.arxiv_2212_04444.minPfp`, `Papers.arxiv_2212_04444.pThreshold`: canonical planar
  configurations, configuration matrix $X_N X_N^T$, probabilistic potential
  $\mathrm{PFP}_{p, d}$, and the odd-point threshold exponent $p(N)$.

## Source correspondence

* Section 1 Equations `\label{eq:pfrpot}` and `\label{equ:min}`: `UnitSphereVec`,
  `SphereConfig`, `fp`, `fpInf`, `fpExt`, `minFp`, `IsOptimalConfig`, `ConfigEquiv`,
  `IsUniqueOptimalConfig`.
* Section 1 configurations $X_N^\perp$, $X_N^{(h)}$, angle parameterization, and Equation
  `\label{equ:fp2}`: `circleVec`, `angleConfig`, `fp_angleConfig`, `configPerp`,
  `fp_configPerp_odd`, `fp_configPerp_even`, `configHarmonic`, `fp_configHarmonic_three`.
* Section 3 Equation `\label{equ:pfp}`, matrix $X_N X_N^T$, odd-point
  threshold $p(N)$, and $N = 5$ configurations $Y(\alpha), Z(\alpha)$: `configMatrix`,
  `one_div_mul_configMatrix_eq_secondMomentMatrix`, `pfp`, `minPfp`, `pThreshold`, `configY`,
  `configZ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_04444

open scoped InnerProductSpace

/-! ### Sphere configurations and discrete $p$-frame potentials -/

/-- Unit-norm vectors on $S^{d - 1} \subset \mathbb{R}^d$. -/
abbrev UnitSphereVec (d : ℕ) : Type := FiniteFrame.UnitSphereVec d

/-- Configuration space $S(N, d)$ of ordered $N$-tuples of unit vectors in $\mathbb{R}^d$. -/
abbrev SphereConfig (N d : ℕ) : Type := FiniteFrame.SphereConfig N d

/-- Off-diagonal $p$-frame potential $\mathrm{FP}_{p, N, d}(X)$ for finite $p > 0$. -/
noncomputable abbrev fp (p : ℝ) {N d : ℕ} (X : SphereConfig N d) : ℝ :=
  FiniteFrame.sphereOffDiagPotential p X

/-- Definitional expansion of `fp`. -/
theorem fp_def (p : ℝ) {N d : ℕ} (X : SphereConfig N d) :
    fp p X = FiniteFrame.sphereOffDiagPotential p X := rfl

/-- Off-diagonal double-sum formula for `fp`. -/
theorem fp_eq_sum_erase (p : ℝ) {N d : ℕ} (X : SphereConfig N d) :
    fp p X = ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      |⟪(X i : EuclideanSpace ℝ (Fin d)), (X j : EuclideanSpace ℝ (Fin d))⟫_ℝ| ^ p :=
  FiniteFrame.sphereOffDiagPotential_eq_sum_erase p X

/-- Nonnegativity of `fp`. -/
theorem fp_nonneg (p : ℝ) {N d : ℕ} (X : SphereConfig N d) : 0 ≤ fp p X :=
  FiniteFrame.sphereOffDiagPotential_nonneg p X

/-- Continuity of `fp p` on $S(N, d)$ for $0 < p$. -/
theorem continuous_fp {p : ℝ} (hp : 0 < p) (N d : ℕ) :
    Continuous (fp (N := N) (d := d) p) :=
  FiniteFrame.continuous_sphereOffDiagPotential hp N d

private def offDiagPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 ≠ q.2)

private lemma offDiagPairs_nonempty {N : ℕ} (hN : 2 ≤ N) : (offDiagPairs N).Nonempty :=
  ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩

/-- Coherence / $p = \infty$ frame potential $\max_{k \neq \ell} |\langle x_k, x_\ell \rangle|$
(returning $0$ when $N < 2$). -/
noncomputable def fpInf {N d : ℕ} (X : SphereConfig N d) : ℝ :=
  if h : 2 ≤ N then
    (offDiagPairs N).sup' (offDiagPairs_nonempty h)
      (fun q ↦ |⟪(X q.1 : EuclideanSpace ℝ (Fin d)), (X q.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ|)
  else 0

/-- Definitional expansion of `fpInf` for $2 \le N$. -/
theorem fpInf_eq_sup'_of_two_le {N d : ℕ} (hN : 2 ≤ N) (X : SphereConfig N d) :
    fpInf X = ((Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 ≠ q.2)).sup'
      (⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.ext_iff]⟩⟩)
      (fun q ↦ |⟪(X q.1 : EuclideanSpace ℝ (Fin d)), (X q.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ|) := by
  simp [fpInf, hN, offDiagPairs]

/-- Every distinct pair $(i, j)$ satisfies $|\langle X_i, X_j \rangle| \le \mathrm{fpInf}(X)$. -/
theorem abs_inner_le_fpInf {N d : ℕ} {X : SphereConfig N d} {i j : Fin N} (hij : i ≠ j) :
    |⟪(X i : EuclideanSpace ℝ (Fin d)), (X j : EuclideanSpace ℝ (Fin d))⟫_ℝ| ≤ fpInf X := by
  have hN : 2 ≤ N := by
    by_contra! hlt
    have hi : i.1 = 0 := by omega
    have hj : j.1 = 0 := by omega
    exact hij (Fin.ext (hi.trans hj.symm))
  rw [fpInf_eq_sup'_of_two_le hN]
  have hij_mem : (i, j) ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun q ↦ q.1 ≠ q.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  exact Finset.le_sup'
    (fun q : Fin N × Fin N ↦
      |⟪(X q.1 : EuclideanSpace ℝ (Fin d)), (X q.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ|) hij_mem

/-- Nonnegativity of `fpInf`. -/
theorem fpInf_nonneg {N d : ℕ} (X : SphereConfig N d) : 0 ≤ fpInf X := by
  by_cases hN : 2 ≤ N
  · exact (abs_nonneg _).trans
      (abs_inner_le_fpInf (X := X) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by simp [Fin.ext_iff]))
  · simp [fpInf, hN]

/-- Extended $p$-frame potential $\mathrm{FP}_{p, N, d}(X)$ for $p \in (0, \infty]$ via
`WithTop ℝ`. -/
noncomputable def fpExt (p : WithTop ℝ) {N d : ℕ} (X : SphereConfig N d) : ℝ :=
  match p with
  | some q => fp q X
  | ⊤ => fpInf X

/-- Definitional expansion of `fpExt`. -/
theorem fpExt_def (p : WithTop ℝ) {N d : ℕ} (X : SphereConfig N d) :
    fpExt p X = match p with | some q => fp q X | ⊤ => fpInf X := by rfl

/-- Evaluation of `fpExt` at a finite exponent `p : ℝ`. -/
@[simp] theorem fpExt_some (p : ℝ) {N d : ℕ} (X : SphereConfig N d) :
    fpExt (p : WithTop ℝ) X = fp p X := by rfl

/-- Evaluation of `fpExt` at `⊤`. -/
@[simp] theorem fpExt_top {N d : ℕ} (X : SphereConfig N d) : fpExt ⊤ X = fpInf X := by rfl

/-- Minimal $p$-frame potential $\mathcal{F}_{p, N, d}$. -/
noncomputable abbrev minFp (p : ℝ) (N d : ℕ) : ℝ :=
  FiniteFrame.minSphereOffDiagPotential p N d

/-- Definitional expansion of `minFp`. -/
theorem minFp_def (p : ℝ) (N d : ℕ) :
    minFp p N d = FiniteFrame.minSphereOffDiagPotential p N d := by rfl

/-- Lower bound $\mathcal{F}_{p, N, d} \le \mathrm{FP}_{p, N, d}(X)$. -/
theorem minFp_le {p : ℝ} {N d : ℕ} (X : SphereConfig N d) : minFp p N d ≤ fp p X :=
  FiniteFrame.minSphereOffDiagPotential_le X

/-- Existence of an optimal $N$-point configuration in $S(N, d)$ for $d \ge 1$ and $p > 0$. -/
theorem exists_fp_eq_min {p : ℝ} {d : ℕ} (hd : 1 ≤ d) (hp : 0 < p) (N : ℕ) :
    ∃ X : SphereConfig N d, fp p X = minFp p N d :=
  FiniteFrame.exists_sphereOffDiagPotential_eq_min hd hp N

/-- Predicate asserting that $X \in S(N, d)$ minimizes $\mathrm{FP}_{p, N, d}$. -/
def IsOptimalConfig (p : ℝ) {N d : ℕ} (X : SphereConfig N d) : Prop :=
  fp p X = minFp p N d

/-- Definitional expansion of `IsOptimalConfig`. -/
theorem isOptimalConfig_def (p : ℝ) {N d : ℕ} (X : SphereConfig N d) :
    IsOptimalConfig p X = (fp p X = minFp p N d) := by rfl

/-- Characterization of `IsOptimalConfig`. -/
@[simp] theorem isOptimalConfig_iff {p : ℝ} {N d : ℕ} {X : SphereConfig N d} :
    IsOptimalConfig p X ↔ fp p X = minFp p N d :=
  Iff.of_eq (isOptimalConfig_def p X)

/-- Global lower bound $\mathrm{FP}_{p, N, d}(X) \le \mathrm{FP}_{p, N, d}(Y)$ from optimality. -/
theorem IsOptimalConfig.le {p : ℝ} {N d : ℕ} {X : SphereConfig N d}
    (hX : IsOptimalConfig p X) (Y : SphereConfig N d) : fp p X ≤ fp p Y :=
  (isOptimalConfig_iff.mp hX) ▸ minFp_le Y

/-- Existence of an optimal configuration for $d \ge 1$ and $p > 0$. -/
theorem exists_isOptimalConfig {p : ℝ} {d : ℕ} (hd : 1 ≤ d) (hp : 0 < p) (N : ℕ) :
    ∃ X : SphereConfig N d, IsOptimalConfig p X :=
  exists_fp_eq_min hd hp N

/-! ### Configuration equivalence under orthogonal maps, permutations, and signs -/

/-- Configuration equivalence: $X \sim Y$ iff there exist a linear isometry $U \in O(d)$, a
permutation $\pi \in S_N$, and signs $s_i \in \{-1, 1\}$ with $Y_i = s_i U(X_{\pi(i)})$. -/
def ConfigEquiv {N d : ℕ} (X Y : SphereConfig N d) : Prop :=
  ∃ (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (π : Equiv.Perm (Fin N)) (s : Fin N → ℝ),
    (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ i, (Y i : EuclideanSpace ℝ (Fin d)) = s i • U (X (π i) : EuclideanSpace ℝ (Fin d))

/-- Definitional expansion of `ConfigEquiv`. -/
theorem configEquiv_def {N d : ℕ} (X Y : SphereConfig N d) :
    ConfigEquiv X Y =
      ∃ (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
        (π : Equiv.Perm (Fin N)) (s : Fin N → ℝ),
        (∀ i, s i = 1 ∨ s i = -1) ∧
        ∀ i, (Y i : EuclideanSpace ℝ (Fin d)) =
          s i • U (X (π i) : EuclideanSpace ℝ (Fin d)) := by rfl

/-- Reflexivity of `ConfigEquiv`. -/
theorem configEquiv_refl {N d : ℕ} (X : SphereConfig N d) : ConfigEquiv X X :=
  ⟨LinearIsometryEquiv.refl ℝ _, 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ ↦ by simp⟩

/-- Symmetry of `ConfigEquiv`. -/
theorem configEquiv_symm {N d : ℕ} {X Y : SphereConfig N d} (h : ConfigEquiv X Y) :
    ConfigEquiv Y X := by
  rcases h with ⟨U, π, s, hs, hY⟩
  refine ⟨U.symm, π⁻¹, fun i ↦ s (π⁻¹ i), fun i ↦ hs (π⁻¹ i), fun i ↦ ?_⟩
  dsimp only
  have hi := congrArg U.symm (hY (π⁻¹ i))
  simp only [map_smul, LinearIsometryEquiv.symm_apply_apply] at hi
  rw [show π (π⁻¹ i) = i by simp] at hi
  have hsi : s (π⁻¹ i) • U.symm (Y (π⁻¹ i) : EuclideanSpace ℝ (Fin d)) =
      (s (π⁻¹ i) * s (π⁻¹ i)) • (X i : EuclideanSpace ℝ (Fin d)) := by
    rw [hi, smul_smul]
  have hs_sq : s (π⁻¹ i) * s (π⁻¹ i) = 1 := by
    rcases hs (π⁻¹ i) with h1 | h1 <;> rw [h1] <;> norm_num
  rw [hs_sq, one_smul] at hsi
  exact hsi.symm

/-- Transitivity of `ConfigEquiv`. -/
theorem configEquiv_trans {N d : ℕ} {X Y Z : SphereConfig N d}
    (hXY : ConfigEquiv X Y) (hYZ : ConfigEquiv Y Z) : ConfigEquiv X Z := by
  rcases hXY with ⟨U₁, π₁, s₁, hs₁, hY⟩
  rcases hYZ with ⟨U₂, π₂, s₂, hs₂, hZ⟩
  refine ⟨U₁.trans U₂, π₁ * π₂, fun i ↦ s₂ i * s₁ (π₂ i), fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    rcases hs₂ i with h2 | h2 <;> rcases hs₁ (π₂ i) with h1 | h1 <;> rw [h2, h1] <;> norm_num
  · dsimp only
    rw [hZ i, hY (π₂ i), map_smul, smul_smul, LinearIsometryEquiv.trans_apply,
      Equiv.Perm.coe_mul, Function.comp_apply]

/-- `ConfigEquiv` is an equivalence relation on $S(N, d)$. -/
theorem equivalence_configEquiv (N d : ℕ) : Equivalence (@ConfigEquiv N d) :=
  ⟨configEquiv_refl, @configEquiv_symm N d, @configEquiv_trans N d⟩

/-- Invariance of `fp p` under `ConfigEquiv`. -/
theorem fp_eq_of_configEquiv (p : ℝ) {N d : ℕ} {X Y : SphereConfig N d}
    (h : ConfigEquiv X Y) : fp p X = fp p Y := by
  rcases h with ⟨U, π, s, hs, hY⟩
  rw [fp_eq_sum_erase, fp_eq_sum_erase]
  refine (Fintype.sum_equiv π _ _ fun i ↦ ?_).symm
  refine Finset.sum_bij (fun j _ ↦ π j) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_erase.mpr ⟨π.injective.ne (Finset.ne_of_mem_erase hj), Finset.mem_univ _⟩
  · intro j₁ _ j₂ _ heq
    exact π.injective heq
  · intro k hk
    refine ⟨π⁻¹ k, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.ne_of_mem_erase hk) (by simpa using congrArg π h), Finset.mem_univ _⟩,
      by simp⟩
  · intro j _
    rw [hY i, hY j, real_inner_smul_left, real_inner_smul_right, U.inner_map_map]
    have habs : |s i * (s j * ⟪(X (π i) : EuclideanSpace ℝ (Fin d)),
        (X (π j) : EuclideanSpace ℝ (Fin d))⟫_ℝ)| =
        |⟪(X (π i) : EuclideanSpace ℝ (Fin d)),
          (X (π j) : EuclideanSpace ℝ (Fin d))⟫_ℝ| := by
      have hs1 : |s i| = 1 := by rcases hs i with h1 | h1 <;> rw [h1] <;> norm_num
      have hs2 : |s j| = 1 := by rcases hs j with h1 | h1 <;> rw [h1] <;> norm_num
      rw [abs_mul, abs_mul, hs1, hs2, one_mul, one_mul]
    rw [habs]

/-- Invariance of `fpInf` under `ConfigEquiv`. -/
theorem fpInf_eq_of_configEquiv {N d : ℕ} {X Y : SphereConfig N d} (h : ConfigEquiv X Y) :
    fpInf X = fpInf Y := by
  by_cases hN : 2 ≤ N
  · rcases h with ⟨U, π, s, hs, hY⟩
    rw [fpInf_eq_sup'_of_two_le hN, fpInf_eq_sup'_of_two_le hN]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun q hq ↦ ?_
      have hq' : π⁻¹ q.1 ≠ π⁻¹ q.2 := π.symm.injective.ne (Finset.mem_filter.mp hq).2
      have hmem : (π⁻¹ q.1, π⁻¹ q.2) ∈
          (Finset.univ : Finset (Fin N × Fin N)).filter (fun r ↦ r.1 ≠ r.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩
      have hle := Finset.le_sup' (f := fun r : Fin N × Fin N ↦
        |⟪(Y r.1 : EuclideanSpace ℝ (Fin d)), (Y r.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ|) hmem
      dsimp only at hle
      rw [hY (π⁻¹ q.1), hY (π⁻¹ q.2), real_inner_smul_left, real_inner_smul_right,
        U.inner_map_map, show π (π⁻¹ q.1) = q.1 by simp, show π (π⁻¹ q.2) = q.2 by simp] at hle
      have hs1 : |s (π⁻¹ q.1)| = 1 := by
        rcases hs (π⁻¹ q.1) with h1 | h1 <;> rw [h1] <;> norm_num
      have hs2 : |s (π⁻¹ q.2)| = 1 := by
        rcases hs (π⁻¹ q.2) with h1 | h1 <;> rw [h1] <;> norm_num
      rwa [abs_mul, abs_mul, hs1, hs2, one_mul, one_mul] at hle
    · refine Finset.sup'_le _ _ fun q hq ↦ ?_
      have hq' : π q.1 ≠ π q.2 := π.injective.ne (Finset.mem_filter.mp hq).2
      have hmem : (π q.1, π q.2) ∈
          (Finset.univ : Finset (Fin N × Fin N)).filter (fun r ↦ r.1 ≠ r.2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩
      have hle := Finset.le_sup' (f := fun r : Fin N × Fin N ↦
        |⟪(X r.1 : EuclideanSpace ℝ (Fin d)), (X r.2 : EuclideanSpace ℝ (Fin d))⟫_ℝ|) hmem
      dsimp only at hle ⊢
      rw [hY q.1, hY q.2, real_inner_smul_left, real_inner_smul_right, U.inner_map_map]
      have hs1 : |s q.1| = 1 := by rcases hs q.1 with h1 | h1 <;> rw [h1] <;> norm_num
      have hs2 : |s q.2| = 1 := by rcases hs q.2 with h1 | h1 <;> rw [h1] <;> norm_num
      rwa [abs_mul, abs_mul, hs1, hs2, one_mul, one_mul]
  · simp [fpInf, hN]

/-- Equivalence preserves optimality. -/
theorem isOptimalConfig_of_configEquiv {p : ℝ} {N d : ℕ} {X Y : SphereConfig N d}
    (hX : IsOptimalConfig p X) (hXY : ConfigEquiv X Y) : IsOptimalConfig p Y := by
  rw [isOptimalConfig_iff, ← fp_eq_of_configEquiv p hXY]
  exact isOptimalConfig_iff.mp hX

/-- Uniqueness of optimal configuration up to `ConfigEquiv`. -/
def IsUniqueOptimalConfig (p : ℝ) {N d : ℕ} (X : SphereConfig N d) : Prop :=
  IsOptimalConfig p X ∧ ∀ Y : SphereConfig N d, IsOptimalConfig p Y → ConfigEquiv Y X

/-- Definitional expansion of `IsUniqueOptimalConfig`. -/
theorem isUniqueOptimalConfig_def (p : ℝ) {N d : ℕ} (X : SphereConfig N d) :
    IsUniqueOptimalConfig p X =
      (IsOptimalConfig p X ∧ ∀ Y : SphereConfig N d, IsOptimalConfig p Y → ConfigEquiv Y X) := by
  rfl

/-- Characterization of `IsUniqueOptimalConfig`. -/
@[simp] theorem isUniqueOptimalConfig_iff {p : ℝ} {N d : ℕ} {X : SphereConfig N d} :
    IsUniqueOptimalConfig p X ↔
      IsOptimalConfig p X ∧ ∀ Y : SphereConfig N d, IsOptimalConfig p Y → ConfigEquiv Y X :=
  Iff.of_eq (isUniqueOptimalConfig_def p X)

/-! ### Planar unit vectors, 2D orthogonal maps, and angle configurations -/

private lemma euclid2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  have h := (real_inner_self_eq_norm_sq v).symm
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h
  simpa [RCLike.inner_apply, conj_trivial, sq] using h

/-- Unit vector $x(\theta) = (\cos\theta, \sin\theta) \in S^1 \subset \mathbb{R}^2$. -/
noncomputable def circleVec (θ : ℝ) : UnitSphereVec 2 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 ![Real.cos θ, Real.sin θ]‖ ^ 2 = 1 := by
      rw [euclid2_norm_sq]
      exact Real.cos_sq_add_sin_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa [one_pow] using hsq)⟩

/-- Definitional expansion of `circleVec`. -/
theorem circleVec_def (θ : ℝ) :
    (circleVec θ : EuclideanSpace ℝ (Fin 2)) = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  rfl

/-- Zeroth coordinate of `circleVec θ` is $\cos\theta$. -/
@[simp] theorem circleVec_apply_zero (θ : ℝ) :
    (circleVec θ : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos θ := by
  rw [circleVec_def]; rfl

/-- First coordinate of `circleVec θ` is $\sin\theta$. -/
@[simp] theorem circleVec_apply_one (θ : ℝ) :
    (circleVec θ : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin θ := by
  rw [circleVec_def]; rfl

/-- Inner product $\langle x(\theta), x(\varphi) \rangle = \cos(\theta - \varphi)$. -/
theorem circleVec_inner (θ φ : ℝ) :
    ⟪(circleVec θ : EuclideanSpace ℝ (Fin 2)),
      (circleVec φ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = Real.cos (θ - φ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, circleVec_apply_zero, circleVec_apply_one]
  rw [Real.cos_sub]
  ring

/-- Negation identity $x(\theta + \pi) = -x(\theta)$. -/
theorem circleVec_add_pi (θ : ℝ) :
    (circleVec (θ + Real.pi) : EuclideanSpace ℝ (Fin 2)) =
      -(circleVec θ : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- Integer-$\pi$ shift identity $x(\theta + k\pi) = (-1)^k \cdot x(\theta)$. -/
theorem circleVec_add_int_mul_pi (θ : ℝ) (k : ℤ) :
    (circleVec (θ + (k : ℝ) * Real.pi) : EuclideanSpace ℝ (Fin 2)) =
      ((-1 : ℝ) ^ k) • (circleVec θ : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]

/-- Angle parameterization of every point on $S^1$ with $\theta \in [0, 2\pi)$. -/
theorem exists_angle_circleVec (x : UnitSphereVec 2) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), circleVec θ = x := by
  set a : ℝ := (x : EuclideanSpace ℝ (Fin 2)) 0
  set b : ℝ := (x : EuclideanSpace ℝ (Fin 2)) 1
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have h := euclid2_norm_sq (x : EuclideanSpace ℝ (Fin 2))
    rw [norm_eq_of_mem_sphere x, one_pow] at h
    exact h.symm
  have ha_ge : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha_le : a ≤ 1 := by nlinarith [sq_nonneg b]
  set α : ℝ := Real.arccos a
  have hα₀ : 0 ≤ α := Real.arccos_nonneg a
  have hα₁ : α ≤ Real.pi := Real.arccos_le_pi a
  have hcosα : Real.cos α = a := Real.cos_arccos ha_ge ha_le
  have hsinα : Real.sin α = |b| := by
    have hs : Real.sin α = Real.sqrt (1 - a ^ 2) := Real.sin_arccos a
    have h1a : 1 - a ^ 2 = b ^ 2 := by linarith
    rw [hs, h1a, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb | hb
  · refine ⟨α, ⟨hα₀, by linarith [Real.pi_pos]⟩, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · simp [hcosα, a]
    · simp [hsinα, abs_of_nonneg hb, b]
  · have hb_ne : b ≠ 0 := hb.ne
    have ha_lt1 : a < 1 := by nlinarith [sq_pos_of_ne_zero hb_ne]
    have hα_pos : 0 < α := Real.arccos_pos.mpr ha_lt1
    refine ⟨2 * Real.pi - α, ⟨by linarith, by linarith⟩, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · simp [Real.cos_two_pi_sub, hcosα, a]
    · simp [Real.sin_two_pi_sub, hsinα, abs_of_neg hb, b]

/-- Half-circle angle-and-sign parameterization: every $x \in S^1$ equals $s \cdot x(\theta)$ for
some $\theta \in [0, \pi)$ and $s \in \{-1, 1\}$. -/
theorem exists_angle_sign_circleVec (x : UnitSphereVec 2) :
    ∃ θ ∈ Set.Ico 0 Real.pi, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (x : EuclideanSpace ℝ (Fin 2)) = s • (circleVec θ : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨θ₀, hθ₀, hvec⟩ := exists_angle_circleVec x
  rcases lt_or_ge θ₀ Real.pi with hlt | hge
  · exact ⟨θ₀, ⟨hθ₀.1, hlt⟩, 1, Or.inl rfl, by rw [one_smul, hvec]⟩
  · refine ⟨θ₀ - Real.pi, ⟨by linarith, by linarith [hθ₀.2]⟩, -1, Or.inr rfl, ?_⟩
    rw [← hvec, show θ₀ = (θ₀ - Real.pi) + Real.pi by ring, circleVec_add_pi, sub_add_cancel]
    simp

private noncomputable def rot2DFun (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos α * v 0 - Real.sin α * v 1, Real.sin α * v 0 + Real.cos α * v 1]

private lemma rot2DFun_apply_zero (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2DFun α v 0 = Real.cos α * v 0 - Real.sin α * v 1 := rfl

private lemma rot2DFun_apply_one (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2DFun α v 1 = Real.sin α * v 0 + Real.cos α * v 1 := rfl

private lemma rot2DFun_neg_left_inv (α : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rot2DFun (-α) (rot2DFun α v) = v := by
  ext i
  have hsc := Real.sin_sq_add_cos_sq α
  fin_cases i
  · change rot2DFun (-α) (rot2DFun α v) 0 = v 0
    rw [rot2DFun_apply_zero, rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination (v 0) * hsc
  · change rot2DFun (-α) (rot2DFun α v) 1 = v 1
    rw [rot2DFun_apply_one, rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
    linear_combination (v 1) * hsc

/-- Counterclockwise rotation by $\alpha$ on $\mathbb{R}^2$. -/
noncomputable def rot2D (α : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := rot2DFun α
  invFun := rot2DFun (-α)
  left_inv := rot2DFun_neg_left_inv α
  right_inv v := by
    simpa only [neg_neg] using rot2DFun_neg_left_inv (-α) v
  map_add' x y := by
    ext i
    fin_cases i <;> simp [rot2DFun] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [rot2DFun] <;> ring
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [euclid2_norm_sq, euclid2_norm_sq]
    change (rot2DFun α v 0) ^ 2 + (rot2DFun α v 1) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2
    rw [rot2DFun_apply_zero, rot2DFun_apply_one]
    linear_combination ((v 0) ^ 2 + (v 1) ^ 2) * Real.sin_sq_add_cos_sq α

/-- Action of `rot2D α` on `circleVec θ` is `circleVec (θ + α)`. -/
@[simp] theorem rot2D_circleVec (α θ : ℝ) :
    rot2D α (circleVec θ : EuclideanSpace ℝ (Fin 2)) =
      (circleVec (θ + α) : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [rot2D, rot2DFun, Real.cos_add, Real.sin_add] <;> ring

private def refl2DFun (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![v 0, -v 1]

/-- Reflection across the $x$-axis on $\mathbb{R}^2$. -/
def refl2D : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := refl2DFun
  invFun := refl2DFun
  left_inv v := by ext i; fin_cases i <;> simp [refl2DFun]
  right_inv v := by ext i; fin_cases i <;> simp [refl2DFun]
  map_add' x y := by ext i; fin_cases i <;> simp [refl2DFun]; ring
  map_smul' c x := by ext i; fin_cases i <;> simp [refl2DFun]
  norm_map' v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [euclid2_norm_sq, euclid2_norm_sq]
    simp [refl2DFun]

/-- Action of `refl2D` on `circleVec θ` is `circleVec (-θ)`. -/
@[simp] theorem refl2D_circleVec (θ : ℝ) :
    refl2D (circleVec θ : EuclideanSpace ℝ (Fin 2)) =
      (circleVec (-θ) : EuclideanSpace ℝ (Fin 2)) := by
  ext i
  fin_cases i <;> simp [refl2D, refl2DFun]

/-- Planar unit-circle configuration $X(\theta) = (x(\theta_1), \dots, x(\theta_N)) \in S(N, 2)$. -/
noncomputable def angleConfig {N : ℕ} (θ : Fin N → ℝ) : SphereConfig N 2 :=
  fun i ↦ circleVec (θ i)

/-- Definitional expansion of `angleConfig`. -/
theorem angleConfig_def {N : ℕ} (θ : Fin N → ℝ) :
    angleConfig θ = fun i ↦ circleVec (θ i) := by rfl

/-- Evaluation of `angleConfig`. -/
@[simp] theorem angleConfig_apply {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    angleConfig θ i = circleVec (θ i) := by rfl

/-- Equation `\label{equ:fp2}`: $\mathrm{FP}_{p, N, 2}(X(\theta)) =
\sum_k \sum_{\ell \neq k} |\cos(\theta_k - \theta_\ell)|^p$. -/
theorem fp_angleConfig (p : ℝ) {N : ℕ} (θ : Fin N → ℝ) :
    fp p (angleConfig θ) =
      ∑ k : Fin N, ∑ l ∈ Finset.univ.erase k, |Real.cos (θ k - θ l)| ^ p := by
  rw [fp_eq_sum_erase]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [angleConfig_apply, angleConfig_apply, circleVec_inner]

/-- Shifting all angles by a constant $\alpha$ preserves `ConfigEquiv`. -/
theorem angleConfig_configEquiv_of_add {N : ℕ} (θ : Fin N → ℝ) (α : ℝ) :
    ConfigEquiv (angleConfig θ) (angleConfig (fun i ↦ θ i + α)) :=
  ⟨rot2D α, 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun i ↦ by simp⟩

/-- Negating all angles preserves `ConfigEquiv`. -/
theorem angleConfig_configEquiv_of_neg {N : ℕ} (θ : Fin N → ℝ) :
    ConfigEquiv (angleConfig θ) (angleConfig (fun i ↦ -θ i)) :=
  ⟨refl2D, 1, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun i ↦ by simp⟩

/-- Permuting the angle indices preserves `ConfigEquiv`. -/
theorem angleConfig_configEquiv_of_perm {N : ℕ} (θ : Fin N → ℝ) (π : Equiv.Perm (Fin N)) :
    ConfigEquiv (angleConfig θ) (angleConfig (fun i ↦ θ (π i))) :=
  ⟨LinearIsometryEquiv.refl ℝ _, π, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun i ↦ by simp⟩

/-- Reducing angles modulo $\pi$ preserves `ConfigEquiv`. -/
theorem angleConfig_configEquiv_modPi {N : ℕ} (θ : Fin N → ℝ) :
    ConfigEquiv (angleConfig θ) (angleConfig (fun i ↦ modPi (θ i))) := by
  refine ⟨LinearIsometryEquiv.refl ℝ _, 1,
    fun i ↦ (-1 : ℝ) ^ (⌊θ i / Real.pi⌋), fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    rcases Int.even_or_odd ⌊θ i / Real.pi⌋ with h | h
    · left; exact h.neg_one_zpow
    · right; exact h.neg_one_zpow
  · dsimp only
    rw [angleConfig_apply, angleConfig_apply, Equiv.Perm.coe_one, id_eq,
      LinearIsometryEquiv.coe_refl, id_eq]
    set k : ℤ := ⌊θ i / Real.pi⌋
    have hθ : θ i = modPi (θ i) + (k : ℝ) * Real.pi := eq_modPi_add_floor_mul_pi (θ i)
    conv_rhs =>
      rw [hθ, circleVec_add_int_mul_pi, smul_smul, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hpow : (-1 : ℝ) ^ (k + k) = 1 := by
      rw [← two_mul]
      exact (even_two_mul k).neg_one_zpow
    rw [hpow, one_smul]

/-- Replacing $0$-angles by $\pi$ preserves `ConfigEquiv`. -/
theorem angleConfig_configEquiv_of_modPi_eq {N : ℕ} {θ₁ θ₂ : Fin N → ℝ}
    (hmod : ∀ i, modPi (θ₁ i) = modPi (θ₂ i)) :
    ConfigEquiv (angleConfig θ₁) (angleConfig θ₂) :=
  configEquiv_trans (angleConfig_configEquiv_modPi θ₁) <|
    (configEquiv_symm (angleConfig_configEquiv_modPi θ₂)).imp fun U ⟨π, s, hs, h⟩ ↦
      ⟨π, s, hs, fun i ↦ by simpa only [hmod] using h i⟩

/-- Every $X \in S(N, 2)$ is `ConfigEquiv` to `angleConfig θ` for some
$\theta : \mathrm{Fin}\, N \to [0, \pi)$. -/
theorem exists_angleConfig_configEquiv {N : ℕ} (X : SphereConfig N 2) :
    ∃ θ : Fin N → ℝ, (∀ i, θ i ∈ Set.Ico 0 Real.pi) ∧ ConfigEquiv X (angleConfig θ) := by
  choose θ hθ s hs hX using fun i ↦ exists_angle_sign_circleVec (X i)
  refine ⟨θ, hθ, LinearIsometryEquiv.refl ℝ _, 1, s, hs, fun i ↦ ?_⟩
  rw [angleConfig_apply, Equiv.Perm.coe_one, id_eq, LinearIsometryEquiv.coe_refl, id_eq]
  have hmul : s i • (X i : EuclideanSpace ℝ (Fin 2)) =
      (s i * s i) • (circleVec (θ i) : EuclideanSpace ℝ (Fin 2)) := by
    rw [hX i, smul_smul]
  have hsq : s i * s i = 1 := by rcases hs i with h1 | h1 <;> rw [h1] <;> norm_num
  rw [hsq, one_smul] at hmul
  exact hmul.symm

/-! ### Canonical planar configurations, configuration matrix, and thresholds -/

/-- The orthogonal planar configuration $X_N^\perp$. -/
noncomputable abbrev configPerp (N : ℕ) : SphereConfig N 2 := FiniteFrame.planarPerpConfig N

/-- Definitional equality $X_N^\perp = X(\Theta_N^\perp)$. -/
theorem configPerp_eq_angleConfig_thetaPerp (N : ℕ) :
    configPerp N = angleConfig (thetaPerp N) := by
  ext i j
  simp only [configPerp, FiniteFrame.planarPerpConfig_def, angleConfig_apply, thetaPerp_apply]
  split_ifs <;> fin_cases j <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Potential of $X_N^\perp$ for odd $N$ and $p > 0$. -/
theorem fp_configPerp_odd {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : Odd N) :
    fp p (configPerp N) = ((N : ℝ) - 1) ^ 2 / 2 :=
  FiniteFrame.sphereOffDiagPotential_planarPerpConfig_odd hp hN

/-- Potential of $X_N^\perp$ for even $N$ and $p > 0$. -/
theorem fp_configPerp_even {p : ℝ} (hp : 0 < p) {N : ℕ} (hN : Even N) :
    fp p (configPerp N) = ((N : ℝ) ^ 2 - 2 * (N : ℝ)) / 2 :=
  FiniteFrame.sphereOffDiagPotential_planarPerpConfig_even hp hN

/-- The harmonic frame configuration
$X_N^{(h)} = \{(\cos(j\pi/N), \sin(j\pi/N))\}_{j = 0}^{N - 1}$. -/
noncomputable def configHarmonic (N : ℕ) : SphereConfig N 2 :=
  angleConfig (fun j : Fin N ↦ (j : ℝ) * Real.pi / (N : ℝ))

/-- Definitional expansion of `configHarmonic`. -/
theorem configHarmonic_def (N : ℕ) :
    configHarmonic N = angleConfig (fun j : Fin N ↦ (j : ℝ) * Real.pi / (N : ℝ)) := by rfl

/-- Evaluation of `configHarmonic` at index $j$. -/
@[simp] theorem configHarmonic_apply (N : ℕ) (j : Fin N) :
    configHarmonic N j = circleVec ((j : ℝ) * Real.pi / (N : ℝ)) := by rfl

/-- Exact potential $\mathrm{FP}_{p, 3, 2}(X_3^{(h)}) = 6 \cdot (1 / 2)^p$. -/
theorem fp_configHarmonic_three (p : ℝ) :
    fp p (configHarmonic 3) = 6 * (1 / 2 : ℝ) ^ p := by
  rw [configHarmonic_def, fp_angleConfig]
  have hcos1 : |Real.cos (0 - 1 * Real.pi / 3)| = 1 / 2 := by
    rw [zero_sub, Real.cos_neg, one_mul, Real.cos_pi_div_three, abs_of_pos (by positivity)]
  have hcos2 : |Real.cos (0 - 2 * Real.pi / 3)| = 1 / 2 := by
    rw [zero_sub, Real.cos_neg, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, abs_neg, Real.cos_pi_div_three, abs_of_pos (by positivity)]
  have hcos12 : |Real.cos (1 * Real.pi / 3 - 2 * Real.pi / 3)| = 1 / 2 := by
    rw [show (1 : ℝ) * Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg,
      Real.cos_pi_div_three, abs_of_pos (by positivity)]
  have hsymm : ∀ a b : ℝ, |Real.cos (a - b)| = |Real.cos (b - a)| := fun a b ↦ by
    rw [← neg_sub b a, Real.cos_neg]
  have hv0 : ((0 : Fin 3) : ℝ) = 0 := by norm_num
  have hv1 : ((1 : Fin 3) : ℝ) = 1 := by norm_num
  have hv2 : ((2 : Fin 3) : ℝ) = 2 := by norm_num
  rw [Fin.sum_univ_three]
  rw [show (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
  rw [Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  rw [hv0, hv1, hv2, Nat.cast_ofNat, zero_mul, zero_div]
  rw [hcos1, hcos2, hsymm (1 * Real.pi / 3) 0, hcos1, hcos12,
    hsymm (2 * Real.pi / 3) 0, hcos2, hsymm (2 * Real.pi / 3) (1 * Real.pi / 3), hcos12]
  ring

/-- The Type-$Y$ five-point family
$Y(\alpha) = X(0, 0, \pi / 2 - \alpha, \pi / 2, \pi / 2 + \alpha)$. -/
noncomputable def configY (α : ℝ) : SphereConfig 5 2 :=
  angleConfig ![0, 0, Real.pi / 2 - α, Real.pi / 2, Real.pi / 2 + α]

/-- Definitional expansion of `configY`. -/
theorem configY_def (α : ℝ) :
    configY α = angleConfig ![0, 0, Real.pi / 2 - α, Real.pi / 2, Real.pi / 2 + α] := by rfl

/-- The Type-$Z$ five-point family $Z(\alpha) = X(-\alpha, -\alpha, 0, \alpha, \alpha)$. -/
noncomputable def configZ (α : ℝ) : SphereConfig 5 2 :=
  angleConfig ![-α, -α, 0, α, α]

/-- Definitional expansion of `configZ`. -/
theorem configZ_def (α : ℝ) :
    configZ α = angleConfig ![-α, -α, 0, α, α] := by rfl

/-- Frame-operator / configuration matrix $X_N X_N^T = \sum_{i = 1}^N x_i x_i^T$. -/
noncomputable def configMatrix {N d : ℕ} (X : SphereConfig N d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ ∑ i : Fin N,
    (X i : EuclideanSpace ℝ (Fin d)) a * (X i : EuclideanSpace ℝ (Fin d)) b

/-- Definitional expansion of `configMatrix`. -/
theorem configMatrix_def {N d : ℕ} (X : SphereConfig N d) :
    configMatrix X = Matrix.of fun a b ↦ ∑ i : Fin N,
      (X i : EuclideanSpace ℝ (Fin d)) a * (X i : EuclideanSpace ℝ (Fin d)) b := by rfl

/-- Entrywise evaluation of `configMatrix`. -/
@[simp] theorem configMatrix_apply {N d : ℕ} (X : SphereConfig N d) (a b : Fin d) :
    configMatrix X a b = ∑ i : Fin N,
      (X i : EuclideanSpace ℝ (Fin d)) a * (X i : EuclideanSpace ℝ (Fin d)) b := by rfl

/-- Relation $(1 / N) X_N X_N^T = M(\nu_{X_N})$ to the empirical second-moment matrix. -/
theorem one_div_mul_configMatrix_eq_secondMomentMatrix {N d : ℕ} (hN : 1 ≤ N)
    (X : SphereConfig N d) :
    (1 / (N : ℝ)) • configMatrix X =
      FiniteFrame.secondMomentMatrix (FiniteFrame.empiricalSphereMeasure hN X) := by
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, configMatrix_apply,
    FiniteFrame.secondMomentMatrix_empiricalSphereMeasure hN X, Matrix.of_apply]

/-- Probabilistic $p$-frame potential $\mathrm{PFP}_{p, d}(\mu)$ on $S^{d - 1}$. -/
noncomputable abbrev pfp (p : ℝ) {d : ℕ} (μ : MeasureTheory.ProbabilityMeasure (UnitSphereVec d)) :
    ℝ :=
  FiniteFrame.probFramePotential p μ

/-- Definitional expansion of `pfp`. -/
theorem pfp_def (p : ℝ) {d : ℕ} (μ : MeasureTheory.ProbabilityMeasure (UnitSphereVec d)) :
    pfp p μ = FiniteFrame.probFramePotential p μ := by rfl

/-- Minimal probabilistic $p$-frame potential $\mathcal{P}_{p, d}$. -/
noncomputable abbrev minPfp (p : ℝ) (d : ℕ) : ℝ :=
  FiniteFrame.minProbFramePotential p d

/-- Definitional expansion of `minPfp`. -/
theorem minPfp_def (p : ℝ) (d : ℕ) : minPfp p d = FiniteFrame.minProbFramePotential p d := by rfl

/-- Planar odd-point threshold exponent $p(N)$. -/
noncomputable abbrev pThreshold (N : ℕ) : ℝ :=
  FiniteFrame.planarThresholdExponent N

/-- Definitional expansion of `pThreshold`. -/
theorem pThreshold_def (N : ℕ) : pThreshold N = FiniteFrame.planarThresholdExponent N := by rfl

end Papers.arxiv_2212_04444

end
