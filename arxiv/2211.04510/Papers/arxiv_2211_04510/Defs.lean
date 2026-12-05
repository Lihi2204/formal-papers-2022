module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruihua Fan, Pengfei Zhang, Yingfei Gu,
   "Generalized Real-space Chern Number Formula and Entanglement Hamiltonian", arXiv:2211.04510
   (v1), https://arxiv.org/abs/2211.04510, DOI: https://doi.org/10.21468/SciPostPhys.15.6.249.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Core Definitions for Generalized Real-Space Chern Number and Entanglement Hamiltonian

Defines the two-dimensional lattice single-particle Hilbert space
$\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$, exponentially localized gapped spectral
projectors, spatial multiplication projectors, three-sector and four-quadrant partitions of
$\mathbb{Z}^2$, Kitaev's real-space Chern number $\nu(P)$, the higher-order generalized
real-space invariants $\alpha_3(m, n)$, $\alpha_2(m, n)$, and $\rho(m, n)$, and the electric and
thermal Hall conductance relations.

## Main declarations

- `LatticeSite`, `latNorm`, `latDist`: lattice sites $(x, y, a) \in \mathbb{Z}^2 \times \sigma$ with
  $\ell^1$ spatial norm and distance.
- `SingleParticleHilbert`, `siteBasis`, `siteHilbertBasis`: canonical single-particle Hilbert space
  $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$ and its orthonormal site basis.
- `IsTraceClassOp`: trace-class operator predicate on complex Hilbert spaces via
  `TauCeti.OperatorIdealFamily.traceClass`.
- `GappedProjector`: orthogonal projector $P = P^2 = P^\dagger$ on `SingleParticleHilbert σ` with
  exponentially decaying matrix elements $|P_{jk}| \le C e^{-\|j - k\|_1 / \xi}$.
- `spatialProj`: orthogonal projection onto a spatial subset $S \subseteq \mathbb{Z}^2$.
- `SectorPartition`, `standardKitaevPartition`: three-sector partitions
  $A \sqcup B \sqcup C = \mathbb{Z}^2$ with linear triple-junction cone separation.
- `FourQuadrantPartition`, `standardFourQuadrantPartition`: four-quadrant partition
  $Q_1 \sqcup Q_2 \sqcup Q_3 \sqcup Q_4 = \mathbb{Z}^2$ and half-plane projectors
  $\Pi_x = Q_1 \cup Q_4$, $\Pi_y = Q_1 \cup Q_2$.
- `realSpaceChern`, `alphaThree`, `alphaTwo`, `rhoQuadrant`: Kitaev real-space Chern number
  (Eq. 2.3) and its higher-order generalizations (Eqs. 2.8–2.10, A.1–A.3).
- `electricHallConductance`, `chiralCentralChargeComplex`, `chiralCentralChargeMajorana`:
  Hall transport coefficients in complex and Majorana bases (Eqs. 2.5, 2.7).

## Source correspondence

`main.tex`, Sections 2.1–2.2 & Appendix A:
- Section 2.1 (, Eqs. 2.1–2.7): `GappedProjector`,
  `spatialProj`, `realSpaceChern`, `electricHallConductance`, `chiralCentralChargeComplex`,
  `chiralCentralChargeMajorana`.
- Section 2.2 (, Eqs. 2.8–2.9) & Appendix A
  (, Eqs. A.1–A.3): `alphaThree`, `alphaTwo`,
  `FourQuadrantPartition`, `rhoQuadrant`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Topology InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2211_04510

/-! ### Two-dimensional lattice geometry and single-particle Hilbert space -/

/-- A lattice site in $\mathbb{Z}^2$ equipped with a local orbital/spin index in `σ`. -/
abbrev LatticeSite (σ : Type*) := (ℤ × ℤ) × σ

/-- Spatial $\ell^1$ norm $|x| + |y|$ of a two-dimensional lattice coordinate. -/
def latNorm (p : ℤ × ℤ) : ℝ := |(p.1 : ℝ)| + |(p.2 : ℝ)|

theorem latNorm_def (p : ℤ × ℤ) : latNorm p = |(p.1 : ℝ)| + |(p.2 : ℝ)| := by rw [latNorm]

@[simp]
theorem latNorm_zero : latNorm (0, 0) = 0 := by simp [latNorm_def]

theorem latNorm_nonneg (p : ℤ × ℤ) : 0 ≤ latNorm p := by
  rw [latNorm_def]; positivity

/-- Spatial $\ell^1$ distance $|x_1 - x_2| + |y_1 - y_2|$ between two lattice coordinates. -/
def latDist (p q : ℤ × ℤ) : ℝ := |(p.1 - q.1 : ℝ)| + |(p.2 - q.2 : ℝ)|

theorem latDist_def (p q : ℤ × ℤ) : latDist p q = |(p.1 - q.1 : ℝ)| + |(p.2 - q.2 : ℝ)| := by
  rw [latDist]

@[simp]
theorem latDist_self (p : ℤ × ℤ) : latDist p p = 0 := by simp [latDist_def]

theorem latDist_nonneg (p q : ℤ × ℤ) : 0 ≤ latDist p q := by
  rw [latDist_def]; positivity

theorem latDist_comm (p q : ℤ × ℤ) : latDist p q = latDist q p := by
  simp only [latDist_def, abs_sub_comm]

theorem latDist_triangle (p q r : ℤ × ℤ) : latDist p r ≤ latDist p q + latDist q r := by
  rw [latDist_def, latDist_def, latDist_def]
  have h1 : |(p.1 - r.1 : ℝ)| ≤ |(p.1 - q.1 : ℝ)| + |(q.1 - r.1 : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le (p.1 - q.1 : ℝ) (q.1 - r.1 : ℝ)
  have h2 : |(p.2 - r.2 : ℝ)| ≤ |(p.2 - q.2 : ℝ)| + |(q.2 - r.2 : ℝ)| := by
    simpa [sub_add_sub_cancel] using abs_add_le (p.2 - q.2 : ℝ) (q.2 - r.2 : ℝ)
  linarith

/-- Single-particle Hilbert space $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$. -/
abbrev SingleParticleHilbert (σ : Type*) := lp (fun _ : LatticeSite σ ↦ ℂ) 2

/-- Orthonormal Hilbert basis of `SingleParticleHilbert σ` indexed by lattice sites. -/
def siteHilbertBasis (σ : Type*) : HilbertBasis (LatticeSite σ) ℂ (SingleParticleHilbert σ) :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

/-- Canonical basis vector $|j\rangle$ localized at site $j \in \mathbb{Z}^2 \times \sigma$. -/
def siteBasis {σ : Type*} (j : LatticeSite σ) : SingleParticleHilbert σ :=
  siteHilbertBasis σ j

theorem siteHilbertBasis_apply {σ : Type*} (j : LatticeSite σ) :
    siteHilbertBasis σ j = siteBasis j := by rw [siteBasis]

theorem siteBasis_norm {σ : Type*} (j : LatticeSite σ) : ‖siteBasis j‖ = 1 :=
  (siteHilbertBasis σ).orthonormal.1 j

theorem inner_siteBasis {σ : Type*} [DecidableEq σ] (j k : LatticeSite σ) :
    ⟪siteBasis j, siteBasis k⟫_ℂ = if j = k then 1 else 0 := by
  simpa [siteBasis] using orthonormal_iff_ite.mp (siteHilbertBasis σ).orthonormal j k

/-- Trace-class membership predicate on a complex Hilbert space via
`TauCeti.OperatorIdealFamily.traceClass`. -/
def IsTraceClassOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) : Prop :=
  T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

theorem isTraceClassOp_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) :
    IsTraceClassOp T =
      (T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) := by
  rw [IsTraceClassOp]

/-! ### Gapped spectral projectors and spatial projectors -/

/-- Orthogonal spectral projector $P = \frac{1}{2}(I - \mathrm{sgn}(h))$ of a gapped local
quadratic fermion Hamiltonian on a 2D infinite lattice, satisfying $P^2 = P$, $P^\dagger = P$,
and exponential off-diagonal decay $|P_{jk}| \le C e^{-\|j - k\|_1 / \xi}$ (Eq. 2.2). -/
structure GappedProjector (σ : Type*) [Fintype σ] where
  /-- Underlying bounded linear operator on $\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$. -/
  op : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ
  /-- Idempotence $P^2 = P$. -/
  isIdempotent : op * op = op
  /-- Self-adjointness $P^\dagger = P$. -/
  isSelfAdjoint : IsSelfAdjoint op
  /-- Prefactor $C > 0$ in the exponential localization bound. -/
  decayConst : ℝ
  /-- Correlation length $\xi > 0$. -/
  corrLength : ℝ
  /-- Positivity of $C$. -/
  decayConst_pos : 0 < decayConst
  /-- Positivity of $\xi$. -/
  corrLength_pos : 0 < corrLength
  /-- Exponential decay $|P_{jk}| \le C e^{-\|j - k\|_1 / \xi}$ of matrix elements. -/
  decay : ∀ j k : LatticeSite σ,
    ‖⟪siteBasis j, op (siteBasis k)⟫_ℂ‖ ≤
      decayConst * Real.exp (-latDist j.1 k.1 / corrLength)

section SpatialProj

private lemma memℓp_spatialMask {σ : Type*} (S : Set (ℤ × ℤ)) (ψ : SingleParticleHilbert σ) :
    Memℓp (fun j : LatticeSite σ ↦
      @ite _ (j.1 ∈ S) (Classical.propDecidable _) (ψ j) (0 : ℂ)) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (ψ.2.summable (by norm_num)).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
  dsimp only
  split_ifs
  · exact le_rfl
  · simp

/-- Spatial multiplication projector onto a subset $S \subseteq \mathbb{Z}^2$, acting on
$\ell^2(\mathbb{Z}^2 \times \sigma, \mathbb{C})$ by multiplying site coordinates in $S$ by $1$
and outside $S$ by $0$. -/
def spatialProj {σ : Type*} (S : Set (ℤ × ℤ)) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ⟨fun j ↦ @ite _ (j.1 ∈ S) (Classical.propDecidable _) (ψ j) 0, memℓp_spatialMask S ψ⟩
      map_add' := fun ψ φ ↦ by
        ext j; simp only [lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext j; simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
    1 fun ψ ↦ by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity) ?_ (by norm_num)
      refine (memℓp_spatialMask S ψ).summable (by norm_num) |>.tsum_le_tsum (fun j ↦ ?_)
        (ψ.2.summable (by norm_num))
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs
      · exact le_rfl
      · simp

@[simp]
theorem spatialProj_apply {σ : Type*} (S : Set (ℤ × ℤ)) (ψ : SingleParticleHilbert σ)
    (j : LatticeSite σ) :
    spatialProj S ψ j = @ite _ (j.1 ∈ S) (Classical.propDecidable _) (ψ j) 0 := by
  rw [spatialProj]
  rfl

theorem spatialProj_siteBasis {σ : Type*} (S : Set (ℤ × ℤ)) (j : LatticeSite σ) :
    spatialProj S (siteBasis j) =
      @ite _ (j.1 ∈ S) (Classical.propDecidable _) (siteBasis j) 0 := by
  classical
  ext k
  have hk : siteBasis j k = ⟪siteBasis k, siteBasis j⟫_ℂ := by
    simpa [siteBasis, siteHilbertBasis] using
      (siteHilbertBasis σ).repr_apply_apply (siteBasis j) k
  simp only [spatialProj_apply]
  split_ifs with h1 h2 h3
  · rfl
  · have hkj : k ≠ j := fun h ↦ h2 (h ▸ h1)
    rw [hk, siteBasis, siteBasis, orthonormal_iff_ite.mp (siteHilbertBasis σ).orthonormal k j,
      ite_eq_right (fun h ↦ absurd h hkj)]
    simp
  · have hkj : k ≠ j := fun h ↦ h1 (h ▸ h3)
    rw [hk, siteBasis, siteBasis, orthonormal_iff_ite.mp (siteHilbertBasis σ).orthonormal k j,
      ite_eq_right (fun h ↦ absurd h hkj)]
  · simp

@[simp]
theorem spatialProj_univ {σ : Type*} :
    (spatialProj Set.univ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = 1 := by
  ext ψ j; simp

@[simp]
theorem spatialProj_empty {σ : Type*} :
    (spatialProj ∅ : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) = 0 := by
  ext ψ j; simp

theorem spatialProj_mul_spatialProj {σ : Type*} (S T : Set (ℤ × ℤ)) :
    (spatialProj S : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) * spatialProj T =
      spatialProj (S ∩ T) := by
  ext ψ j
  change spatialProj S (spatialProj T ψ) j = spatialProj (S ∩ T) ψ j
  simp only [spatialProj_apply]
  split_ifs with hT hS hST <;> simp_all

@[simp]
theorem spatialProj_idem {σ : Type*} (S : Set (ℤ × ℤ)) :
    (spatialProj S : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) * spatialProj S =
      spatialProj S := by
  rw [spatialProj_mul_spatialProj, Set.inter_self]

theorem spatialProj_isSelfAdjoint {σ : Type*} (S : Set (ℤ × ℤ)) :
    IsSelfAdjoint (spatialProj S : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro ψ φ
  change ⟪spatialProj S ψ, φ⟫_ℂ = ⟪ψ, spatialProj S φ⟫_ℂ
  simp only [lp.inner_eq_tsum, spatialProj_apply]
  refine tsum_congr fun j ↦ ?_
  split_ifs <;> simp

theorem spatialProj_union_of_disjoint {σ : Type*} {S T : Set (ℤ × ℤ)} (h : Disjoint S T) :
    (spatialProj (S ∪ T) : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj S + spatialProj T := by
  ext ψ j
  simp only [add_apply, lp.coeFn_add, Pi.add_apply, spatialProj_apply]
  by_cases hS : j.1 ∈ S
  · have hT : j.1 ∉ T := Set.disjoint_left.mp h hS
    have hST : j.1 ∈ S ∪ T := Or.inl hS
    simp [hS, hT, hST]
  · by_cases hT : j.1 ∈ T
    · have hST : j.1 ∈ S ∪ T := Or.inr hT
      simp [hS, hT, hST]
    · have hST : j.1 ∉ S ∪ T := by simp [hS, hT]
      simp [hS, hT, hST]

end SpatialProj

/-! ### Three-sector and four-quadrant partitions of $\mathbb{Z}^2$ -/

/-- A tripartition $A \sqcup B \sqcup C = \mathbb{Z}^2$ into three disjoint angular sectors meeting
at the origin, satisfying the linear triple-junction cone separation inequality
$c (\|a\|_1 + \|b\|_1 + \|d\|_1) \le \|a - b\|_1 + \|b - d\|_1 + \|d - a\|_1$. -/
structure SectorPartition where
  /-- First sector $A$. -/
  A : Set (ℤ × ℤ)
  /-- Second sector $B$. -/
  B : Set (ℤ × ℤ)
  /-- Third sector $C$. -/
  C : Set (ℤ × ℤ)
  /-- $A$ and $B$ are disjoint. -/
  disjoint_AB : Disjoint A B
  /-- $B$ and $C$ are disjoint. -/
  disjoint_BC : Disjoint B C
  /-- $C$ and $A$ are disjoint. -/
  disjoint_CA : Disjoint C A
  /-- $A \cup B \cup C = \mathbb{Z}^2$. -/
  union_eq_univ : A ∪ B ∪ C = Set.univ
  /-- Linear triple-junction separation constant $c > 0$. -/
  sepConst : ℝ
  /-- Positivity of $c$. -/
  sepConst_pos : 0 < sepConst
  /-- Triple-junction separation bound for triples $(a, b, d) \in A \times B \times C$. -/
  triple_sep : ∀ a ∈ A, ∀ b ∈ B, ∀ d ∈ C,
    sepConst * (latNorm a + latNorm b + latNorm d) ≤ latDist a b + latDist b d + latDist d a

/-- Canonical three-sector partition of $\mathbb{Z}^2$ into first quadrant
$A = \{x \ge 0, y \ge 0\}$, second quadrant $B = \{x < 0, y \ge 0\}$, and lower half-plane
$C = \{y < 0\}$. -/
def standardKitaevPartition : SectorPartition where
  A := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
  B := {p | p.1 < 0 ∧ 0 ≤ p.2}
  C := {p | p.2 < 0}
  disjoint_AB := Set.disjoint_left.mpr fun _ hA hB ↦ not_le.mpr hB.1 hA.1
  disjoint_BC := Set.disjoint_left.mpr fun _ hB hC ↦ not_le.mpr hC hB.2
  disjoint_CA := Set.disjoint_left.mpr fun _ hC hA ↦ not_le.mpr hC hA.2
  union_eq_univ := by
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_or_ge p.2 0 with hy | hy
    · exact Or.inr hy
    · rcases lt_or_ge p.1 0 with hx | hx
      · exact Or.inl (Or.inr ⟨hx, hy⟩)
      · exact Or.inl (Or.inl ⟨hx, hy⟩)
  sepConst := 1 / 2
  sepConst_pos := by norm_num
  triple_sep := by
    rintro ⟨ax, ay⟩ ⟨hax, hay⟩ ⟨bx, by_⟩ ⟨hbx, hby⟩ ⟨dx, dy⟩ hdy
    have hax' : (0 : ℝ) ≤ ax := by exact_mod_cast hax
    have hay' : (0 : ℝ) ≤ ay := by exact_mod_cast hay
    have hbx' : (bx : ℝ) < 0 := by exact_mod_cast hbx
    have hby' : (0 : ℝ) ≤ by_ := by exact_mod_cast hby
    have hdy' : (dy : ℝ) < 0 := by exact_mod_cast hdy
    simp only [latNorm_def, latDist_def]
    rw [abs_of_nonneg hax', abs_of_nonneg hay', abs_of_neg hbx', abs_of_nonneg hby',
      abs_of_neg hdy']
    have h1 : (ax : ℝ) - bx ≤ |(ax : ℝ) - bx| := le_abs_self _
    have h2 : (ay : ℝ) - dy ≤ |(dy : ℝ) - ay| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h3 : (by_ : ℝ) - dy ≤ |(by_ : ℝ) - dy| := le_abs_self _
    have h4 : |(dx : ℝ)| ≤ |(bx : ℝ) - dx| + |(dx : ℝ) - ax| := by
      rcases le_or_gt (dx : ℝ) 0 with hdx | hdx
      · rw [abs_of_nonpos hdx]
        have : (ax : ℝ) - dx ≤ |(dx : ℝ) - ax| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith [abs_nonneg ((bx : ℝ) - dx)]
      · rw [abs_of_pos hdx]
        have : (dx : ℝ) - bx ≤ |(bx : ℝ) - dx| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith [abs_nonneg ((dx : ℝ) - ax)]
    linarith [abs_nonneg ((ay : ℝ) - by_), abs_nonneg (dx : ℝ)]

/-- Four-quadrant partition $Q_1, Q_2, Q_3, Q_4$ of $\mathbb{Z}^2$ (Appendix A, Eq. A.3),
together with the right half-plane $\Pi_x = Q_1 \cup Q_4$ and upper half-plane
$\Pi_y = Q_1 \cup Q_2$. -/
structure FourQuadrantPartition where
  /-- First quadrant $Q_1$. -/
  Q₁ : Set (ℤ × ℤ)
  /-- Second quadrant $Q_2$. -/
  Q₂ : Set (ℤ × ℤ)
  /-- Third quadrant $Q_3$. -/
  Q₃ : Set (ℤ × ℤ)
  /-- Fourth quadrant $Q_4$. -/
  Q₄ : Set (ℤ × ℤ)
  /-- Mutual disjointness. -/
  disjoint_12 : Disjoint Q₁ Q₂
  disjoint_13 : Disjoint Q₁ Q₃
  disjoint_14 : Disjoint Q₁ Q₄
  disjoint_23 : Disjoint Q₂ Q₃
  disjoint_24 : Disjoint Q₂ Q₄
  disjoint_34 : Disjoint Q₃ Q₄
  /-- Full cover $Q_1 \cup Q_2 \cup Q_3 \cup Q_4 = \mathbb{Z}^2$. -/
  union_eq_univ : Q₁ ∪ Q₂ ∪ Q₃ ∪ Q₄ = Set.univ
  /-- Opposite quadrants $Q_1, Q_3$ are separated through the origin. -/
  sep_13 : ∀ a ∈ Q₁, ∀ b ∈ Q₃, latNorm a + latNorm b ≤ latDist a b
  /-- Opposite quadrants $Q_2, Q_4$ are separated through the origin. -/
  sep_24 : ∀ a ∈ Q₂, ∀ b ∈ Q₄, latNorm a + latNorm b ≤ latDist a b

/-- Standard coordinate quadrants $Q_1 = \{x \ge 0, y \ge 0\}$, $Q_2 = \{x < 0, y \ge 0\}$,
$Q_3 = \{x < 0, y < 0\}$, $Q_4 = \{x \ge 0, y < 0\}$. -/
def standardFourQuadrantPartition : FourQuadrantPartition where
  Q₁ := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
  Q₂ := {p | p.1 < 0 ∧ 0 ≤ p.2}
  Q₃ := {p | p.1 < 0 ∧ p.2 < 0}
  Q₄ := {p | 0 ≤ p.1 ∧ p.2 < 0}
  disjoint_12 := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2.1 h1.1
  disjoint_13 := Set.disjoint_left.mpr fun _ h1 h3 ↦ not_le.mpr h3.1 h1.1
  disjoint_14 := Set.disjoint_left.mpr fun _ h1 h4 ↦ not_le.mpr h4.2 h1.2
  disjoint_23 := Set.disjoint_left.mpr fun _ h2 h3 ↦ not_le.mpr h3.2 h2.2
  disjoint_24 := Set.disjoint_left.mpr fun _ h2 h4 ↦ not_le.mpr h2.1 h4.1
  disjoint_34 := Set.disjoint_left.mpr fun _ h3 h4 ↦ not_le.mpr h3.1 h4.1
  union_eq_univ := by
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases lt_or_ge p.1 0 with hx | hx <;> rcases lt_or_ge p.2 0 with hy | hy
    · exact Or.inl (Or.inr ⟨hx, hy⟩)
    · exact Or.inl (Or.inl (Or.inr ⟨hx, hy⟩))
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hx, hy⟩))
  sep_13 := by
    rintro ⟨ax, ay⟩ ⟨hax, hay⟩ ⟨bx, by_⟩ ⟨hbx, hby⟩
    have hax' : (0 : ℝ) ≤ ax := by exact_mod_cast hax
    have hay' : (0 : ℝ) ≤ ay := by exact_mod_cast hay
    have hbx' : (bx : ℝ) < 0 := by exact_mod_cast hbx
    have hby' : (by_ : ℝ) < 0 := by exact_mod_cast hby
    simp only [latNorm_def, latDist_def]
    rw [abs_of_nonneg hax', abs_of_nonneg hay', abs_of_neg hbx', abs_of_neg hby',
      abs_of_pos (by linarith), abs_of_pos (by linarith)]
    linarith
  sep_24 := by
    rintro ⟨ax, ay⟩ ⟨hax, hay⟩ ⟨bx, by_⟩ ⟨hbx, hby⟩
    have hax' : (ax : ℝ) < 0 := by exact_mod_cast hax
    have hay' : (0 : ℝ) ≤ ay := by exact_mod_cast hay
    have hbx' : (0 : ℝ) ≤ bx := by exact_mod_cast hbx
    have hby' : (by_ : ℝ) < 0 := by exact_mod_cast hby
    simp only [latNorm_def, latDist_def]
    rw [abs_of_neg hax', abs_of_nonneg hay', abs_of_nonneg hbx', abs_of_neg hby',
      abs_of_neg (by linarith), abs_of_pos (by linarith)]
    linarith

/-- Right half-plane projector $\Pi_x = \Pi_1 + \Pi_4$ (Eq. A.3). -/
def FourQuadrantPartition.projX {σ : Type*} (Q : FourQuadrantPartition) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj (Q.Q₁ ∪ Q.Q₄)

/-- Upper half-plane projector $\Pi_y = \Pi_1 + \Pi_2$ (Eq. A.3). -/
def FourQuadrantPartition.projY {σ : Type*} (Q : FourQuadrantPartition) :
    SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ :=
  spatialProj (Q.Q₁ ∪ Q.Q₂)

theorem FourQuadrantPartition.projX_eq_add {σ : Type*} (Q : FourQuadrantPartition) :
    (Q.projX : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj Q.Q₁ + spatialProj Q.Q₄ :=
  spatialProj_union_of_disjoint Q.disjoint_14

theorem FourQuadrantPartition.projY_eq_add {σ : Type*} (Q : FourQuadrantPartition) :
    (Q.projY : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj Q.Q₁ + spatialProj Q.Q₂ :=
  spatialProj_union_of_disjoint Q.disjoint_12

/-! ### Kitaev's real-space Chern number and generalized invariants -/

/-- Kitaev's real-space Chern number (Eq. 2.3):
$\nu(P) = 12\pi i \, [\mathrm{Tr}(P A P B P C) - \mathrm{Tr}(P C P B P A)]$. -/
def realSpaceChern {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition := standardKitaevPartition) : ℂ :=
  (12 * Real.pi * Complex.I) *
    (P.op * spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C -
      P.op * spatialProj S.C * P.op * spatialProj S.B * P.op * spatialProj S.A).operatorTrace

/-- Higher-order three-sector generalized Chern invariant (Eqs. 2.8, A.1):
$\alpha_3(m, n) := 12\pi i \,
[\mathrm{Tr}((PAP)^m PBP (PCP)^n) - \mathrm{Tr}((PCP)^n PBP (PAP)^m)]$. -/
def alphaThree {σ : Type*} [Fintype σ] (P : GappedProjector σ) (S : SectorPartition)
    (m n : ℕ) : ℂ :=
  (12 * Real.pi * Complex.I) *
    ((P.op * spatialProj S.A * P.op) ^ m * (P.op * spatialProj S.B * P.op) *
        (P.op * spatialProj S.C * P.op) ^ n -
      (P.op * spatialProj S.C * P.op) ^ n * (P.op * spatialProj S.B * P.op) *
        (P.op * spatialProj S.A * P.op) ^ m).operatorTrace

/-- Higher-order two-sector commutator invariant on the infinite plane (Eqs. 2.9, A.2):
$\alpha_2(m, n) := 4\pi i \, \mathrm{Tr}[(PAP)^m, (PBP)^n]$. -/
def alphaTwo {σ : Type*} [Fintype σ] (P : GappedProjector σ) (S : SectorPartition)
    (m n : ℕ) : ℂ :=
  (4 * Real.pi * Complex.I) *
    ((P.op * spatialProj S.A * P.op) ^ m * (P.op * spatialProj S.B * P.op) ^ n -
      (P.op * spatialProj S.B * P.op) ^ n * (P.op * spatialProj S.A * P.op) ^ m).operatorTrace

/-- Four-quadrant half-plane commutator invariant (Eq. A.3):
$\rho(m, n) := 2\pi i \, \mathrm{Tr}[(P \Pi_x P)^m, (P \Pi_y P)^n]$. -/
def rhoQuadrant {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : FourQuadrantPartition := standardFourQuadrantPartition) (m n : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I) *
    ((P.op * Q.projX * P.op) ^ m * (P.op * Q.projY * P.op) ^ n -
      (P.op * Q.projY * P.op) ^ n * (P.op * Q.projX * P.op) ^ m).operatorTrace

/-! ### Electric and thermal Hall conductance relations (Eqs. 2.5, 2.7) -/

/-- Electric Hall conductance $\sigma_{xy} = \nu(P) / (2\pi)$ in the complex fermion basis
(Eq. 2.5). -/
def electricHallConductance (ν : ℂ) : ℂ := ν / (2 * Real.pi)

/-- Chiral central charge $c_- = \nu(P)$ in the complex fermion basis (Eq. 2.5). -/
def chiralCentralChargeComplex (ν : ℂ) : ℂ := ν

/-- Chiral central charge $c_- = \nu(P) / 2$ in the Majorana fermion basis (Eq. 2.7). -/
def chiralCentralChargeMajorana (ν : ℂ) : ℂ := ν / 2

/-- Site basis vector `siteBasis j` equals `siteHilbertBasis σ j`. -/
theorem siteBasis_def {σ : Type*} (j : LatticeSite σ) :
    siteBasis j = siteHilbertBasis σ j := by rw [siteBasis]

/-- Sector `A` of `standardKitaevPartition`. -/
theorem standardKitaevPartition_A :
    standardKitaevPartition.A = {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  rw [standardKitaevPartition]

/-- Sector `B` of `standardKitaevPartition`. -/
theorem standardKitaevPartition_B :
    standardKitaevPartition.B = {p | p.1 < 0 ∧ 0 ≤ p.2} := by
  rw [standardKitaevPartition]

/-- Sector `C` of `standardKitaevPartition`. -/
theorem standardKitaevPartition_C :
    standardKitaevPartition.C = {p | p.2 < 0} := by
  rw [standardKitaevPartition]

/-- Quadrant `Q₁` of `standardFourQuadrantPartition`. -/
theorem standardFourQuadrantPartition_Q₁ :
    standardFourQuadrantPartition.Q₁ = {p | 0 ≤ p.1 ∧ 0 ≤ p.2} := by
  rw [standardFourQuadrantPartition]

/-- Quadrant `Q₂` of `standardFourQuadrantPartition`. -/
theorem standardFourQuadrantPartition_Q₂ :
    standardFourQuadrantPartition.Q₂ = {p | p.1 < 0 ∧ 0 ≤ p.2} := by
  rw [standardFourQuadrantPartition]

/-- Quadrant `Q₃` of `standardFourQuadrantPartition`. -/
theorem standardFourQuadrantPartition_Q₃ :
    standardFourQuadrantPartition.Q₃ = {p | p.1 < 0 ∧ p.2 < 0} := by
  rw [standardFourQuadrantPartition]

/-- Quadrant `Q₄` of `standardFourQuadrantPartition`. -/
theorem standardFourQuadrantPartition_Q₄ :
    standardFourQuadrantPartition.Q₄ = {p | 0 ≤ p.1 ∧ p.2 < 0} := by
  rw [standardFourQuadrantPartition]

/-- Definitional expansion of `FourQuadrantPartition.projX`. -/
theorem FourQuadrantPartition.projX_def {σ : Type*} (Q : FourQuadrantPartition) :
    (Q.projX : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj (Q.Q₁ ∪ Q.Q₄) := by
  rw [FourQuadrantPartition.projX]

/-- Definitional expansion of `FourQuadrantPartition.projY`. -/
theorem FourQuadrantPartition.projY_def {σ : Type*} (Q : FourQuadrantPartition) :
    (Q.projY : SingleParticleHilbert σ →L[ℂ] SingleParticleHilbert σ) =
      spatialProj (Q.Q₁ ∪ Q.Q₂) := by
  rw [FourQuadrantPartition.projY]

/-- Definitional expansion of `realSpaceChern`. -/
theorem realSpaceChern_def {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (S : SectorPartition := standardKitaevPartition) :
    realSpaceChern P S =
      (12 * Real.pi * Complex.I) *
        (P.op * spatialProj S.A * P.op * spatialProj S.B * P.op * spatialProj S.C -
          P.op * spatialProj S.C * P.op * spatialProj S.B * P.op *
            spatialProj S.A).operatorTrace := by
  rw [realSpaceChern]

/-- Definitional expansion of `alphaThree`. -/
theorem alphaThree_def {σ : Type*} [Fintype σ] (P : GappedProjector σ) (S : SectorPartition)
    (m n : ℕ) :
    alphaThree P S m n =
      (12 * Real.pi * Complex.I) *
        ((P.op * spatialProj S.A * P.op) ^ m * (P.op * spatialProj S.B * P.op) *
            (P.op * spatialProj S.C * P.op) ^ n -
          (P.op * spatialProj S.C * P.op) ^ n * (P.op * spatialProj S.B * P.op) *
            (P.op * spatialProj S.A * P.op) ^ m).operatorTrace := by
  rw [alphaThree]

/-- Definitional expansion of `alphaTwo`. -/
theorem alphaTwo_def {σ : Type*} [Fintype σ] (P : GappedProjector σ) (S : SectorPartition)
    (m n : ℕ) :
    alphaTwo P S m n =
      (4 * Real.pi * Complex.I) *
        ((P.op * spatialProj S.A * P.op) ^ m * (P.op * spatialProj S.B * P.op) ^ n -
          (P.op * spatialProj S.B * P.op) ^ n *
            (P.op * spatialProj S.A * P.op) ^ m).operatorTrace := by
  rw [alphaTwo]

/-- Definitional expansion of `rhoQuadrant`. -/
theorem rhoQuadrant_def {σ : Type*} [Fintype σ] (P : GappedProjector σ)
    (Q : FourQuadrantPartition := standardFourQuadrantPartition) (m n : ℕ) :
    rhoQuadrant P Q m n =
      (2 * Real.pi * Complex.I) *
        ((P.op * Q.projX * P.op) ^ m * (P.op * Q.projY * P.op) ^ n -
          (P.op * Q.projY * P.op) ^ n * (P.op * Q.projX * P.op) ^ m).operatorTrace := by
  rw [rhoQuadrant]

/-- Definitional expansion of `electricHallConductance`. -/
theorem electricHallConductance_def (ν : ℂ) :
    electricHallConductance ν = ν / (2 * Real.pi) := by
  rw [electricHallConductance]

/-- Definitional expansion of `chiralCentralChargeComplex`. -/
theorem chiralCentralChargeComplex_def (ν : ℂ) :
    chiralCentralChargeComplex ν = ν := by
  rw [chiralCentralChargeComplex]

/-- Definitional expansion of `chiralCentralChargeMajorana`. -/
theorem chiralCentralChargeMajorana_def (ν : ℂ) :
    chiralCentralChargeMajorana ν = ν / 2 := by
  rw [chiralCentralChargeMajorana]

end Papers.arxiv_2211_04510
