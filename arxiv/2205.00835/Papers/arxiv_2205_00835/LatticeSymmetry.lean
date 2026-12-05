module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tohru Koma, "$\pi$ Flux Phase and
   Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields", arXiv:2205.00835
   (v1), https://arxiv.org/abs/2205.00835. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2205_00835.RealReflectionBound
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Lattice Symmetries, Gauge Wrapping, and Trace Maximization

This module formalizes the lattice translation and coordinate-permutation unitary symmetries of
the auxiliary spin-reflection Hamiltonian $\acute{H}^{(\Lambda)}(\tilde{A})$ as well as period
wrapping and compactness maximization of $\mathrm{Tr}\,\exp\bigl(-\beta
\acute{H}^{(\Lambda)}(\tilde{A})\bigr)$ for Section 5 of Tohru Koma, *$\pi$ Flux Phase and
Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields* (`arXiv:2205.00835v1`).

## Main declarations

* `Papers.arxiv_2205_00835.gibbsTrace_conj_unitary`: unitary invariance of `gibbsTrace`.
* `Papers.arxiv_2205_00835.signDiagUnitary`,
  `Papers.arxiv_2205_00835.latticeSymmUnitary`,
  `Papers.arxiv_2205_00835.pushGauge`: site-sign gauge unitaries and mode-permutation unitaries
  acting on `acuteHamiltonian`.
* `Papers.arxiv_2205_00835.shiftAxisZeroEquiv`,
  `Papers.arxiv_2205_00835.swapAxisZeroEquiv`,
  `Papers.arxiv_2205_00835.gibbsTrace_acuteHamiltonian_iterate_shiftAxisZero`,
  `Papers.arxiv_2205_00835.gibbsTrace_acuteHamiltonian_pushGauge_swapAxisZero`: invariance of
  $\mathrm{Tr}\,\exp\bigl(-\beta \acute{H}^{(\Lambda)}(\tilde{A})\bigr)$ under axis-$0$ shifts
  and axis exchanges $0 \leftrightarrow j$.
* `Papers.arxiv_2205_00835.wrapGauge`,
  `Papers.arxiv_2205_00835.IsBoundedNNGauge`,
  `Papers.arxiv_2205_00835.exists_gaugeField_maximizes_acute_gibbsTrace`: $2\pi$-period
  wrapping of bond phases and compactness existence of a maximizer.

## Source correspondence

* `main.tex` (`arXiv:2205.00835v1`), Section 5, lines 861–867.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_00835

open scoped Matrix
open Complex

/-! ### Unitary invariance of Gibbs traces and $\mathbb{Z}/2\mathbb{Z}$ site-sign unitaries -/

/-- Unitary conjugation invariance of the Hermitian Gibbs trace `gibbsTrace`. -/
theorem gibbsTrace_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U H : Matrix n n ℂ} (hU₁ : U * Uᴴ = 1) (hU₂ : Uᴴ * U = 1) (β : ℝ) :
    gibbsTrace β (U * H * Uᴴ) = gibbsTrace β H := by
  let u : (Matrix n n ℂ)ˣ := ⟨Uᴴ, U, hU₂, hU₁⟩
  have hsmul :
      (-β : ℝ) • (U * H * Uᴴ) =
        (↑u⁻¹ : Matrix n n ℂ) * ((-β : ℝ) • H) * (u : Matrix n n ℂ) := by
    change (-β : ℝ) • (U * H * Uᴴ) = U * ((-β : ℝ) • H) * Uᴴ
    rw [mul_smul_comm, smul_mul_assoc]
  rw [gibbsTrace_def, gibbsTrace_def, hsmul, Matrix.exp_units_conj',
    show (↑u⁻¹ : Matrix n n ℂ) * NormedSpace.exp ((-β : ℝ) • H) * (u : Matrix n n ℂ) =
      U * NormedSpace.exp ((-β : ℝ) • H) * Uᴴ from rfl,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU₂, Matrix.one_mul]

/-- Diagonal Fock-space unitary multiplying each occupied mode $(x, \sigma)$ by $(-1)^{\varphi(x)}$
for an integer-valued site function $\varphi : \Lambda \to \mathbb{Z}$. -/
noncomputable def signDiagUnitary (L d : ℕ) (φ : Site L d → ℤ) : FockOp L d :=
  Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, ((-1 : ℂ) ^ φ m.1))

theorem signDiagUnitary_def (L d : ℕ) (φ : Site L d → ℤ) :
    signDiagUnitary L d φ =
      Matrix.diagonal (fun s : FockState L d ↦ ∏ m ∈ s, ((-1 : ℂ) ^ φ m.1)) := by rfl

private theorem neg_one_zpow_mul_self (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num

@[simp]
theorem conjTranspose_signDiagUnitary (L d : ℕ) (φ : Site L d → ℤ) :
    (signDiagUnitary L d φ)ᴴ = signDiagUnitary L d φ := by
  rw [signDiagUnitary_def, Matrix.diagonal_conjTranspose]
  congr 1; ext s; simp [Pi.star_apply, star_prod, star_zpow₀]

@[simp]
theorem signDiagUnitary_mul_self (L d : ℕ) [NeZero L] (φ : Site L d → ℤ) :
    signDiagUnitary L d φ * signDiagUnitary L d φ = 1 := by
  rw [signDiagUnitary_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext s; rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun m _ ↦ neg_one_zpow_mul_self (φ m.1)

theorem signDiagUnitary_mul_conjTranspose (L d : ℕ) [NeZero L] (φ : Site L d → ℤ) :
    signDiagUnitary L d φ * (signDiagUnitary L d φ)ᴴ = 1 := by
  rw [conjTranspose_signDiagUnitary, signDiagUnitary_mul_self]

theorem conjTranspose_mul_signDiagUnitary (L d : ℕ) [NeZero L] (φ : Site L d → ℤ) :
    (signDiagUnitary L d φ)ᴴ * signDiagUnitary L d φ = 1 := by
  rw [conjTranspose_signDiagUnitary, signDiagUnitary_mul_self]

private theorem annihilateOp_entry_support {L d : ℕ} [NeZero L] (x : Site L d)
    (σ : Spin) {s t : FockState L d} (h : annihilateOp L d x σ s t ≠ 0) :
    (x, σ) ∉ s ∧ t = insert (x, σ) s := by
  classical
  have hns : (numberOp L d x σ * annihilateOp L d x σ) s t = 0 := by
    rw [numberOp_mul_annihilateOp_self, Matrix.zero_apply]
  have hnt : (annihilateOp L d x σ * numberOp L d x σ) s t = annihilateOp L d x σ s t := by
    rw [annihilateOp_mul_numberOp_self]
  rw [numberOp_eq_diagonal, Matrix.diagonal_mul] at hns
  rw [numberOp_eq_diagonal, Matrix.mul_diagonal] at hnt
  have hxs : (x, σ) ∉ s := fun hm ↦ by rw [ite_eq_left hm, one_mul] at hns; exact h hns
  have hxt : (x, σ) ∈ t := by
    by_contra hn; rw [ite_eq_right hn, mul_zero] at hnt; exact h hnt.symm
  refine ⟨hxs, ?_⟩; ext m; rw [Finset.mem_insert]
  by_cases hm : m = (x, σ)
  · subst hm; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hxt⟩
  · have hc := congrFun (congrFun (commute_numberOp_annihilateOp_of_ne L d hm).eq s) t
    rw [numberOp_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at hc
    by_cases hms : m ∈ s <;> by_cases hmt : m ∈ t <;> simp_all

theorem conj_signDiagUnitary_annihilateOp (L d : ℕ) [NeZero L] (φ : Site L d → ℤ)
    (x : Site L d) (σ : Spin) :
    signDiagUnitary L d φ * annihilateOp L d x σ * (signDiagUnitary L d φ)ᴴ =
      ((-1 : ℂ) ^ φ x) • annihilateOp L d x σ := by
  rw [conjTranspose_signDiagUnitary, signDiagUnitary_def]
  ext s t
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h0 : annihilateOp L d x σ s t = 0
  · simp [h0]
  · obtain ⟨hxs, rfl⟩ := annihilateOp_entry_support x σ h0
    rw [Finset.prod_insert hxs]
    have hprod :
        (∏ m ∈ s, (-1 : ℂ) ^ φ m.1) * (∏ m ∈ s, (-1 : ℂ) ^ φ m.1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun m _ ↦ neg_one_zpow_mul_self (φ m.1)
    linear_combination ((-1 : ℂ) ^ φ x * annihilateOp L d x σ s (insert (x, σ) s)) * hprod

theorem conj_signDiagUnitary_createOp (L d : ℕ) [NeZero L] (φ : Site L d → ℤ)
    (x : Site L d) (σ : Spin) :
    signDiagUnitary L d φ * createOp L d x σ * (signDiagUnitary L d φ)ᴴ =
      ((-1 : ℂ) ^ φ x) • createOp L d x σ := by
  have h := congrArg Matrix.conjTranspose (conj_signDiagUnitary_annihilateOp L d φ x σ)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    conjTranspose_annihilateOp, Matrix.conjTranspose_smul, star_zpow₀, star_neg, star_one,
    ← Matrix.mul_assoc] using h

theorem conj_signDiagUnitary_createOp_mul_annihilateOp (L d : ℕ) [NeZero L] (φ : Site L d → ℤ)
    (x y : Site L d) (σ : Spin) :
    signDiagUnitary L d φ * (createOp L d x σ * annihilateOp L d y σ) *
        (signDiagUnitary L d φ)ᴴ =
      ((-1 : ℂ) ^ (φ x + φ y)) • (createOp L d x σ * annihilateOp L d y σ) := by
  have hmid :
      signDiagUnitary L d φ * (createOp L d x σ * annihilateOp L d y σ) *
          (signDiagUnitary L d φ)ᴴ =
        (signDiagUnitary L d φ * createOp L d x σ * (signDiagUnitary L d φ)ᴴ) *
          (signDiagUnitary L d φ * annihilateOp L d y σ * (signDiagUnitary L d φ)ᴴ) := by
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc, conjTranspose_mul_signDiagUnitary, Matrix.one_mul]
  rw [hmid, conj_signDiagUnitary_createOp, conj_signDiagUnitary_annihilateOp, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, zpow_add₀ (by norm_num)]

theorem conj_signDiagUnitary_cooperPairOp (L d : ℕ) [NeZero L] (φ : Site L d → ℤ)
    (x : Site L d) :
    signDiagUnitary L d φ * cooperPairOp L d x * (signDiagUnitary L d φ)ᴴ = cooperPairOp L d x := by
  have hmid :
      signDiagUnitary L d φ * cooperPairOp L d x * (signDiagUnitary L d φ)ᴴ =
        (signDiagUnitary L d φ * annihilateOp L d x .down * (signDiagUnitary L d φ)ᴴ) *
          (signDiagUnitary L d φ * annihilateOp L d x .up * (signDiagUnitary L d φ)ᴴ) := by
    rw [cooperPairOp_def]
    simp only [Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_assoc, conjTranspose_mul_signDiagUnitary, Matrix.one_mul]
  rw [hmid, conj_signDiagUnitary_annihilateOp, conj_signDiagUnitary_annihilateOp, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, neg_one_zpow_mul_self, one_smul, ← cooperPairOp_def]

theorem conj_signDiagUnitary_intBondOp_zero (L d : ℕ) [NeZero L] (φ : Site L d → ℤ)
    (b : Sym2 (Site L d)) :
    signDiagUnitary L d φ * intBondOp (0 : GaugeField L d) b * (signDiagUnitary L d φ)ᴴ =
      intBondOp (0 : GaugeField L d) b := by
  refine Sym2.ind (fun x y ↦ ?_) b
  have hconj : ∀ z : Site L d,
      signDiagUnitary L d φ * (cooperPairOp L d z)ᴴ * (signDiagUnitary L d φ)ᴴ =
        (cooperPairOp L d z)ᴴ := fun z ↦ by
    have h := congrArg Matrix.conjTranspose (conj_signDiagUnitary_cooperPairOp L d φ z)
    simpa [Matrix.mul_assoc] using h
  have hpair : ∀ u v : Site L d,
      signDiagUnitary L d φ * ((cooperPairOp L d u)ᴴ * cooperPairOp L d v) *
          (signDiagUnitary L d φ)ᴴ =
        (cooperPairOp L d u)ᴴ * cooperPairOp L d v := fun u v ↦ by
    calc
      signDiagUnitary L d φ * ((cooperPairOp L d u)ᴴ * cooperPairOp L d v) *
          (signDiagUnitary L d φ)ᴴ =
        (signDiagUnitary L d φ * (cooperPairOp L d u)ᴴ * (signDiagUnitary L d φ)ᴴ) *
          (signDiagUnitary L d φ * cooperPairOp L d v * (signDiagUnitary L d φ)ᴴ) := by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc, conjTranspose_mul_signDiagUnitary, Matrix.one_mul]
      _ = (cooperPairOp L d u)ᴴ * cooperPairOp L d v := by
        rw [hconj u, conj_signDiagUnitary_cooperPairOp]
  rw [intBondOp_mk, GaugeField.zero_apply, Complex.ofReal_zero, mul_zero, mul_zero,
    Complex.exp_zero]
  simp only [one_smul, Matrix.mul_add, Matrix.add_mul, hpair x y, hpair y x]

/-! ### General lattice-symmetry unitary conjugation on `acuteHamiltonian` -/

/-- Lift a lattice site bijection $\pi : \Lambda \simeq \Lambda$ to single-particle modes
$\Lambda \times \{\uparrow, \downarrow\}$. -/
def sitePermMode (L d : ℕ) (π : Site L d ≃ Site L d) : Mode L d ≃ Mode L d :=
  Equiv.prodCongr π (Equiv.refl Spin)

@[simp]
theorem sitePermMode_apply (L d : ℕ) (π : Site L d ≃ Site L d) (x : Site L d) (σ : Spin) :
    sitePermMode L d π (x, σ) = (π x, σ) := by rfl

/-- Pushforward of a classical gauge field $\tilde{A}$ along a site bijection $\pi$, defined by
$(\pi_* \tilde{A})_{u,v} := \tilde{A}_{\pi^{-1}(u), \pi^{-1}(v)}$. -/
def pushGauge {L d : ℕ} (π : Site L d ≃ Site L d) (A : GaugeField L d) : GaugeField L d where
  toFun u v := A (π.symm u) (π.symm v)
  map_swap' u v := A.map_swap (π.symm u) (π.symm v)

@[simp]
theorem pushGauge_apply {L d : ℕ} (π : Site L d ≃ Site L d) (A : GaugeField L d)
    (u v : Site L d) : pushGauge π A u v = A (π.symm u) (π.symm v) := by rfl

@[simp]
theorem pushGauge_neg {L d : ℕ} (π : Site L d ≃ Site L d) (A : GaugeField L d) :
    pushGauge π (-A) = -pushGauge π A := by ext u v; simp

@[simp]
theorem pushGauge_zero {L d : ℕ} (π : Site L d ≃ Site L d) :
    pushGauge π (0 : GaugeField L d) = 0 := by ext u v; simp

/-- Combined lattice-symmetry unitary $U_{\pi,\varphi} := U_{\mathrm{perm}}(\pi) D_\varphi$ on
$\mathcal{F}(\Lambda)$. -/
noncomputable def latticeSymmUnitary (L d : ℕ) [NeZero L]
    (π : Site L d ≃ Site L d) (φ : Site L d → ℤ) : FockOp L d :=
  modePermUnitary L d (sitePermMode L d π) * signDiagUnitary L d φ

theorem latticeSymmUnitary_def (L d : ℕ) [NeZero L]
    (π : Site L d ≃ Site L d) (φ : Site L d → ℤ) :
    latticeSymmUnitary L d π φ =
      modePermUnitary L d (sitePermMode L d π) * signDiagUnitary L d φ := by rfl

@[simp]
theorem latticeSymmUnitary_mul_conjTranspose (L d : ℕ) [NeZero L]
    (π : Site L d ≃ Site L d) (φ : Site L d → ℤ) :
    latticeSymmUnitary L d π φ * (latticeSymmUnitary L d π φ)ᴴ = 1 := by
  rw [latticeSymmUnitary_def, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (signDiagUnitary L d φ), signDiagUnitary_mul_conjTranspose,
    Matrix.one_mul, modePermUnitary_mul_conjTranspose]

@[simp]
theorem conjTranspose_mul_latticeSymmUnitary (L d : ℕ) [NeZero L]
    (π : Site L d ≃ Site L d) (φ : Site L d → ℤ) :
    (latticeSymmUnitary L d π φ)ᴴ * latticeSymmUnitary L d π φ = 1 := by
  rw [latticeSymmUnitary_def, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (modePermUnitary L d (sitePermMode L d π))ᴴ,
    conjTranspose_mul_modePermUnitary, Matrix.one_mul, conjTranspose_mul_signDiagUnitary]

private theorem conj_modePermUnitary_site_mul {L d : ℕ} [NeZero L] (π : Site L d ≃ Site L d)
    (X Y : FockOp L d) :
    modePermUnitary L d (sitePermMode L d π) * (X * Y) *
        (modePermUnitary L d (sitePermMode L d π))ᴴ =
      (modePermUnitary L d (sitePermMode L d π) * X *
          (modePermUnitary L d (sitePermMode L d π))ᴴ) *
        (modePermUnitary L d (sitePermMode L d π) * Y *
          (modePermUnitary L d (sitePermMode L d π))ᴴ) := by
  simp only [Matrix.mul_assoc]
  congr 2
  rw [← Matrix.mul_assoc, conjTranspose_mul_modePermUnitary, Matrix.one_mul]

private theorem conj_latticeSymmUnitary_split {L d : ℕ} [NeZero L] (π : Site L d ≃ Site L d)
    (φ : Site L d → ℤ) (X : FockOp L d) :
    latticeSymmUnitary L d π φ * X * (latticeSymmUnitary L d π φ)ᴴ =
      modePermUnitary L d (sitePermMode L d π) *
        (signDiagUnitary L d φ * X * (signDiagUnitary L d φ)ᴴ) *
        (modePermUnitary L d (sitePermMode L d π))ᴴ := by
  rw [latticeSymmUnitary_def, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem conj_latticeSymmUnitary_create_annihilate {L d : ℕ} [NeZero L]
    (π : Site L d ≃ Site L d) (φ : Site L d → ℤ) (x y : Site L d) (σ : Spin) :
    latticeSymmUnitary L d π φ * (createOp L d x σ * annihilateOp L d y σ) *
        (latticeSymmUnitary L d π φ)ᴴ =
      ((-1 : ℂ) ^ (φ x + φ y)) • (createOp L d (π x) σ * annihilateOp L d (π y) σ) := by
  rw [conj_latticeSymmUnitary_split, conj_signDiagUnitary_createOp_mul_annihilateOp,
    Matrix.mul_smul, Matrix.smul_mul, conj_modePermUnitary_site_mul,
    modePermUnitary_conj_createOp, modePermUnitary_conj_annihilateOp, sitePermMode_apply,
    sitePermMode_apply]

private theorem isNearestNeighbor_push_iff {L d : ℕ} (π : Site L d ≃ Site L d)
    (dirPerm : Fin d ≃ Fin d)
    (hstep : ∀ (x : Site L d) (i : Fin d), π (x + unitVec L d i) = π x + unitVec L d (dirPerm i))
    (x y : Site L d) :
    IsNearestNeighbor (π x) (π y) ↔ IsNearestNeighbor x y := by
  constructor
  · intro h
    rw [isNearestNeighbor_iff] at h ⊢
    rcases h with ⟨j, hj | hj⟩
    · refine ⟨dirPerm.symm j, Or.inl (π.injective ?_)⟩
      rw [hstep, Equiv.apply_symm_apply, hj]
    · refine ⟨dirPerm.symm j, Or.inr (π.injective ?_)⟩
      rw [hstep, Equiv.apply_symm_apply, hj]
  · intro h
    rw [isNearestNeighbor_iff] at h ⊢
    rcases h with ⟨i, rfl | rfl⟩
    · exact ⟨dirPerm i, Or.inl (hstep x i)⟩
    · exact ⟨dirPerm i, Or.inr (hstep y i)⟩

/-- Conjugation invariance of `acuteHamiltonian` under a lattice site bijection $\pi$ paired with
a direction permutation `dirPerm` and $\mathbb{Z}/2\mathbb{Z}$ sign gauge $\varphi$ satisfying
the hopping-sign cocycle condition. -/
theorem conj_latticeSymmUnitary_acuteHamiltonian (L d : ℕ) [NeZero L]
    (κ g : ℝ) (π : Site L d ≃ Site L d) (dirPerm : Fin d ≃ Fin d) (φ : Site L d → ℤ)
    (hstep : ∀ (x : Site L d) (i : Fin d), π (x + unitVec L d i) = π x + unitVec L d (dirPerm i))
    (hphase : ∀ (x : Site L d) (i : Fin d),
      (-1 : ℂ) ^ (thetaPhase L d i x + φ x + φ (x + unitVec L d i)) =
        (-1 : ℂ) ^ thetaPhase L d (dirPerm i) (π x))
    (tildeA : GaugeField L d) :
    latticeSymmUnitary L d π φ * acuteHamiltonian L d κ g tildeA *
        (latticeSymmUnitary L d π φ)ᴴ =
      acuteHamiltonian L d κ g (pushGauge π tildeA) := by
  have hspin : ∀ (σ : Spin) (A : GaugeField L d),
      latticeSymmUnitary L d π φ * barHopSpinHamiltonian L d κ σ A *
          (latticeSymmUnitary L d π φ)ᴴ =
        barHopSpinHamiltonian L d κ σ (pushGauge π A) := fun σ A ↦ by
    rw [barHopSpinHamiltonian_def, barHopSpinHamiltonian_def, Matrix.mul_sum, Matrix.sum_mul]
    rw [← dirPerm.sum_comp (fun i ↦ barHopSpinStep L d κ σ i (pushGauge π A))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [barHopSpinStep_def, barHopSpinStep_def, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    conv_rhs => rw [← π.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      conj_latticeSymmUnitary_create_annihilate, conj_latticeSymmUnitary_create_annihilate,
      add_comm (φ (x + unitVec L d i)) (φ x)]
    simp_rw [smul_comm _ ((-1 : ℂ) ^ (φ x + φ (x + unitVec L d i)))]
    have hA_eq :
        (pushGauge π A).toFun (π x) (π x + unitVec L d (dirPerm i)) =
          A.toFun x (x + unitVec L d i) := by
      rw [pushGauge_apply, π.symm_apply_apply, ← hstep x i, π.symm_apply_apply]
    rw [← smul_sub, smul_smul, ← zpow_add₀ (by norm_num), ← add_assoc, hphase x i, hstep x i,
      hA_eq]
  have hint :
      latticeSymmUnitary L d π φ * barIntHamiltonian L d g 0 *
          (latticeSymmUnitary L d π φ)ᴴ =
        barIntHamiltonian L d g 0 := by
    rw [conj_latticeSymmUnitary_split, barIntHamiltonian_def, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul]
    simp_rw [conj_signDiagUnitary_intBondOp_zero]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1
    refine Finset.sum_nbij (fun b ↦ Sym2.map π b) (fun b hb ↦ ?_) (fun b₁ _ b₂ _ h ↦ ?_)
      (fun b hb ↦ ?_) (fun b _ ↦ ?_)
    · rw [mem_nearestNeighborBonds_iff] at hb ⊢
      refine Sym2.ind (fun x y hxy ↦ ?_) b hb
      rw [isNearestNeighborBond_mk] at hxy
      rw [Sym2.map_mk, isNearestNeighborBond_mk]
      exact (isNearestNeighbor_push_iff π dirPerm hstep x y).mpr hxy
    · exact Sym2.map.injective π.injective h
    · refine ⟨Sym2.map π.symm b, ?_, ?_⟩
      · simp only [Finset.mem_coe, mem_nearestNeighborBonds_iff] at hb ⊢
        refine Sym2.ind (fun x y hxy ↦ ?_) b hb
        rw [isNearestNeighborBond_mk] at hxy
        rw [Sym2.map_mk, isNearestNeighborBond_mk]
        refine (isNearestNeighbor_push_iff π dirPerm hstep _ _).mp ?_
        simpa [π.apply_symm_apply] using hxy
      · simp [Sym2.map_map]
    · refine Sym2.ind (fun x y ↦ ?_) b
      have hconj : ∀ z : Site L d,
          modePermUnitary L d (sitePermMode L d π) * (cooperPairOp L d z)ᴴ *
              (modePermUnitary L d (sitePermMode L d π))ᴴ =
            (cooperPairOp L d (π z))ᴴ := fun z ↦ by
        rw [conjTranspose_cooperPairOp, conjTranspose_cooperPairOp, conj_modePermUnitary_site_mul,
          modePermUnitary_conj_createOp, modePermUnitary_conj_createOp, sitePermMode_apply,
          sitePermMode_apply]
      have hcoop : ∀ z : Site L d,
          modePermUnitary L d (sitePermMode L d π) * cooperPairOp L d z *
              (modePermUnitary L d (sitePermMode L d π))ᴴ =
            cooperPairOp L d (π z) := fun z ↦ by
        rw [cooperPairOp_def, cooperPairOp_def, conj_modePermUnitary_site_mul,
          modePermUnitary_conj_annihilateOp, modePermUnitary_conj_annihilateOp, sitePermMode_apply,
          sitePermMode_apply]
      simp only [intBondOp_mk, GaugeField.zero_apply, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_smul, Matrix.mul_add, Matrix.add_mul,
        conj_modePermUnitary_site_mul, hconj x, hcoop y, hconj y, hcoop x, Sym2.map_mk]
  rw [acuteHamiltonian_def, acuteHamiltonian_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_add, Matrix.add_mul, hspin .up tildeA, hspin .down (-tildeA), hint, pushGauge_neg]

/-- Invariance of $\mathrm{Tr}\,\exp\bigl(-\beta \acute{H}^{(\Lambda)}(\tilde{A})\bigr)$ under any
lattice-symmetry cocycle $(\pi, \mathrm{dirPerm}, \varphi)$. -/
theorem gibbsTrace_acuteHamiltonian_pushGauge (L d : ℕ) [NeZero L]
    (κ g β : ℝ) (π : Site L d ≃ Site L d) (dirPerm : Fin d ≃ Fin d) (φ : Site L d → ℤ)
    (hstep : ∀ (x : Site L d) (i : Fin d), π (x + unitVec L d i) = π x + unitVec L d (dirPerm i))
    (hphase : ∀ (x : Site L d) (i : Fin d),
      (-1 : ℂ) ^ (thetaPhase L d i x + φ x + φ (x + unitVec L d i)) =
        (-1 : ℂ) ^ thetaPhase L d (dirPerm i) (π x))
    (tildeA : GaugeField L d) :
    gibbsTrace β (acuteHamiltonian L d κ g (pushGauge π tildeA)) =
      gibbsTrace β (acuteHamiltonian L d κ g tildeA) := by
  rw [← conj_latticeSymmUnitary_acuteHamiltonian L d κ g π dirPerm φ hstep hphase tildeA]
  exact gibbsTrace_conj_unitary (latticeSymmUnitary_mul_conjTranspose L d π φ)
    (conjTranspose_mul_latticeSymmUnitary L d π φ) β

/-! ### Axis-0 translation invariance and coordinate-exchange invariance -/

/-- Lattice translation by one unit step $+e_0$ along coordinate axis $0$. -/
def shiftAxisZeroEquiv (L d : ℕ) [NeZero d] : Site L d ≃ Site L d where
  toFun x := x + unitVec L d 0
  invFun x := x - unitVec L d 0
  left_inv x := add_sub_cancel_right x (unitVec L d 0)
  right_inv x := sub_add_cancel x (unitVec L d 0)

@[simp]
theorem shiftAxisZeroEquiv_apply (L d : ℕ) [NeZero d] (x : Site L d) :
    shiftAxisZeroEquiv L d x = x + unitVec L d 0 := by rfl

@[simp]
theorem shiftAxisZeroEquiv_symm_apply (L d : ℕ) [NeZero d] (x : Site L d) :
    (shiftAxisZeroEquiv L d).symm x = x - unitVec L d 0 := by rfl

theorem shiftAxisZeroEquiv_iterate_apply (L d : ℕ) [NeZero d] (n : ℕ) (x : Site L d) :
    (shiftAxisZeroEquiv L d)^[n] x = x + n • unitVec L d 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, shiftAxisZeroEquiv_apply, succ_nsmul, add_assoc,
      add_comm (n • unitVec L d 0) (unitVec L d 0)]

/-- $\mathbb{Z}/2\mathbb{Z}$ site sign function compensating the boundary sign change of
$\theta_i(x)$ under unit translation along axis $0$. -/
def shiftAxisZeroPhase (L d : ℕ) [NeZero d] (x : Site L d) : ℤ :=
  (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k), zmodCoord L (x k)) +
    thetaPhase L d 0 x

private theorem neg_one_zpow_eq_iff_dvd {R : Type*} [Field R] (h2 : (2 : R) ≠ 0) (a b : ℤ) :
    (-1 : R) ^ a = (-1 : R) ^ b ↔ (2 : ℤ) ∣ b - a := by
  have hneg1 : (-1 : R) ≠ 0 := by norm_num
  have hsq : (-1 : R) ^ (2 : ℤ) = 1 := by norm_num
  constructor
  · intro h
    have hpow : (-1 : R) ^ (b - a) = 1 := by
      rw [zpow_sub₀ hneg1, h, div_self (zpow_ne_zero _ hneg1)]
    by_contra hnd
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp (fun hev ↦ hnd (even_iff_two_dvd.mp hev))
    rw [hk, zpow_add₀ hneg1, zpow_mul, hsq, one_zpow, one_mul, zpow_one] at hpow
    exact h2 (by linear_combination -hpow)
  · rintro ⟨k, hk⟩
    rw [show b = a + 2 * k by linarith, zpow_add₀ hneg1, zpow_mul, hsq, one_zpow, mul_one]

private theorem zmodCoord_one {L : ℕ} [NeZero L] : zmodCoord L (1 : ZMod (2 * L)) = 1 := by
  have hL : 1 ≤ (L : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  simpa using zmodCoord_intCast_of_mem_Icc L (m := 1) ⟨by linarith, hL⟩

private theorem dvd_zmodCoord_add_one_sub_sub_one {L : ℕ} [NeZero L] (z : ZMod (2 * L)) :
    (2 : ℤ) ∣ (zmodCoord L (z + 1) - zmodCoord L z) - 1 := by
  obtain ⟨k, hk⟩ := dvd_zmodCoord_add_sub L z 1
  rw [zmodCoord_one] at hk
  exact ⟨k, by linarith⟩

theorem shiftAxisZeroPhase_cocycle (L d : ℕ) [NeZero L] [NeZero d]
    (x : Site L d) (i : Fin d) :
    (-1 : ℂ) ^ (thetaPhase L d i x + shiftAxisZeroPhase L d x +
        shiftAxisZeroPhase L d (x + unitVec L d i)) =
      (-1 : ℂ) ^ thetaPhase L d i (shiftAxisZeroEquiv L d x) := by
  rw [neg_one_zpow_eq_iff_dvd two_ne_zero]
  by_cases hi : i = 0
  · subst hi
    have hsum :
        ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k),
            zmodCoord L ((x + unitVec L d 0) k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k), zmodCoord L (x k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [unitVec_apply, (Finset.mem_filter.mp hk).2.ne']
    rw [shiftAxisZeroPhase, shiftAxisZeroPhase, hsum, shiftAxisZeroEquiv_apply]
    refine ⟨-(∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k), zmodCoord L (x k)) -
      thetaPhase L d 0 x, ?_⟩
    ring
  · have hi_pos : (0 : Fin d) < i := Fin.pos_iff_ne_zero.mpr hi
    have h0_mem : (0 : Fin d) ∈ Finset.univ.filter (· < i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hi_pos⟩
    have hi_mem : i ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_pos⟩
    have hθ_shift :
        thetaPhase L d i (x + unitVec L d 0) - thetaPhase L d i x =
          zmodCoord L (x 0 + 1) - zmodCoord L (x 0) := by
      have h0eq : (x + unitVec L d 0) 0 = x 0 + 1 := by simp [unitVec_apply]
      have hieq : (x + unitVec L d 0) i = x i := by simp [unitVec_apply, hi]
      have herase :
          ∑ k ∈ (Finset.univ.filter (· < i)).erase 0, zmodCoord L ((x + unitVec L d 0) k) =
            ∑ k ∈ (Finset.univ.filter (· < i)).erase 0, zmodCoord L (x k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [unitVec_apply, Finset.ne_of_mem_erase hk]
      rw [thetaPhase_def, thetaPhase_def, hieq, ← Finset.add_sum_erase _ _ h0_mem,
        ← Finset.add_sum_erase _ _ h0_mem, herase, h0eq]
      ring
    have hθ0_inv : thetaPhase L d 0 (x + unitVec L d i) = thetaPhase L d 0 x := by
      have htz : ∀ y : Site L d, thetaPhase L d 0 y =
          if zmodCoord L (y 0) = (L : ℤ) then 1 else 0 :=
        fun y ↦ thetaPhase_zero (Nat.pos_of_ne_zero (NeZero.ne d)) y
      have hx0 : (x + unitVec L d i) 0 = x 0 := by simp [unitVec_apply, Ne.symm hi]
      rw [htz, htz, hx0]
    have hsum_step :
        (∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k),
            zmodCoord L ((x + unitVec L d i) k)) -
          ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k), zmodCoord L (x k) =
          zmodCoord L (x i + 1) - zmodCoord L (x i) := by
      have hieq : (x + unitVec L d i) i = x i + 1 := by simp [unitVec_apply]
      have herase :
          ∑ k ∈ (Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k)).erase i,
              zmodCoord L ((x + unitVec L d i) k) =
            ∑ k ∈ (Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k)).erase i,
              zmodCoord L (x k) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [unitVec_apply, Finset.ne_of_mem_erase hk]
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hi_mem, herase, hieq]
      ring
    obtain ⟨k₁, hk₁⟩ := dvd_zmodCoord_add_one_sub_sub_one (L := L) (x 0)
    obtain ⟨k₂, hk₂⟩ := dvd_zmodCoord_add_one_sub_sub_one (L := L) (x i)
    rw [shiftAxisZeroPhase, shiftAxisZeroPhase, hθ0_inv, shiftAxisZeroEquiv_apply]
    have hrearr :
        thetaPhase L d i (x + unitVec L d 0) -
            (thetaPhase L d i x +
              ((∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k), zmodCoord L (x k)) +
                thetaPhase L d 0 x) +
              ((∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k),
                zmodCoord L ((x + unitVec L d i) k)) + thetaPhase L d 0 x)) =
          (thetaPhase L d i (x + unitVec L d 0) - thetaPhase L d i x) -
            ((∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k),
              zmodCoord L ((x + unitVec L d i) k)) -
              ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k), zmodCoord L (x k)) -
            2 * ((∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k),
              zmodCoord L (x k)) + thetaPhase L d 0 x) := by ring
    rw [hrearr, hθ_shift, hsum_step]
    refine ⟨k₁ - k₂ - ((∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k),
      zmodCoord L (x k)) + thetaPhase L d 0 x), ?_⟩
    linarith

/-- Translation invariance of `gibbsTrace` of `acuteHamiltonian` along coordinate axis $0$. -/
theorem gibbsTrace_acuteHamiltonian_pushGauge_shiftAxisZero (L d : ℕ) [NeZero L] [NeZero d]
    (κ g β : ℝ) (tildeA : GaugeField L d) :
    gibbsTrace β (acuteHamiltonian L d κ g (pushGauge (shiftAxisZeroEquiv L d) tildeA)) =
      gibbsTrace β (acuteHamiltonian L d κ g tildeA) :=
  gibbsTrace_acuteHamiltonian_pushGauge L d κ g β (shiftAxisZeroEquiv L d) (Equiv.refl (Fin d))
    (shiftAxisZeroPhase L d)
    (fun x i ↦ by
      simp only [shiftAxisZeroEquiv_apply, Equiv.refl_apply]
      exact add_right_comm _ _ _)
    (fun x i ↦ by simpa using shiftAxisZeroPhase_cocycle L d x i) tildeA

/-- Iterated translation invariance of `gibbsTrace` of `acuteHamiltonian` along axis $0$. -/
theorem gibbsTrace_acuteHamiltonian_iterate_shiftAxisZero (L d : ℕ) [NeZero L] [NeZero d]
    (κ g β : ℝ) (n : ℕ) (tildeA : GaugeField L d) :
    gibbsTrace β (acuteHamiltonian L d κ g ((pushGauge (shiftAxisZeroEquiv L d))^[n] tildeA)) =
      gibbsTrace β (acuteHamiltonian L d κ g tildeA) := by
  induction n generalizing tildeA with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', gibbsTrace_acuteHamiltonian_pushGauge_shiftAxisZero, ih]

/-- Coordinate transposition equivalence $\Lambda \simeq \Lambda$ exchanging axis $0$ and axis
$j$. -/
def swapAxisZeroEquiv (L d : ℕ) [NeZero d] (j : Fin d) : Site L d ≃ Site L d where
  toFun x := x ∘ Equiv.swap 0 j
  invFun x := x ∘ Equiv.swap 0 j
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp

@[simp]
theorem swapAxisZeroEquiv_apply (L d : ℕ) [NeZero d] (j : Fin d) (x : Site L d) (k : Fin d) :
    swapAxisZeroEquiv L d j x k = x (Equiv.swap 0 j k) := by rfl

@[simp]
theorem swapAxisZeroEquiv_symm (L d : ℕ) [NeZero d] (j : Fin d) :
    (swapAxisZeroEquiv L d j).symm = swapAxisZeroEquiv L d j := by rfl

@[simp]
theorem swapAxisZeroEquiv_involutive (L d : ℕ) [NeZero d] (j : Fin d) (x : Site L d) :
    swapAxisZeroEquiv L d j (swapAxisZeroEquiv L d j x) = x := by
  ext k; simp [swapAxisZeroEquiv_apply]

theorem swapAxisZeroEquiv_add_unitVec (L d : ℕ) [NeZero d] (j : Fin d)
    (x : Site L d) (i : Fin d) :
    swapAxisZeroEquiv L d j (x + unitVec L d i) =
      swapAxisZeroEquiv L d j x + unitVec L d (Equiv.swap 0 j i) := by
  ext k; simp only [swapAxisZeroEquiv_apply, Pi.add_apply, unitVec_apply, Equiv.swap_apply_eq_iff]

/-- Quadratic $\mathbb{Z}/2\mathbb{Z}$ site sign function compensating the boundary sign change of
$\theta_i(x)$ under exchanging axis $0$ with axis $j$. -/
def swapAxisZeroPhase (L d : ℕ) [NeZero d] (j : Fin d) (x : Site L d) : ℤ :=
  if j = 0 then 0
  else zmodCoord L (x 0) * zmodCoord L (x j) + (zmodCoord L (x 0) + zmodCoord L (x j)) *
    ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k ∧ k < j), zmodCoord L (x k)

private theorem thetaPhase_swapAxisZero_sub (L d : ℕ) [NeZero d] {j : Fin d} (hj : 0 < j)
    (x : Site L d) (i : Fin d) :
    let c : Fin d → ℤ := fun k ↦ zmodCoord L (x k)
    let M : ℤ := ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k ∧ k < j), c k
    thetaPhase L d (Equiv.swap 0 j i) (swapAxisZeroEquiv L d j x) - thetaPhase L d i x =
      if i = 0 then c j + M
      else if i = j then -(c 0 + M)
      else if i < j then c j - c 0
      else 0 := by
  intro c M
  let b : Fin d → ℤ := fun k ↦ if zmodCoord L (x k) = (L : ℤ) then 1 else 0
  have hb : ∀ k : Fin d,
      (if zmodCoord L (swapAxisZeroEquiv L d j x (Equiv.swap 0 j k)) = (L : ℤ)
        then (1 : ℤ) else 0) = b k := fun k ↦ by simp [b]
  have hsum_mid : ∀ m : Fin d, (0 : Fin d) < m → m ≤ j →
      ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k < m),
        zmodCoord L (swapAxisZeroEquiv L d j x k) =
      c j + ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k ∧ k < m), c k := by
    intro m hm hmj
    have h0 : (0 : Fin d) ∈ Finset.univ.filter (fun k : Fin d ↦ k < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hm⟩
    have hfilt : (Finset.univ.filter fun k : Fin d ↦ k < m).erase 0 =
        Finset.univ.filter fun k : Fin d ↦ (0 : Fin d) < k ∧ k < m := by
      ext k; simp [Fin.pos_iff_ne_zero, and_comm]
    rw [← Finset.add_sum_erase _ _ h0, swapAxisZeroEquiv_apply, Equiv.swap_apply_left]
    congr 1
    rw [hfilt]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases Finset.mem_filter.mp hk with ⟨_, hk0, hkm⟩
    have hkj : k ≠ j := ne_of_lt (lt_of_lt_of_le hkm hmj)
    rw [swapAxisZeroEquiv_apply, Equiv.swap_apply_of_ne_of_ne hk0.ne' hkj]
  have hsum_orig : ∀ m : Fin d, (0 : Fin d) < m →
      ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k < m), zmodCoord L (x k) =
        c 0 + ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k ∧ k < m), c k := by
    intro m hm
    have h0 : (0 : Fin d) ∈ Finset.univ.filter (fun k : Fin d ↦ k < m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hm⟩
    have hfilt : (Finset.univ.filter fun k : Fin d ↦ k < m).erase 0 =
        Finset.univ.filter fun k : Fin d ↦ (0 : Fin d) < k ∧ k < m := by
      ext k; simp [Fin.pos_iff_ne_zero, and_comm]
    rw [← Finset.add_sum_erase _ _ h0, hfilt]
  have htz : ∀ y : Site L d, thetaPhase L d 0 y =
      if zmodCoord L (y 0) = (L : ℤ) then 1 else 0 :=
    fun y ↦ thetaPhase_zero (Nat.pos_of_ne_zero (NeZero.ne d)) y
  by_cases hi0 : i = 0
  · subst hi0
    rw [ite_eq_left rfl, thetaPhase_def, hb 0, Equiv.swap_apply_left, hsum_mid j hj le_rfl, htz]
    dsimp only [b, M]; ring
  · rw [ite_eq_right hi0]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, Equiv.swap_apply_right, htz, thetaPhase_def, hsum_orig i hj]
      simp only [swapAxisZeroEquiv_apply, Equiv.swap_apply_left]
      ring
    · rw [ite_eq_right hij, thetaPhase_def, thetaPhase_def, hb i,
        Equiv.swap_apply_of_ne_of_ne hi0 hij]
      rcases lt_trichotomy i j with hlt | heq | hgt
      · rw [ite_eq_left hlt, hsum_mid i (Fin.pos_iff_ne_zero.mpr hi0) hlt.le,
          hsum_orig i (Fin.pos_iff_ne_zero.mpr hi0)]
        ring
      · exact absurd heq hij
      · rw [ite_eq_right hgt.not_gt]
        have hperm :
            ∑ k ∈ Finset.univ.filter (· < i), zmodCoord L (swapAxisZeroEquiv L d j x k) =
              ∑ k ∈ Finset.univ.filter (· < i), zmodCoord L (x k) := by
          refine Finset.sum_nbij (Equiv.swap 0 j) (fun k hk ↦ ?_)
            (fun _ _ _ _ h ↦ (Equiv.swap 0 j).injective h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            by_cases hk0 : k = 0
            · subst hk0; simpa using hgt
            · by_cases hkj : k = j
              · subst hkj; simp [Fin.pos_iff_ne_zero.mpr hi0]
              · rwa [Equiv.swap_apply_of_ne_of_ne hk0 hkj]
          · refine ⟨Equiv.swap 0 j k, ?_, by simp⟩
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            by_cases hk0 : k = 0
            · subst hk0; simpa using hgt
            · by_cases hkj : k = j
              · subst hkj; simp [Fin.pos_iff_ne_zero.mpr hi0]
              · rwa [Equiv.swap_apply_of_ne_of_ne hk0 hkj]
        rw [hperm]; dsimp only [b]; ring

private theorem dvd_swapPhase_step (L d : ℕ) [NeZero L] [NeZero d] {j : Fin d} (hj : 0 < j)
    (x : Site L d) (i : Fin d) :
    (2 : ℤ) ∣
      (thetaPhase L d (Equiv.swap 0 j i) (swapAxisZeroEquiv L d j x) - thetaPhase L d i x) -
        (swapAxisZeroPhase L d j (x + unitVec L d i) - swapAxisZeroPhase L d j x) := by
  let c : Fin d → ℤ := fun k ↦ zmodCoord L (x k)
  let c' : Fin d → ℤ := fun k ↦ zmodCoord L ((x + unitVec L d i) k)
  let M : ℤ := ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k ∧ k < j), c k
  let M' : ℤ := ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k ∧ k < j), c' k
  have hc_ne : ∀ {k : Fin d}, k ≠ i → c' k = c k := fun {k} hki ↦ by
    dsimp only [c', c]; simp [unitVec_apply, hki]
  have hc_eq : ∃ q : ℤ, c' i = c i + 1 + 2 * q := by
    obtain ⟨q, hq⟩ := dvd_zmodCoord_add_one_sub_sub_one (L := L) (x i)
    refine ⟨q, ?_⟩
    dsimp only [c', c]; rw [show (x + unitVec L d i) i = x i + 1 by simp [unitVec_apply]]; linarith
  have hM_ne : (i = 0 ∨ j ≤ i) → M' = M := fun hi_out ↦
    Finset.sum_congr rfl fun k hk ↦ by
      rcases Finset.mem_filter.mp hk with ⟨_, hk0, hkj⟩
      refine hc_ne ?_; rintro rfl; rcases hi_out with rfl | hji
      · exact (lt_irrefl 0) hk0
      · exact hkj.not_ge hji
  have hM_in : (0 : Fin d) < i → i < j → ∃ q : ℤ, M' = M + 1 + 2 * q := fun hi0 hij ↦ by
    obtain ⟨q, hq⟩ := hc_eq
    have hi_mem : i ∈ Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k ∧ k < j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0, hij⟩
    have herase :
        ∑ k ∈ (Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k ∧ k < j)).erase i, c' k =
          ∑ k ∈ (Finset.univ.filter (fun k : Fin d ↦ (0 : Fin d) < k ∧ k < j)).erase i, c k :=
      Finset.sum_congr rfl fun k hk ↦ hc_ne (Finset.ne_of_mem_erase hk)
    refine ⟨q, ?_⟩
    rw [show M' = c' i + _ from (Finset.add_sum_erase _ c' hi_mem).symm,
      show M = c i + _ from (Finset.add_sum_erase _ c hi_mem).symm, herase, hq]; ring
  rw [thetaPhase_swapAxisZero_sub L d hj x i, swapAxisZeroPhase, swapAxisZeroPhase,
    ite_eq_right hj.ne', ite_eq_right hj.ne']
  change (2 : ℤ) ∣ _ - ((c' 0 * c' j + (c' 0 + c' j) * M') - (c 0 * c j + (c 0 + c j) * M))
  by_cases hi0 : i = 0
  · subst hi0
    obtain ⟨q, hq⟩ := hc_eq
    rw [ite_eq_left rfl, hc_ne hj.ne', hM_ne (Or.inl rfl), hq]
    refine ⟨-(q * (c j + M)), ?_⟩; ring
  · rw [ite_eq_right hi0]
    by_cases hij : i = j
    · subst hij
      obtain ⟨q, hq⟩ := hc_eq
      rw [ite_eq_left rfl, hc_ne (Ne.symm hi0), hM_ne (Or.inr le_rfl), hq]
      refine ⟨-(c 0 + M) - q * (c 0 + M), ?_⟩; ring
    · rw [ite_eq_right hij, hc_ne (Ne.symm hi0), hc_ne (Ne.symm hij)]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · obtain ⟨q, hq⟩ := hM_in (Fin.pos_iff_ne_zero.mpr hi0) hlt
        rw [ite_eq_left hlt, hq]
        refine ⟨-c 0 - q * (c 0 + c j), ?_⟩; ring
      · rw [ite_eq_right hgt.not_gt, hM_ne (Or.inr hgt.le)]; simp

/-- Coordinate-exchange invariance of `gibbsTrace` of `acuteHamiltonian` exchanging axis $0$ with
any axis $j$. -/
theorem gibbsTrace_acuteHamiltonian_pushGauge_swapAxisZero (L d : ℕ) [NeZero L] [NeZero d]
    (κ g β : ℝ) (j : Fin d) (tildeA : GaugeField L d) :
    gibbsTrace β (acuteHamiltonian L d κ g (pushGauge (swapAxisZeroEquiv L d j) tildeA)) =
      gibbsTrace β (acuteHamiltonian L d κ g tildeA) := by
  refine gibbsTrace_acuteHamiltonian_pushGauge L d κ g β (swapAxisZeroEquiv L d j)
    (Equiv.swap 0 j) (swapAxisZeroPhase L d j) (swapAxisZeroEquiv_add_unitVec L d j)
    (fun x i ↦ ?_) tildeA
  rw [neg_one_zpow_eq_iff_dvd two_ne_zero]
  by_cases hj : j = 0
  · subst hj
    simp only [Equiv.swap_self, Equiv.refl_apply, swapAxisZeroEquiv, Equiv.coe_fn_mk,
      Equiv.coe_refl, Function.comp_id, swapAxisZeroPhase, ↓reduceIte, add_zero, sub_self,
      dvd_zero]
  · obtain ⟨k, hk⟩ := dvd_swapPhase_step L d (Fin.pos_iff_ne_zero.mpr hj) x i
    refine ⟨k - swapAxisZeroPhase L d j x, ?_⟩
    linarith

/-! ### Gauge period wrapping and compactness maximization -/

/-- Wrap a real bond angle into $[-\pi, \pi]$ via an integer shift by $2\pi$, preserving odd
parity $r \mapsto -r$. -/
noncomputable def wrapAngle (r : ℝ) : ℝ :=
  if 0 ≤ r then r - 2 * Real.pi * (Int.ceil ((r - Real.pi) / (2 * Real.pi)) : ℝ)
  else -((-r) - 2 * Real.pi * (Int.ceil (((-r) - Real.pi) / (2 * Real.pi)) : ℝ))

theorem wrapAngle_neg (r : ℝ) : wrapAngle (-r) = -wrapAngle r := by
  have h0 : wrapAngle 0 = 0 := by
    rw [wrapAngle, ite_eq_left le_rfl]
    have hhalf : ((0 : ℝ) - Real.pi) / (2 * Real.pi) = -(1 / 2) := by
      have := Real.pi_ne_zero; field_simp; ring
    have hc : Int.ceil (((0 : ℝ) - Real.pi) / (2 * Real.pi)) = 0 :=
      Int.ceil_eq_iff.mpr (by rw [hhalf]; norm_num)
    rw [hc]
    norm_num
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hpos : 0 ≤ -r := by linarith
    simp only [wrapAngle, hr.not_ge, hpos, ↓reduceIte]
    ring
  · simp [h0]
  · have hneg : ¬ 0 ≤ -r := by linarith
    simp only [wrapAngle, hr.le, hneg, ↓reduceIte]
    ring

private theorem wrapAngle_nonneg_mem_Icc {r : ℝ} (hr : 0 ≤ r) :
    wrapAngle r ∈ Set.Icc (-Real.pi) Real.pi := by
  rw [wrapAngle, ite_eq_left hr]
  set k : ℤ := Int.ceil ((r - Real.pi) / (2 * Real.pi))
  have hpi : 0 < 2 * Real.pi := by positivity
  have hlo : (r - Real.pi) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
  have hhi : (k : ℝ) < (r - Real.pi) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
  have hlo' : r - Real.pi ≤ 2 * Real.pi * (k : ℝ) := (div_le_iff₀' hpi).mp hlo
  have hhi' : 2 * Real.pi * (k : ℝ) < r - Real.pi + 2 * Real.pi := by
    have := (lt_div_iff₀' hpi).mp (show (k : ℝ) - 1 < (r - Real.pi) / (2 * Real.pi) by linarith)
    linarith
  exact ⟨by linarith, by linarith⟩

theorem wrapAngle_mem_Icc (r : ℝ) : wrapAngle r ∈ Set.Icc (-Real.pi) Real.pi := by
  rcases le_or_gt 0 r with hr | hr
  · exact wrapAngle_nonneg_mem_Icc hr
  · rw [← neg_neg r, wrapAngle_neg]
    have hmem := wrapAngle_nonneg_mem_Icc (show 0 ≤ -r by linarith)
    exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

theorem exists_int_wrapAngle_eq (r : ℝ) :
    ∃ k : ℤ, wrapAngle r = r + 2 * Real.pi * (k : ℝ) := by
  by_cases hr : 0 ≤ r
  · refine ⟨-Int.ceil ((r - Real.pi) / (2 * Real.pi)), ?_⟩
    rw [wrapAngle, ite_eq_left hr, Int.cast_neg]; ring
  · refine ⟨Int.ceil (((-r) - Real.pi) / (2 * Real.pi)), ?_⟩
    rw [wrapAngle, ite_eq_right hr]; ring

theorem exp_I_mul_wrapAngle (r : ℝ) :
    Complex.exp (I * (wrapAngle r : ℂ)) = Complex.exp (I * (r : ℂ)) := by
  obtain ⟨k, hk⟩ := exists_int_wrapAngle_eq r
  rw [hk]; push_cast
  rw [show I * ((r : ℂ) + 2 * (Real.pi : ℂ) * (k : ℂ)) =
      I * (r : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * I) by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow, mul_one]

theorem exp_neg_I_mul_wrapAngle (r : ℝ) :
    Complex.exp (-I * (wrapAngle r : ℂ)) = Complex.exp (-I * (r : ℂ)) := by
  have h := congrArg Inv.inv (exp_I_mul_wrapAngle r)
  simpa [← Complex.exp_neg, neg_mul] using h

/-- Period-wrapped, nearest-neighbor-supported classical gauge field associated with `A`. -/
noncomputable def wrapGauge (L d : ℕ) (A : GaugeField L d) : GaugeField L d where
  toFun x y := if IsNearestNeighbor x y then wrapAngle (A x y) else 0
  map_swap' x y := by
    by_cases h : IsNearestNeighbor x y
    · simp only [h, h.symm, ↓reduceIte, A.map_swap x y, wrapAngle_neg]
    · simp only [h, mt IsNearestNeighbor.symm h, ↓reduceIte, neg_zero]

theorem wrapGauge_apply (L d : ℕ) (A : GaugeField L d) (x y : Site L d) :
    wrapGauge L d A x y = if IsNearestNeighbor x y then wrapAngle (A x y) else 0 := by rfl

/-- Gauge field bounded in $[-\pi, \pi]$ on nearest-neighbor bonds and vanishing off them. -/
def IsBoundedNNGauge (L d : ℕ) (A : GaugeField L d) : Prop :=
  (∀ x y : Site L d, IsNearestNeighbor x y → A x y ∈ Set.Icc (-Real.pi) Real.pi) ∧
    (∀ x y : Site L d, ¬ IsNearestNeighbor x y → A x y = 0)

theorem isBoundedNNGauge_iff (L d : ℕ) (A : GaugeField L d) :
    IsBoundedNNGauge L d A ↔
      (∀ x y : Site L d, IsNearestNeighbor x y → A x y ∈ Set.Icc (-Real.pi) Real.pi) ∧
        (∀ x y : Site L d, ¬ IsNearestNeighbor x y → A x y = 0) :=
  Iff.rfl

theorem isBoundedNNGauge_wrapGauge (L d : ℕ) (A : GaugeField L d) :
    IsBoundedNNGauge L d (wrapGauge L d A) := by
  refine ⟨fun x y h ↦ ?_, fun x y h ↦ ?_⟩
  · rw [wrapGauge_apply, ite_eq_left h]
    exact wrapAngle_mem_Icc _
  · rw [wrapGauge_apply, ite_eq_right h]

theorem acuteHamiltonian_wrapGauge (L d : ℕ) [NeZero L] (κ g : ℝ) (A : GaugeField L d) :
    acuteHamiltonian L d κ g (wrapGauge L d A) = acuteHamiltonian L d κ g A := by
  have hstep : ∀ (σ : Spin) (s : ℝ) (hs : s = 1 ∨ s = -1),
      barHopSpinHamiltonian L d κ σ (if s = 1 then wrapGauge L d A else -(wrapGauge L d A)) =
        barHopSpinHamiltonian L d κ σ (if s = 1 then A else -A) := fun σ s hs ↦ by
    rw [barHopSpinHamiltonian_def, barHopSpinHamiltonian_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [barHopSpinStep_def, barHopSpinStep_def]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hnn : IsNearestNeighbor x (x + unitVec L d i) :=
      (isNearestNeighbor_iff x (x + unitVec L d i)).mpr ⟨i, Or.inl rfl⟩
    rcases hs with rfl | rfl
    · simp only [↓reduceIte, wrapGauge_apply, hnn, exp_I_mul_wrapAngle, exp_neg_I_mul_wrapAngle]
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, GaugeField.neg_apply, wrapGauge_apply,
        hnn, Complex.ofReal_neg, mul_neg, ← neg_mul, neg_neg, exp_neg_I_mul_wrapAngle,
        exp_I_mul_wrapAngle]
  rw [acuteHamiltonian_def, acuteHamiltonian_def]
  have hup := hstep .up 1 (Or.inl rfl)
  have hdn := hstep .down (-1) (Or.inr rfl)
  simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at hup hdn
  rw [hup, hdn]

/-- Continuity of the matrix exponential $M \mapsto \exp(M)$ on `Matrix n n ℂ`. -/
theorem continuous_matrix_exp {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun M : Matrix n n ℂ ↦ NormedSpace.exp M) := by
  let e : Matrix n n ℂ ≃ₐ[ℂ] ((n → ℂ) →L[ℂ] (n → ℂ)) :=
    (Matrix.toLinAlgEquiv' (R := ℂ) (n := n)).trans (Module.End.toContinuousLinearMap (n → ℂ))
  have he_cont : Continuous e.toAlgHom := e.toLinearMap.continuous_of_finiteDimensional
  have hes_cont : Continuous e.symm.toAlgHom := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hexp : ∀ M : Matrix n n ℂ,
      NormedSpace.exp M = e.symm (NormedSpace.exp (e M)) := fun M ↦ by
    ext i j
    let proj : ((n → ℂ) →L[ℂ] (n → ℂ)) →+ ℂ :=
      { toFun := fun S ↦ e.symm S i j, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (e M)).map proj
      ((continuous_apply j).comp ((continuous_apply i).comp hes_cont))
    refine (Matrix.exp_series_hasSum_exp_apply M i j).unique (h1.congr_fun fun k ↦ ?_)
    change (k.factorial⁻¹ : ℚ) • (M ^ k) i j = e.symm ((k.factorial⁻¹ : ℂ) • (e M) ^ k) i j
    rw [map_smul, map_pow, e.symm_apply_apply, Matrix.smul_apply, ← Rat.cast_smul_eq_qsmul ℂ,
      Rat.cast_inv, Rat.cast_natCast]
  rw [show (fun M : Matrix n n ℂ ↦ NormedSpace.exp M) =
      fun M ↦ e.symm (NormedSpace.exp (e M)) from funext hexp]
  let : NormedAlgebra ℚ ((n → ℂ) →L[ℂ] (n → ℂ)) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact hes_cont.comp (NormedSpace.exp_continuous.comp he_cont)

private theorem continuous_finset_sum {ι α M : Type*} [TopologicalSpace α] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    have hsum : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a := by
      ext a; rw [Finset.sum_insert hi]
    rw [hsum]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private noncomputable def rawAcuteStep (L d : ℕ) [NeZero L] (κ : ℝ) (σ : Spin) (s : ℝ)
    (i : Fin d) (f : Site L d → Site L d → ℝ) : FockOp L d :=
  (I * (κ : ℂ)) • ∑ x : Site L d,
    ((-1 : ℂ) ^ thetaPhase L d i x) •
      (Complex.exp (I * ((s * f x (x + unitVec L d i) : ℝ) : ℂ)) •
          (createOp L d x σ * annihilateOp L d (x + unitVec L d i) σ) -
        Complex.exp (-I * ((s * f x (x + unitVec L d i) : ℝ) : ℂ)) •
          (createOp L d (x + unitVec L d i) σ * annihilateOp L d x σ))

private noncomputable def rawAcuteHamiltonian (L d : ℕ) [NeZero L] (κ g : ℝ)
    (f : Site L d → Site L d → ℝ) : FockOp L d :=
  (∑ i : Fin d, rawAcuteStep L d κ .up 1 i f) +
    (∑ i : Fin d, rawAcuteStep L d κ .down (-1) i f) +
    barIntHamiltonian L d g 0

private theorem continuous_rawAcuteHamiltonian (L d : ℕ) [NeZero L] (κ g : ℝ) :
    Continuous (rawAcuteHamiltonian L d κ g) := by
  have hstep : ∀ (σ : Spin) (s : ℝ) (i : Fin d), Continuous (rawAcuteStep L d κ σ s i) := by
    intro σ s i
    unfold rawAcuteStep
    refine Continuous.smul
      (continuous_const : Continuous fun _ : Site L d → Site L d → ℝ ↦ I * (κ : ℂ))
      (continuous_finset_sum (α := Site L d → Site L d → ℝ) (M := FockOp L d)
        (Finset.univ : Finset (Site L d)) fun x _ ↦ ?_)
    refine Continuous.smul
      (continuous_const : Continuous fun _ : Site L d → Site L d → ℝ ↦
        ((-1 : ℂ) ^ thetaPhase L d i x))
      (Continuous.sub ?_ ?_)
    · refine Continuous.smul (M := ℂ) (X := FockOp L d) ?_ continuous_const
      refine Complex.continuous_exp.comp (Continuous.mul continuous_const ?_)
      refine Complex.continuous_ofReal.comp (Continuous.mul continuous_const ?_)
      exact (continuous_apply (x + unitVec L d i)).comp
        (continuous_apply x : Continuous fun f : Site L d → Site L d → ℝ ↦ f x)
    · refine Continuous.smul (M := ℂ) (X := FockOp L d) ?_ continuous_const
      refine Complex.continuous_exp.comp (Continuous.mul continuous_const ?_)
      refine Complex.continuous_ofReal.comp (Continuous.mul continuous_const ?_)
      exact (continuous_apply (x + unitVec L d i)).comp
        (continuous_apply x : Continuous fun f : Site L d → Site L d → ℝ ↦ f x)
  unfold rawAcuteHamiltonian
  exact ((continuous_finset_sum (α := Site L d → Site L d → ℝ) (M := FockOp L d)
      (Finset.univ : Finset (Fin d)) fun i _ ↦ hstep .up 1 i).add
    (continuous_finset_sum (α := Site L d → Site L d → ℝ) (M := FockOp L d)
      (Finset.univ : Finset (Fin d)) fun i _ ↦ hstep .down (-1) i)).add continuous_const

/-- Existence of a bounded nearest-neighbor-supported classical gauge field maximizing
$\mathrm{Tr}\,\exp\bigl(-\beta \acute{H}^{(\Lambda)}(\tilde{A})\bigr)$ over all gauge fields. -/
theorem exists_gaugeField_maximizes_acute_gibbsTrace (L d : ℕ) [NeZero L] (κ g β : ℝ) :
    ∃ tildeA0 : GaugeField L d, IsBoundedNNGauge L d tildeA0 ∧
      ∀ tildeA : GaugeField L d,
        gibbsTrace β (acuteHamiltonian L d κ g tildeA) ≤
          gibbsTrace β (acuteHamiltonian L d κ g tildeA0) := by
  let box : Set (Site L d → Site L d → ℝ) :=
    Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-Real.pi) Real.pi
  let S : Set (Site L d → Site L d → ℝ) :=
    { f : Site L d → Site L d → ℝ |
      (∀ x y : Site L d, f y x = -f x y) ∧
      (∀ x y : Site L d, IsNearestNeighbor x y → f x y ∈ Set.Icc (-Real.pi) Real.pi) ∧
      (∀ x y : Site L d, ¬ IsNearestNeighbor x y → f x y = 0) }
  have hS_sub : S ⊆ box := fun f hf x _ y _ ↦ by
    by_cases h : IsNearestNeighbor x y
    · exact hf.2.1 x y h
    · rw [hf.2.2 x y h]; exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { f : Site L d → Site L d → ℝ | ∀ x y, f y x = -f x y } := by
      rw [show { f : Site L d → Site L d → ℝ | ∀ x y, f y x = -f x y } =
          ⋂ x, ⋂ y, { f : Site L d → Site L d → ℝ | f y x = -f x y } by ext f; simp]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_eq
        (f := fun f : Site L d → Site L d → ℝ ↦ f y x)
        ((continuous_apply x).comp
          (continuous_apply y : Continuous fun f : Site L d → Site L d → ℝ ↦ f y))
        (((continuous_apply y).comp
          (continuous_apply x : Continuous fun f : Site L d → Site L d → ℝ ↦ f x)).neg)
    have h2 : IsClosed { f : Site L d → Site L d → ℝ |
        ∀ x y, IsNearestNeighbor x y → f x y ∈ Set.Icc (-Real.pi) Real.pi } := by
      rw [show { f : Site L d → Site L d → ℝ |
          ∀ x y, IsNearestNeighbor x y → f x y ∈ Set.Icc (-Real.pi) Real.pi } =
          ⋂ x, ⋂ y, ⋂ (_ : IsNearestNeighbor x y),
            { f : Site L d → Site L d → ℝ | f x y ∈ Set.Icc (-Real.pi) Real.pi } by ext f; simp]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_Icc.preimage (f := fun f : Site L d → Site L d → ℝ ↦ f x y)
          ((continuous_apply y).comp
            (continuous_apply x : Continuous fun f : Site L d → Site L d → ℝ ↦ f x))
    have h3 : IsClosed { f : Site L d → Site L d → ℝ |
        ∀ x y, ¬ IsNearestNeighbor x y → f x y = 0 } := by
      rw [show { f : Site L d → Site L d → ℝ |
          ∀ x y, ¬ IsNearestNeighbor x y → f x y = 0 } =
          ⋂ x, ⋂ y, ⋂ (_ : ¬ IsNearestNeighbor x y),
            { f : Site L d → Site L d → ℝ | f x y = 0 } by ext f; simp]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
        isClosed_eq (f := fun f : Site L d → Site L d → ℝ ↦ f x y)
          ((continuous_apply y).comp
            (continuous_apply x : Continuous fun f : Site L d → Site L d → ℝ ↦ f x))
          continuous_const
    exact h1.inter (h2.inter h3)
  have hS_compact : IsCompact S := hbox.of_isClosed_subset hS_closed hS_sub
  have hS_ne : S.Nonempty := ⟨0, fun _ _ ↦ by simp,
    fun _ _ _ ↦ ⟨by change -Real.pi ≤ (0 : ℝ); linarith [Real.pi_pos],
      by change (0 : ℝ) ≤ Real.pi; linarith [Real.pi_pos]⟩, fun _ _ _ ↦ rfl⟩
  let F : (Site L d → Site L d → ℝ) → ℝ :=
    fun f ↦ RCLike.re (NormedSpace.exp ((-β : ℝ) • rawAcuteHamiltonian L d κ g f)).trace
  have hF_cont : Continuous F := by
    refine RCLike.continuous_re.comp (Continuous.matrix_trace ?_)
    exact continuous_matrix_exp.comp
      (Continuous.smul (continuous_const (y := (-β : ℝ)))
        (continuous_rawAcuteHamiltonian L d κ g))
  obtain ⟨f0, hf0_mem, hf0_max⟩ := hS_compact.exists_isMaxOn hS_ne hF_cont.continuousOn
  let A0 : GaugeField L d := ⟨f0, hf0_mem.1⟩
  have hFeq : ∀ A : GaugeField L d,
      F A.toFun = gibbsTrace β (acuteHamiltonian L d κ g A) := fun A ↦ by
    have hH : rawAcuteHamiltonian L d κ g A.toFun = acuteHamiltonian L d κ g A := by
      rw [rawAcuteHamiltonian, acuteHamiltonian_def, barHopSpinHamiltonian_def,
        barHopSpinHamiltonian_def]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [rawAcuteStep, barHopSpinStep_def]; simp [one_mul]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [rawAcuteStep, barHopSpinStep_def]
        congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_; simp [neg_mul]
    rw [gibbsTrace_def, ← hH]
  refine ⟨A0, ⟨hf0_mem.2.1, hf0_mem.2.2⟩, fun tildeA ↦ ?_⟩
  let Aw := wrapGauge L d tildeA
  have hAw_mem : Aw.toFun ∈ S :=
    ⟨Aw.map_swap, (isBoundedNNGauge_wrapGauge L d tildeA).1,
      (isBoundedNNGauge_wrapGauge L d tildeA).2⟩
  rw [← acuteHamiltonian_wrapGauge L d κ g tildeA, ← hFeq Aw, ← hFeq A0]
  exact hf0_max hAw_mem

end Papers.arxiv_2205_00835
