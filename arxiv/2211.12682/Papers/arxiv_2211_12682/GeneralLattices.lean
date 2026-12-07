module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhipeng Lu, Xianchang Meng, "Asymptotic
   estimate on the distance energy of lattices", arXiv:2211.12682,
   https://arxiv.org/abs/2211.12682, DOI: https://doi.org/10.55016/ojs/cdm.v20i2.76744. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2211_12682/README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Defs
public import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Epstein
public import Papers.arxiv_2211_12682.ArithmeticLattices

import PaperLib.NumberTheory.QuadraticForm.BinaryRepresentation.DivisorSum
import PaperLib.NumberTheory.QuadraticForm.MeanSquare.Asymptotics
import PaperLib.NumberTheory.QuadraticForm.MeanSquare.MullerPillar
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.RiemannZeta
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduced
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction

/-!
# General Planar Lattices, Hexagonal Maximization, and Epstein Zeta Higher Moments

This module completes the formalization of Section 5 of Zhipeng Lu and Xianchang Meng, *Asymptotic
estimate on the distance energy of lattices* (`arXiv:2211.12682v1`), building on
`Papers.arxiv_2211_12682.ArithmeticLattices`:

* **Imaginary quadratic norm forms $Q_D$ and covolume-$1$ scaling $S_D$**: `imagQuadNormForm`,
  `imagQuadScale`, `imagQuadLattice`, `imagQuadPointwiseEnergy`, exact discriminants and even Gram
  matrices, covolume-$1$ identity, and unconditional $O(N)$ asymptotics for $D = -3$
  ($3\sqrt{3}\,N\log N + O(N)$) and $D = -1$ ($4 N\log N + O(N)$) under standard Lean axioms.
* **Hexagonal maximization at $k = 2$ and $k = 0$ counterexample (Theorem 5.4)**: sharp bounds on
  W. Müller's normalized constant `mullerBinaryConst q * √(q / 4)` across all negative
  discriminants `-q` (`q ≥ 3`, `q % 4 = 0 ∨ q % 4 = 3`), yielding
  `imagQuadPointwiseEnergy_lt_neg_three`, `imagQuadPointwiseEnergy_lt_neg_one`, and
  `pointwiseDistanceEnergy_two_lt_hexagonalLattice` (via
  `TauCeti.BinaryQuadraticForm.muller_reprCount_sq_sum_Icc_zero`), plus
  `exists_covolume_one_lattice_pointwiseDistanceEnergy_zero_gt_hexagonal` refuting the $k = 0$
  clause under standard Lean axioms.
* **Epstein zeta higher moments and Conjecture 5.5 (Eq. (5.4), Eq. (5.7))**: punctured
  double-series identity, absolute convergence for `1 < s.re`, the Conjecture 5.5 inequality
  predicate `EpsteinHigherMomentMinBound`, and its refutation on $Q_{-1}$ at $(k, s) = (1, 4)$
  (`not_epsteinHigherMomentMinBound_gaussian`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_12682.imagQuadNormForm`, `Papers.arxiv_2211_12682.imagQuadScale`,
  `Papers.arxiv_2211_12682.imagQuadLattice`, `Papers.arxiv_2211_12682.imagQuadPointwiseEnergy`,
  `Papers.arxiv_2211_12682.isBigO_imagQuadPointwiseEnergy_neg_three_sub`,
  `Papers.arxiv_2211_12682.isBigO_imagQuadPointwiseEnergy_neg_one_sub`,
  `Papers.arxiv_2211_12682.four_lt_three_mul_sqrt_three`.
* `Papers.arxiv_2211_12682.imagQuadPointwiseEnergy_lt_neg_three`,
  `Papers.arxiv_2211_12682.imagQuadPointwiseEnergy_lt_neg_one`,
  `Papers.arxiv_2211_12682.pointwiseDistanceEnergy_two_lt_hexagonalLattice`,
  `Papers.arxiv_2211_12682.exists_covolume_one_lattice_pointwiseDistanceEnergy_zero_gt_hexagonal`.
* `Papers.arxiv_2211_12682.epsteinZeta_eq_punctured_sum`,
  `Papers.arxiv_2211_12682.epsteinZetaMoment_summable`,
  `Papers.arxiv_2211_12682.EpsteinHigherMomentMinBound`,
  `Papers.arxiv_2211_12682.epsteinHigherMomentMinBound_iff_eisenstein`,
  `Papers.arxiv_2211_12682.not_epsteinHigherMomentMinBound_gaussian`.

## Source correspondence

* `main.tex` (`arXiv:2211.12682v1`), Section 5 (lines 406–465):
  Eq. (5.2)–(5.3), Theorem 5.4, Eq. (5.4), Eq. (5.7), and Conjecture 5.5.

## Formalization Notes

* Theorem 5.4 (`arXiv:2211.12682v1`, lines 433–435): maximization
  over covolume-$1$ planar lattices holds at $k = 2$
  (`pointwiseDistanceEnergy_two_lt_hexagonalLattice`), whereas at $k = 0$ (consistent with Remark
  5.3) the covolume-$1$ lattice $\mathbb{Z}(2^{-1/8}, 0) \oplus \mathbb{Z}(2^{-1/8}, 2^{1/8})$
  exceeds `hexagonalLattice` for all sufficiently large $N$
  (`exists_covolume_one_lattice_pointwiseDistanceEnergy_zero_gt_hexagonal`).
* Conjecture 5.5 (`arXiv:2211.12682v1`, lines 463–465): Cassels's $k = 1$ theorem requires
  normalizing to fixed covolume via $(|\mathrm{disc}(Q)| / 4)^{s / 2}$; without that factor,
  $Z_{Q_{-1}, 1}(4) < 6 \le Z_{Q_{-3}, 1}(4)$ refutes `EpsteinHigherMomentMinBound` on $Q_{-1}$
  (`not_epsteinHigherMomentMinBound_gaussian`), while at $k = 2$ even covolume normalization
  reverses near $s = 1^+$ since $3\sqrt{3} > 4$.
-/

public section

open Asymptotics Filter Finset Matrix MeasureTheory Metric Module Submodule
open scoped MatrixGroups Real Topology

namespace Papers.arxiv_2211_12682

/-! ### 1. Imaginary Quadratic Norm Forms, Covolume-1 Scaling, and D = -3, -1 Asymptotics -/

/-- The norm binary quadratic form $Q_D$ of the ring of integers $\mathcal{O}_D$ of
$\mathbb{Q}(\sqrt{D})$: $x^2 + xy + \frac{1 - D}{4} y^2$ when $D \equiv 1 \pmod 4$, and
$x^2 - D y^2$ otherwise. -/
@[expose] def imagQuadNormForm (D : ℤ) : TauCeti.BinaryQuadraticForm ℤ :=
  if D % 4 = 1 then ⟨1, 1, (1 - D) / 4⟩ else ⟨1, 0, -D⟩

/-- Defining formula for `imagQuadNormForm`. -/
theorem imagQuadNormForm_def (D : ℤ) :
    imagQuadNormForm D = if D % 4 = 1 then ⟨1, 1, (1 - D) / 4⟩ else ⟨1, 0, -D⟩ := rfl

@[simp]
theorem imagQuadNormForm_a (D : ℤ) : (imagQuadNormForm D).a = 1 := by
  rw [imagQuadNormForm_def]; split_ifs <;> rfl

@[simp]
theorem imagQuadNormForm_neg_three : imagQuadNormForm (-3) = ⟨1, 1, 1⟩ := by
  rw [imagQuadNormForm_def, ite_eq_left (by decide : (-3 : ℤ) % 4 = 1)]
  norm_num

@[simp]
theorem imagQuadNormForm_neg_one : imagQuadNormForm (-1) = ⟨1, 0, 1⟩ := by
  rw [imagQuadNormForm_def, ite_eq_right (by decide : (-1 : ℤ) % 4 ≠ 1)]
  norm_num

/-- `imagQuadNormForm D` is always primitive (since its leading coefficient is `1`). -/
theorem isPrimitive_imagQuadNormForm (D : ℤ) : (imagQuadNormForm D).IsPrimitive := by
  rw [TauCeti.BinaryQuadraticForm.isPrimitive_iff]
  have hdvd : (imagQuadNormForm D).content ∣ (imagQuadNormForm D).a.natAbs := by
    have := ((imagQuadNormForm D).dvd_content_iff_forall_eval _).mp dvd_rfl 1 0
    rw [TauCeti.BinaryQuadraticForm.eval_one_zero] at this
    exact Int.natCast_dvd.mp this
  rw [imagQuadNormForm_a] at hdvd; exact Nat.dvd_one.mp hdvd

/-- Discriminant of `imagQuadNormForm D`: equals `D` when `D % 4 = 1`, and `4 * D` otherwise. -/
theorem discrim_imagQuadNormForm (D : ℤ) :
    (imagQuadNormForm D).discrim = if D % 4 = 1 then D else 4 * D := by
  rw [imagQuadNormForm_def]; split_ifs with h
  · rw [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]; dsimp only; omega
  · rw [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim]; dsimp only; ring

/-- For `D < 0`, `imagQuadNormForm D` has strictly negative discriminant. -/
theorem discrim_imagQuadNormForm_neg {D : ℤ} (hD : D < 0) : (imagQuadNormForm D).discrim < 0 := by
  rw [discrim_imagQuadNormForm]; split_ifs <;> omega

/-- Explicit `2 × 2` even Gram matrix of `imagQuadNormForm D` when `D ≡ 1 (mod 4)`. -/
theorem evenGram_imagQuadNormForm_of_mod_four_eq_one {D : ℤ} (h : D % 4 = 1) :
    (imagQuadNormForm D).evenGram = !![2, 1; 1, (1 - D) / 2] := by
  rw [imagQuadNormForm_def, ite_eq_left h]
  ext i j; fin_cases i <;> fin_cases j <;> simp; omega

/-- Explicit `2 × 2` even Gram matrix of `imagQuadNormForm D` when `D ≢ 1 (mod 4)`. -/
theorem evenGram_imagQuadNormForm_of_mod_four_ne_one {D : ℤ} (h : D % 4 ≠ 1) :
    (imagQuadNormForm D).evenGram = !![2, 0; 0, -2 * D] := by
  rw [imagQuadNormForm_def, ite_eq_right h]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Covolume-`1` scaling factor $S_D$: $\sqrt{2}(-D)^{-1/4}$ when $D \equiv 1 \pmod 4$, and
$(-D)^{-1/4}$ otherwise. -/
@[expose] noncomputable def imagQuadScale (D : ℤ) : ℝ :=
  if D % 4 = 1 then Real.sqrt 2 * ((-D : ℝ) ^ (-(1 / 4 : ℝ))) else (-D : ℝ) ^ (-(1 / 4 : ℝ))

/-- Defining formula for `imagQuadScale`. -/
theorem imagQuadScale_def (D : ℤ) :
    imagQuadScale D =
      if D % 4 = 1 then Real.sqrt 2 * ((-D : ℝ) ^ (-(1 / 4 : ℝ)))
      else (-D : ℝ) ^ (-(1 / 4 : ℝ)) := rfl

/-- Positivity of `imagQuadScale D` for `D < 0`. -/
theorem imagQuadScale_pos {D : ℤ} (hD : D < 0) : 0 < imagQuadScale D := by
  have hpos : (0 : ℝ) < -D := by exact_mod_cast neg_pos.mpr hD
  rw [imagQuadScale_def]; split_ifs <;> positivity

/-- Square of `imagQuadScale D` equals `2 / √(- (imagQuadNormForm D).discrim)`. -/
theorem imagQuadScale_sq {D : ℤ} (hD : D < 0) :
    imagQuadScale D ^ 2 = 2 / Real.sqrt (-(imagQuadNormForm D).discrim : ℝ) := by
  have hpos : (0 : ℝ) < -D := by exact_mod_cast neg_pos.mpr hD
  have hpow : ((-D : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (Real.sqrt (-D : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le,
      show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
      Real.sqrt_eq_rpow]
  rw [imagQuadScale_def, discrim_imagQuadNormForm]
  split_ifs with h
  · rw [mul_pow, Real.sq_sqrt (by norm_num), hpow, div_eq_mul_inv]
  · have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hpow, show (-(4 * D : ℤ) : ℝ) = 4 * (-D : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num), hs4, div_eq_mul_inv, mul_inv]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']

@[simp]
theorem imagQuadScale_neg_three_sq : imagQuadScale (-3) ^ 2 = 2 / Real.sqrt 3 := by
  simpa [imagQuadNormForm_neg_three, TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim] using
    imagQuadScale_sq (D := -3) (by decide)

@[simp]
theorem imagQuadScale_neg_one_sq : imagQuadScale (-1) ^ 2 = 1 := by
  have h := imagQuadScale_sq (D := -1) (by decide)
  rw [discrim_imagQuadNormForm, ite_eq_right (by decide : (-1 : ℤ) % 4 ≠ 1)] at h
  push_cast at h
  rw [show - (-4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  linarith

/-- The covolume-`1` planar lattice associated to $\mathcal{O}_D \subseteq \mathbb{Q}(\sqrt{D})$
(`D < 0`), realized as an upper-triangular covolume-`1` lattice with squared-norm form
$S_D^2 Q_D(x, y)$. -/
@[expose] noncomputable def imagQuadLattice (D : ℤ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  planarUpperTriLattice (imagQuadScale D) (if D % 4 = 1 then imagQuadScale D / 2 else 0)

/-- Defining formula for `imagQuadLattice`. -/
theorem imagQuadLattice_def (D : ℤ) :
    imagQuadLattice D =
      planarUpperTriLattice (imagQuadScale D) (if D % 4 = 1 then imagQuadScale D / 2 else 0) := rfl

/-- `imagQuadLattice (-3)` is the covolume-`1` hexagonal lattice `hexagonalLattice`. -/
theorem imagQuadLattice_neg_three : imagQuadLattice (-3) = hexagonalLattice := by
  rw [imagQuadLattice_def, hexagonalLattice_def]
  have hs : imagQuadScale (-3) = Real.sqrt (2 / Real.sqrt 3) := by
    nlinarith [imagQuadScale_neg_three_sq, Real.sq_sqrt (by positivity : 0 ≤ 2 / Real.sqrt 3),
      imagQuadScale_pos (D := -3) (by decide),
      show 0 < Real.sqrt (2 / Real.sqrt 3) by positivity]
  simp [hs]

/-- For `D < 0`, `imagQuadLattice D` carries the discrete topology. -/
theorem discreteTopology_imagQuadLattice {D : ℤ} (hD : D < 0) :
    DiscreteTopology (imagQuadLattice D) :=
  discreteTopology_planarUpperTriLattice (imagQuadScale_pos hD) _

/-- For `D < 0`, `imagQuadLattice D` is a full `ℤ`-lattice in `ℝ²`. -/
theorem isZLattice_imagQuadLattice {D : ℤ} (hD : D < 0) :
    let _ := discreteTopology_imagQuadLattice hD
    IsZLattice ℝ (imagQuadLattice D) :=
  isZLattice_planarUpperTriLattice (imagQuadScale_pos hD) _

/-- For `D < 0`, `imagQuadLattice D` has covolume `1`. -/
theorem covolume_imagQuadLattice {D : ℤ} (hD : D < 0) :
    ZLattice.covolume (imagQuadLattice D) = 1 :=
  covolume_planarUpperTriLattice (imagQuadScale_pos hD) _

/-- Pointwise $k$-th distance energy $E_{D, k}(N) = \sum_{0 \le n \le \lfloor N / S_D^2 \rfloor}
r_{Q_D}(n)^k$ of the scaled imaginary quadratic norm form $S_D^2 Q_D$. -/
@[expose] noncomputable def imagQuadPointwiseEnergy (D : ℤ) (k : ℕ) (N : ℝ) : ℕ :=
  ∑ n ∈ Finset.Icc 0 ⌊N / imagQuadScale D ^ 2⌋₊, (imagQuadNormForm D).reprCount n ^ k

/-- Defining formula for `imagQuadPointwiseEnergy`. -/
theorem imagQuadPointwiseEnergy_def (D : ℤ) (k : ℕ) (N : ℝ) :
    imagQuadPointwiseEnergy D k N =
      ∑ n ∈ Finset.Icc 0 ⌊N / imagQuadScale D ^ 2⌋₊, (imagQuadNormForm D).reprCount n ^ k := rfl

/-- Bridge connecting `pointwiseDistanceEnergy L k N` of an arithmetic lattice whose squared-norm
form in a `ℤ`-basis is `c * f.eval x y` to `∑_{0 ≤ n ≤ ⌊N / c⌋₊} f.reprCount n ^ k` (`k ≥ 1`,
`0 ≤ N`). -/
theorem pointwiseDistanceEnergy_eq_sum_reprCount_of_basis
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L]
    (b : Basis (Fin 2) ℤ L) {c : ℝ} (hc : 0 < c) {f : TauCeti.BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hD : f.discrim < 0)
    (hnorm : ∀ x y : ℤ,
      ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        c * (f.eval x y : ℝ))
    {k : ℕ} (hk : 1 ≤ k) {N : ℝ} (hN : 0 ≤ N) :
    pointwiseDistanceEnergy L k N =
      ∑ n ∈ Finset.Icc 0 ⌊N / c⌋₊, f.reprCount n ^ k := by
  classical
  have hshell_eq (n : ℕ) : ZLattice.representationNumber L (c * (n : ℝ)) = f.reprCount n := by
    let φ : ℤ × ℤ → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ p.1 • (b 0 : EuclideanSpace ℝ (Fin 2)) + p.2 • (b 1 : EuclideanSpace ℝ (Fin 2))
    have hφ_inj : Function.Injective φ := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq ↦ by
      have hsub : x₁ • b 0 + y₁ • b 1 = x₂ • b 0 + y₂ • b 1 := Subtype.ext (by simpa [φ] using heq)
      have h0 := congrArg (fun v ↦ b.repr v 0) hsub
      have h1 := congrArg (fun v ↦ b.repr v 1) hsub
      simp only [map_add, map_zsmul, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zsmul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add] at h0 h1
      exact Prod.ext h0 h1
    have himg : φ '' (f.reprShell n : Set (ℤ × ℤ)) = ZLattice.shell L (c * (n : ℝ)) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe,
        TauCeti.BinaryQuadraticForm.mem_reprShell_iff_of_posDef ha hD, ZLattice.mem_shell]
      constructor
      · rintro ⟨⟨x, y⟩, hev, rfl⟩
        exact ⟨add_mem (zsmul_mem (b 0).2 _) (zsmul_mem (b 1).2 _),
          by rw [hnorm x y, hev, Int.cast_natCast]⟩
      · rintro ⟨hvL, hvn⟩
        let x := b.repr ⟨v, hvL⟩ 0; let y := b.repr ⟨v, hvL⟩ 1
        have hv_eq : φ (x, y) = v := by
          have h := congrArg (Subtype.val : L → EuclideanSpace ℝ (Fin 2)) (b.sum_repr ⟨v, hvL⟩)
          rw [Fin.sum_univ_two] at h; exact h
        refine ⟨(x, y), ?_, hv_eq⟩
        have hcn : c * (f.eval x y : ℝ) = c * (n : ℝ) := by
          rw [← hnorm x y]; change ‖φ (x, y)‖ ^ 2 = _; rw [hv_eq, hvn]
        exact_mod_cast mul_left_cancel₀ hc.ne' hcn
    rw [ZLattice.representationNumber_def, ← himg, Set.ncard_image_of_injective _ hφ_inj,
      Set.ncard_coe_finset, TauCeti.BinaryQuadraticForm.reprCount_def]
  have hsub : (ZLattice.finite_representedNormsLE L N).toFinset ⊆
      (Finset.Icc 0 ⌊N / c⌋₊).image fun n : ℕ ↦ c * (n : ℝ) := by
    intro t ht
    obtain ⟨htN, v, hv⟩ := ZLattice.mem_representedNormsLE.mp ((Set.Finite.mem_toFinset _).mp ht)
    obtain ⟨hvL, hvt⟩ := ZLattice.mem_shell.mp hv
    let x := b.repr ⟨v, hvL⟩ 0; let y := b.repr ⟨v, hvL⟩ 1
    have hv_eq : x • (b 0 : EuclideanSpace ℝ (Fin 2)) +
        y • (b 1 : EuclideanSpace ℝ (Fin 2)) = v := by
      have h := congrArg (Subtype.val : L → EuclideanSpace ℝ (Fin 2)) (b.sum_repr ⟨v, hvL⟩)
      rw [Fin.sum_univ_two] at h; exact h
    have hteq : t = c * (f.eval x y : ℝ) := by rw [← hvt, ← hv_eq, hnorm x y]
    have hnn : 0 ≤ f.eval x y := by
      exact_mod_cast (by nlinarith [show 0 ≤ c * (f.eval x y : ℝ) from hteq ▸ hvt ▸ sq_nonneg ‖v‖] :
        (0 : ℝ) ≤ (f.eval x y : ℝ))
    let n : ℕ := (f.eval x y).toNat
    have hn_cast : (n : ℤ) = f.eval x y := Int.toNat_of_nonneg hnn
    have hn_le : n ≤ ⌊N / c⌋₊ := Nat.le_floor <| (le_div_iff₀ hc).mpr <| by
      have : (n : ℝ) * c = t := by rw [hteq, ← hn_cast, Int.cast_natCast, mul_comm]
      linarith
    refine mem_image.mpr ⟨n, mem_Icc.mpr ⟨Nat.zero_le _, hn_le⟩, ?_⟩
    rw [hteq, ← hn_cast, Int.cast_natCast]
  rw [pointwiseDistanceEnergy_def]
  have hzero : ∀ t ∈ (Finset.Icc 0 ⌊N / c⌋₊).image (fun n : ℕ ↦ c * (n : ℝ)),
      t ∉ (ZLattice.finite_representedNormsLE L N).toFinset →
        ZLattice.representationNumber L t ^ k = 0 := by
    intro t ht hnot
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    have hnN : c * (n : ℝ) ≤ N := by
      have h1 := (le_div_iff₀ hc).mp ((Nat.le_floor_iff (div_nonneg hN hc.le)).mp (mem_Icc.mp hn).2)
      linarith
    have hempty : ZLattice.shell L (c * (n : ℝ)) = ∅ := by
      by_contra hne
      obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact hnot ((Set.Finite.mem_toFinset _).mpr
        (ZLattice.mem_representedNormsLE.mpr ⟨hnN, v, hv⟩))
    rw [ZLattice.representationNumber_def, hempty, Set.ncard_empty, zero_pow (by omega)]
  rw [Finset.sum_subset hsub hzero, Finset.sum_image (fun n₁ _ n₂ _ h ↦
    Nat.cast_injective (mul_left_cancel₀ hc.ne' h))]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [hshell_eq n]

/-- For `D < 0`, `k ≥ 1`, and `0 ≤ N`, `pointwiseDistanceEnergy (imagQuadLattice D) k N` equals
`imagQuadPointwiseEnergy D k N`. -/
theorem pointwiseDistanceEnergy_imagQuadLattice {D : ℤ} (hD : D < 0) {k : ℕ} (hk : 1 ≤ k)
    {N : ℝ} (hN : 0 ≤ N) :
    let _ := discreteTopology_imagQuadLattice hD
    pointwiseDistanceEnergy (imagQuadLattice D) k N = imagQuadPointwiseEnergy D k N := by
  let _ := discreteTopology_imagQuadLattice hD
  let _ := isZLattice_imagQuadLattice hD
  have hS := imagQuadScale_pos hD
  have hSsq := imagQuadScale_sq hD
  let b : Basis (Fin 2) ℤ (imagQuadLattice D) :=
    planarUpperTriBasis hS (if D % 4 = 1 then imagQuadScale D / 2 else 0)
  have hnorm (x y : ℤ) :
      ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        imagQuadScale D ^ 2 * ((imagQuadNormForm D).eval x y : ℝ) := by
    have hbase :=
      norm_sq_planarUpperTriBasis hS (if D % 4 = 1 then imagQuadScale D / 2 else 0) x y
    change ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = _
      at hbase
    rw [hbase]
    have hD_pos : (0 : ℝ) < -D := by exact_mod_cast neg_pos.mpr hD
    have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne
    have hS2ne : imagQuadScale D ^ 2 ≠ 0 := (sq_pos_of_pos hS).ne'
    rw [imagQuadNormForm_def]; split_ifs with hmod
    · have h4R : 4 * (((1 - D) / 4 : ℤ) : ℝ) = 1 - (D : ℝ) := by
        exact_mod_cast (by omega : 4 * ((1 - D) / 4 : ℤ) = 1 - D)
      have hS4 : (imagQuadScale D ^ 2) ^ 2 = 4 / (-D : ℝ) := by
        rw [hSsq, discrim_imagQuadNormForm, ite_eq_left hmod, div_pow, Real.sq_sqrt hD_pos.le]
        norm_num
      have hinv : 1 / imagQuadScale D ^ 2 = imagQuadScale D ^ 2 * (-D : ℝ) / 4 := by
        have hmul : (imagQuadScale D ^ 2) * (imagQuadScale D ^ 2 * (-D : ℝ) / 4) = 1 := by
          calc (imagQuadScale D ^ 2) * (imagQuadScale D ^ 2 * (-D : ℝ) / 4)
              = (imagQuadScale D ^ 2) ^ 2 * (-D : ℝ) / 4 := by ring
            _ = 1 := by rw [hS4]; field_simp [hDne]
        exact eq_of_sub_eq_zero (mul_left_cancel₀ hS2ne (by
          rw [mul_sub, mul_one_div_cancel hS2ne, hmul, sub_self, mul_zero]))
      rw [TauCeti.BinaryQuadraticForm.eval_def]; push_cast
      calc (imagQuadScale D * (x : ℝ) + imagQuadScale D / 2 * (y : ℝ)) ^ 2 +
            (y : ℝ) ^ 2 / imagQuadScale D ^ 2
          = imagQuadScale D ^ 2 * ((x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 / 4) +
              (y : ℝ) ^ 2 * (1 / imagQuadScale D ^ 2) := by ring
        _ = imagQuadScale D ^ 2 * ((x : ℝ) ^ 2 + (x : ℝ) * (y : ℝ) +
              ((1 - (D : ℝ)) / 4) * (y : ℝ) ^ 2) := by rw [hinv]; ring
        _ = imagQuadScale D ^ 2 * (1 * (x : ℝ) ^ 2 + 1 * (x : ℝ) * (y : ℝ) +
              (((1 - D) / 4 : ℤ) : ℝ) * (y : ℝ) ^ 2) := by
            linear_combination -imagQuadScale D ^ 2 * (y : ℝ) ^ 2 / 4 * h4R
    · have hS4 : (imagQuadScale D ^ 2) ^ 2 = 1 / (-D : ℝ) := by
        rw [hSsq, discrim_imagQuadNormForm, ite_eq_right hmod, div_pow,
          show (-(4 * D : ℤ) : ℝ) = 4 * (-D : ℝ) by push_cast; ring,
          Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
          mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt hD_pos.le]
        field_simp [hDne]
      have hinv : 1 / imagQuadScale D ^ 2 = imagQuadScale D ^ 2 * (-D : ℝ) := by
        have hmul : (imagQuadScale D ^ 2) * (imagQuadScale D ^ 2 * (-D : ℝ)) = 1 := by
          calc (imagQuadScale D ^ 2) * (imagQuadScale D ^ 2 * (-D : ℝ))
              = (imagQuadScale D ^ 2) ^ 2 * (-D : ℝ) := by ring
            _ = 1 := by rw [hS4]; field_simp [hDne]
        exact eq_of_sub_eq_zero (mul_left_cancel₀ hS2ne (by
          rw [mul_sub, mul_one_div_cancel hS2ne, hmul, sub_self, mul_zero]))
      rw [TauCeti.BinaryQuadraticForm.eval_def]; push_cast
      calc (imagQuadScale D * (x : ℝ) + 0 * (y : ℝ)) ^ 2 + (y : ℝ) ^ 2 / imagQuadScale D ^ 2
          = imagQuadScale D ^ 2 * (x : ℝ) ^ 2 + (y : ℝ) ^ 2 * (1 / imagQuadScale D ^ 2) := by ring
        _ = imagQuadScale D ^ 2 *
              (1 * (x : ℝ) ^ 2 + 0 * (x : ℝ) * (y : ℝ) + -(D : ℝ) * (y : ℝ) ^ 2) := by
            rw [hinv]; ring
  rw [imagQuadPointwiseEnergy_def]
  exact pointwiseDistanceEnergy_eq_sum_reprCount_of_basis b (sq_pos_of_pos hS)
    (by simp) (discrim_imagQuadNormForm_neg hD) hnorm hk hN

private theorem isBigO_comp_div_sub_log {g : ℝ → ℝ} {A c : ℝ} (hc : 0 < c)
    (hO : (fun x : ℝ ↦ g x - A * x * Real.log x) =O[Filter.atTop] (fun x : ℝ ↦ x)) :
    (fun N : ℝ ↦ g (N / c) - (A / c) * N * Real.log N) =O[Filter.atTop] (fun N : ℝ ↦ N) := by
  have hcomp : (fun N : ℝ ↦ g (N / c) - A * (N / c) * Real.log (N / c)) =O[Filter.atTop]
      (fun N : ℝ ↦ N) :=
    (hO.comp_tendsto (tendsto_id.atTop_div_const hc)).trans (Asymptotics.isBigO_iff.mpr ⟨c⁻¹, by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      change ‖N / c‖ ≤ c⁻¹ * ‖N‖
      rw [Real.norm_of_nonneg (div_nonneg hN.le hc.le), Real.norm_of_nonneg hN.le, div_eq_mul_inv,
        mul_comm]⟩)
  have hlogc : (fun N : ℝ ↦ -(A * Real.log c / c) * N) =O[Filter.atTop] (fun N : ℝ ↦ N) :=
    (Asymptotics.isBigO_refl _ _).const_mul_left _
  refine (hcomp.add hlogc).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
  rw [Real.log_div hN.ne' hc.ne']; ring

private theorem isBigO_sum_Icc_zero_of_Icc_one {f : TauCeti.BinaryQuadraticForm ℤ} {A : ℝ}
    (hO : (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f.reprCount n : ℝ) ^ 2) - A * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x)) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, (f.reprCount n : ℝ) ^ 2) - A * x * Real.log x)
      =O[Filter.atTop] (fun x : ℝ ↦ x) := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x) :=
    Asymptotics.isBigO_iff.mpr ⟨1, by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_one, one_mul, Real.norm_of_nonneg (by linarith)]; exact hx⟩
  refine (h1.add hO).congr' ?_ EventuallyEq.rfl
  filter_upwards with x
  rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊), Finset.sum_insert (by simp),
    zero_add, TauCeti.BinaryQuadraticForm.reprCount_zero_right, Nat.cast_one, one_pow]; ring

/-- Unconditional `O(N)` second-moment asymptotic for the covolume-`1` hexagonal lattice
($D = -3$): $E_{-3, 2}(N) = 3 \sqrt{3}\, N \log N + O(N)$, proved under standard Lean axioms. -/
theorem isBigO_imagQuadPointwiseEnergy_neg_three_sub :
    (fun N : ℝ ↦ (imagQuadPointwiseEnergy (-3) 2 N : ℝ) -
        3 * Real.sqrt 3 * N * Real.log N) =O[Filter.atTop] (fun N : ℝ ↦ N) := by
  have hscaled := isBigO_comp_div_sub_log (c := 2 / Real.sqrt 3) (by positivity)
    (isBigO_sum_Icc_zero_of_Icc_one
      TauCeti.BinaryQuadraticForm.isBigO_sum_reprCount_sq_one_one_one_sub)
  have hconst : (6 : ℝ) / (2 / Real.sqrt 3) = 3 * Real.sqrt 3 := by
    field_simp [(by positivity : Real.sqrt 3 ≠ 0)]; ring
  refine hscaled.congr' ?_ EventuallyEq.rfl
  filter_upwards with N
  simp only [imagQuadPointwiseEnergy_def, imagQuadNormForm_neg_three, imagQuadScale_neg_three_sq,
    hconst, Nat.cast_sum, Nat.cast_pow]

/-- Unconditional `O(N)` second-moment asymptotic for the square lattice ($D = -1$):
$E_{-1, 2}(N) = 4 N \log N + O(N)$, proved under standard Lean axioms. -/
theorem isBigO_imagQuadPointwiseEnergy_neg_one_sub :
    (fun N : ℝ ↦ (imagQuadPointwiseEnergy (-1) 2 N : ℝ) -
        4 * N * Real.log N) =O[Filter.atTop] (fun N : ℝ ↦ N) := by
  refine (isBigO_sum_Icc_zero_of_Icc_one
    TauCeti.BinaryQuadraticForm.isBigO_sum_reprCount_sq_one_zero_one_sub).congr' ?_ EventuallyEq.rfl
  filter_upwards with N
  simp only [imagQuadPointwiseEnergy_def, imagQuadNormForm_neg_one, imagQuadScale_neg_one_sq,
    div_one, Nat.cast_sum, Nat.cast_pow]

/-- Numerical comparison $4 < 3 \sqrt{3}$ between the square and hexagonal leading constants. -/
theorem four_lt_three_mul_sqrt_three : (4 : ℝ) < 3 * Real.sqrt 3 := by
  have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-! ### 2. Normalized Müller Constant Inequalities and Theorem 5.4 (Hexagonal Maximization) -/

private noncomputable def mullerNormLocal (p e : ℕ) : ℝ :=
  if e = 0 then 1
  else (ModularForm.mullerLocalFactor p e / Real.sqrt ((p : ℝ) ^ e)) * (1 + 1 / (p : ℝ))⁻¹

private theorem mullerBinaryConst_mul_sqrt_eq_prod {q : ℕ} (hq : 1 ≤ q) :
    ModularForm.mullerBinaryConst q * Real.sqrt ((q : ℝ) / 4) =
      6 * ∏ p ∈ q.primeFactors, mullerNormLocal p (q.factorization p) := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq_fac : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) ^ (q.factorization p) := by
    have h1 := (Nat.prod_factorization_pow_eq_self hq0).symm
    rw [Finsupp.prod, Nat.support_factorization] at h1; exact_mod_cast h1
  have hq_sqrt :
      Real.sqrt (q : ℝ) = ∏ p ∈ q.primeFactors, Real.sqrt ((p : ℝ) ^ (q.factorization p)) := by
    rw [hq_fac, Real.sqrt_prod _ fun p _ ↦ by positivity]
  have hq_div4 : Real.sqrt ((q : ℝ) / 4) = Real.sqrt (q : ℝ) / 2 := by
    rw [Real.sqrt_div hq_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmul : ModularForm.mullerBinaryConst q * Real.sqrt ((q : ℝ) / 4) =
      6 * (ModularForm.mullerFactor q / Real.sqrt (q : ℝ)) *
        ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹ := by
    rw [ModularForm.mullerBinaryConst_def, hq_div4]
    have hsne : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
    have hdiv : Real.sqrt (q : ℝ) / (q : ℝ) = (Real.sqrt (q : ℝ))⁻¹ :=
      (div_eq_iff hq_pos.ne').mpr <| by
        calc Real.sqrt (q : ℝ) = (Real.sqrt (q : ℝ))⁻¹ * (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) :=
              (inv_mul_cancel_left₀ hsne _).symm
          _ = (Real.sqrt (q : ℝ))⁻¹ * (q : ℝ) := by rw [Real.mul_self_sqrt hq_pos.le]
    calc 12 * (ModularForm.mullerFactor q / (q : ℝ)) *
          (∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹) * (Real.sqrt (q : ℝ) / 2)
        = 6 * (ModularForm.mullerFactor q * (Real.sqrt (q : ℝ) / (q : ℝ))) *
            ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹ := by ring
      _ = 6 * (ModularForm.mullerFactor q / Real.sqrt (q : ℝ)) *
            ∏ p ∈ q.primeFactors, (1 + 1 / (p : ℝ))⁻¹ := by rw [hdiv, div_eq_mul_inv]
  rw [hmul, ModularForm.mullerFactor_def, ite_eq_right hq0, hq_sqrt,
    ← Finset.prod_div_distrib, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun p hp ↦ ?_
  have he : q.factorization p ≠ 0 :=
    ((Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq0
      (Nat.dvd_of_mem_primeFactors hp)).ne'
  simp [mullerNormLocal, he]

private theorem mullerNormLocal_nonneg {p e : ℕ} (hp : p.Prime) : 0 ≤ mullerNormLocal p e := by
  by_cases he : e = 0; · simp [mullerNormLocal, he]
  rw [mullerNormLocal, ite_eq_right he]
  have hfac : 0 < ModularForm.mullerLocalFactor p e := by
    rw [ModularForm.mullerLocalFactor_def, ite_eq_right he]
    split_ifs with hp2 h1 h2
    · norm_num
    · norm_num
    · linarith [show (3 : ℝ) ≤ e by exact_mod_cast (by omega : 3 ≤ e)]
    · have : (1 : ℝ) ≤ e := by exact_mod_cast (by omega : 1 ≤ e)
      have h1p : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hp.one_le) (by positivity)
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - 1 / (p : ℝ)) (by linarith : 0 ≤ (e : ℝ) - 1)]
  positivity

private theorem mullerNormLocal_three_one : mullerNormLocal 3 1 = Real.sqrt 3 / 2 := by
  rw [mullerNormLocal, ite_eq_right one_ne_zero, ModularForm.mullerLocalFactor_def,
    ite_eq_right one_ne_zero, ite_eq_right (by decide : (3 : ℕ) ≠ 2)]
  push_cast; simp only [sub_self, mul_zero, add_zero, pow_one]
  field_simp [(by positivity : Real.sqrt 3 ≠ 0)]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private theorem mullerNormLocal_three_two : mullerNormLocal 3 2 = 2 / 3 := by
  rw [mullerNormLocal, ite_eq_right (by decide : 2 ≠ 0), ModularForm.mullerLocalFactor_def,
    ite_eq_right (by decide : 2 ≠ 0), ite_eq_right (by decide : (3 : ℕ) ≠ 2)]
  push_cast; rw [Real.sqrt_sq (by norm_num)]; norm_num

private theorem mullerNormLocal_five_one : mullerNormLocal 5 1 = Real.sqrt 5 / 3 := by
  rw [mullerNormLocal, ite_eq_right one_ne_zero, ModularForm.mullerLocalFactor_def,
    ite_eq_right one_ne_zero, ite_eq_right (by decide : (5 : ℕ) ≠ 2)]
  push_cast; simp only [sub_self, mul_zero, add_zero, pow_one]
  field_simp [(by positivity : Real.sqrt 5 ≠ 0)]
  linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

private theorem mullerNormLocal_two_two : mullerNormLocal 2 2 = 2 / 3 := by
  rw [mullerNormLocal, ite_eq_right (by decide : 2 ≠ 0), ModularForm.mullerLocalFactor_def,
    ite_eq_right (by decide : 2 ≠ 0), ite_eq_left rfl, ite_eq_right (by decide : 2 ≠ 1),
    ite_eq_left rfl]
  push_cast; rw [Real.sqrt_sq (by norm_num)]; norm_num

private theorem mullerNormLocal_two_lt_two_thirds {e : ℕ} (he : 1 ≤ e) (hne2 : e ≠ 2) :
    mullerNormLocal 2 e < 2 / 3 := by
  rw [mullerNormLocal, ite_eq_right (by omega), ModularForm.mullerLocalFactor_def,
    ite_eq_right (by omega), ite_eq_left rfl, show (1 + 1 / ((2 : ℕ) : ℝ))⁻¹ = 2 / 3 by norm_num]
  rcases eq_or_lt_of_le he with rfl | he2
  · simp only [↓reduceIte, Nat.cast_ofNat, pow_one, div_eq_mul_inv, one_mul]
    have hs : 1 < Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith [inv_lt_one_of_one_lt₀ hs]
  · have he3 : 3 ≤ e := by omega
    simp only [show e ≠ 1 by omega, hne2, ↓reduceIte, Nat.cast_ofNat]
    have hind : ∀ n : ℕ, 4 ≤ n → ((n : ℝ) - 1) ^ 2 < (2 : ℝ) ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
        calc (((k + 1 : ℕ) : ℝ) - 1) ^ 2 = (k : ℝ) ^ 2 := by push_cast; ring
          _ ≤ 2 * ((k : ℝ) - 1) ^ 2 := by nlinarith
          _ < 2 * (2 : ℝ) ^ k := mul_lt_mul_of_pos_left ih (by norm_num)
          _ = (2 : ℝ) ^ (k + 1) := by rw [pow_succ']
    have hlt : ((e : ℝ) - 1) < Real.sqrt ((2 : ℝ) ^ e) := by
      have hsq : ((e : ℝ) - 1) ^ 2 < Real.sqrt ((2 : ℝ) ^ e) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        rcases eq_or_lt_of_le he3 with rfl | he4
        · norm_num
        · exact hind e he4
      nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ e)]
    linarith [(div_lt_one (Real.sqrt_pos.mpr (by positivity))).mpr hlt]

private theorem mullerNormLocal_two_le_two_thirds {e : ℕ} (he : 1 ≤ e) :
    mullerNormLocal 2 e ≤ 2 / 3 := by
  by_cases h2 : e = 2
  · rw [h2, mullerNormLocal_two_two]
  · exact (mullerNormLocal_two_lt_two_thirds he h2).le

private theorem mullerNormLocal_odd_lt_two_thirds {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) (hne31 : ¬ (p = 3 ∧ e = 1)) (hne51 : ¬ (p = 5 ∧ e = 1))
    (hne32 : ¬ (p = 3 ∧ e = 2)) :
    mullerNormLocal p e < 2 / 3 := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hden_pos : 0 < Real.sqrt ((p : ℝ) ^ e) * (1 + 1 / (p : ℝ)) := by positivity
  rw [mullerNormLocal, ite_eq_right (by omega), div_eq_mul_inv, mul_assoc, ← mul_inv,
    ← div_eq_mul_inv, div_lt_iff₀ hden_pos, ModularForm.mullerLocalFactor_def,
    ite_eq_right (by omega), ite_eq_right hp2]
  rcases eq_or_lt_of_le he with rfl | he2
  · have hp7R : (7 : ℝ) ≤ p := by
      exact_mod_cast (by
        have : p ≠ 3 := fun h ↦ hne31 ⟨h, rfl⟩
        have : p ≠ 5 := fun h ↦ hne51 ⟨h, rfl⟩
        have : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
        have : p ≠ 6 := fun h ↦ by subst h; exact absurd hp (by decide)
        omega : 7 ≤ p)
    simp only [Nat.cast_one, sub_self, mul_zero, add_zero, pow_one]
    have hsq : (2 : ℝ) ^ 2 < (2 / 3 * (Real.sqrt (p : ℝ) * (1 + 1 / (p : ℝ)))) ^ 2 := by
      have hmul : (Real.sqrt (p : ℝ) * (1 + 1 / (p : ℝ))) ^ 2 = ((p : ℝ) + 1) ^ 2 / (p : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hp_pos.le]; field_simp [hp_pos.ne']
      rw [mul_pow, hmul, show (2 / 3 : ℝ) ^ 2 * (((p : ℝ) + 1) ^ 2 / (p : ℝ)) =
          4 * ((p : ℝ) + 1) ^ 2 / (9 * (p : ℝ)) by ring, lt_div_iff₀ (by positivity)]
      nlinarith
    have hrhs_nn : 0 ≤ 2 / 3 * (Real.sqrt (p : ℝ) * (1 + 1 / (p : ℝ))) := by positivity
    nlinarith [sq_nonneg (2 - 2 / 3 * (Real.sqrt (p : ℝ) * (1 + 1 / (p : ℝ))))]
  · have hnum_le : 2 + (1 - 1 / (p : ℝ)) * ((e : ℝ) - 1) ≤ (e : ℝ) + 1 := by
      have : 0 ≤ (1 / (p : ℝ)) * ((e : ℝ) - 1) :=
        mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast he))
      linarith
    have hbase : 9 * ((e : ℝ) + 1) ^ 2 < 4 * (p : ℝ) ^ e * (1 + 1 / (p : ℝ)) ^ 2 := by
      rcases eq_or_lt_of_le (show 2 ≤ e from he2) with rfl | he3
      · have hp5R : (5 : ℝ) ≤ p := by
          exact_mod_cast (by
            have : p ≠ 3 := fun h ↦ hne32 ⟨h, rfl⟩
            have : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
            omega : 5 ≤ p)
        have hge1 : (1 : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ 2 := by
          have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
          nlinarith
        have h1 : (81 : ℝ) < 4 * (p : ℝ) ^ 2 := by nlinarith
        have h2 : (81 : ℝ) < 4 * (p : ℝ) ^ 2 * (1 + 1 / (p : ℝ)) ^ 2 := by nlinarith
        push_cast; linarith
      · have hind : ∀ n : ℕ, 3 ≤ n →
            9 * ((n : ℝ) + 1) ^ 2 < 4 * (p : ℝ) ^ n * (1 + 1 / (p : ℝ)) ^ 2 := by
          intro n hn
          have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
          induction n, hn using Nat.le_induction with
          | base =>
            have hge1 : (1 : ℝ) < (1 + 1 / (p : ℝ)) ^ 2 := by
              have : (0 : ℝ) < 1 / (p : ℝ) := by positivity
              nlinarith
            rcases eq_or_lt_of_le hp3 with rfl | hp4
            · have h27 : (144 : ℝ) < 4 * (3 : ℝ) ^ 3 * (1 + 1 / (3 : ℝ)) ^ 2 := by norm_num
              push_cast; linarith
            · have hpne4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
              have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
              have h1 : (144 : ℝ) < 4 * (p : ℝ) ^ 3 := by
                linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hp5R 3]
              have h2 : (144 : ℝ) < 4 * (p : ℝ) ^ 3 * (1 + 1 / (p : ℝ)) ^ 2 := by nlinarith
              push_cast; linarith
          | succ k hk ih =>
            have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
            calc 9 * (((k + 1 : ℕ) : ℝ) + 1) ^ 2 = 9 * ((k : ℝ) + 2) ^ 2 := by push_cast; ring
              _ ≤ 3 * (9 * ((k : ℝ) + 1) ^ 2) := by nlinarith
              _ ≤ (p : ℝ) * (9 * ((k : ℝ) + 1) ^ 2) := by nlinarith
              _ < (p : ℝ) * (4 * (p : ℝ) ^ k * (1 + 1 / (p : ℝ)) ^ 2) :=
                  mul_lt_mul_of_pos_left ih hp_pos
              _ = 4 * (p : ℝ) ^ (k + 1) * (1 + 1 / (p : ℝ)) ^ 2 := by rw [pow_succ']; ring
        exact hind e he3
    have hsq : ((e : ℝ) + 1) ^ 2 <
        (2 / 3 * (Real.sqrt ((p : ℝ) ^ e) * (1 + 1 / (p : ℝ)))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; linarith
    have hrhs_nn : 0 ≤ 2 / 3 * (Real.sqrt ((p : ℝ) ^ e) * (1 + 1 / (p : ℝ))) := by positivity
    exact hnum_le.trans_lt (by
      nlinarith [sq_nonneg ((e : ℝ) + 1 - 2 / 3 * (Real.sqrt ((p : ℝ) ^ e) * (1 + 1 / (p : ℝ))))])

private theorem mullerNormLocal_le_sqrt_three_div_two {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    mullerNormLocal p e ≤ Real.sqrt 3 / 2 := by
  have h23 : (2 / 3 : ℝ) ≤ Real.sqrt 3 / 2 := by
    have hsq : (2 / 3 : ℝ) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  by_cases hp2 : p = 2
  · subst hp2; exact (mullerNormLocal_two_le_two_thirds he).trans h23
  · by_cases h31 : p = 3 ∧ e = 1
    · rcases h31 with ⟨rfl, rfl⟩; rw [mullerNormLocal_three_one]
    · by_cases h51 : p = 5 ∧ e = 1
      · rcases h51 with ⟨rfl, rfl⟩; rw [mullerNormLocal_five_one]
        have hsq : (Real.sqrt 5 / 3) ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
          rw [div_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 5, Real.sqrt_nonneg 3]
      · by_cases h32 : p = 3 ∧ e = 2
        · rcases h32 with ⟨rfl, rfl⟩; rw [mullerNormLocal_three_two]; exact h23
        · exact (mullerNormLocal_odd_lt_two_thirds hp hp2 he h31 h51 h32).le.trans h23

private theorem mullerNormLocal_lt_one {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    mullerNormLocal p e < 1 := by
  refine (mullerNormLocal_le_sqrt_three_div_two hp he).trans_lt ?_
  have hsq : (Real.sqrt 3 / 2) ^ 2 < 1 ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 3]

private theorem prod_le_one_real {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    nlinarith [h0 a (Finset.mem_insert_self a s), h1 a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))]

/-- Sharp global bound on W. Müller's covolume-normalized constant: for every positive integer
discriminant `-q` (`q ≥ 3`, `q ≡ 0, 3 (mod 4)`) with `q ≠ 3` and `q ≠ 4`,
`mullerBinaryConst q * √(q / 4) < 4`. -/
theorem mullerBinaryConst_mul_sqrt_lt_four {q : ℕ} (hq : 3 ≤ q) (hmod : q % 4 = 0 ∨ q % 4 = 3)
    (hne3 : q ≠ 3) (hne4 : q ≠ 4) :
    ModularForm.mullerBinaryConst q * Real.sqrt ((q : ℝ) / 4) < 4 := by
  have hq0 : q ≠ 0 := by omega
  rw [mullerBinaryConst_mul_sqrt_eq_prod (by omega)]
  suffices hprod : ∏ p ∈ q.primeFactors, mullerNormLocal p (q.factorization p) < 2 / 3 by linarith
  have hmem_pos (p : ℕ) (hp : p ∈ q.primeFactors) : 1 ≤ q.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hq0 (Nat.dvd_of_mem_primeFactors hp)
  have hle_single (p₀ : ℕ) (hp₀ : p₀ ∈ q.primeFactors) :
      ∏ p ∈ q.primeFactors, mullerNormLocal p (q.factorization p) ≤
        mullerNormLocal p₀ (q.factorization p₀) := by
    rw [← Finset.mul_prod_erase _ _ hp₀]
    have hrest : ∏ p ∈ q.primeFactors.erase p₀, mullerNormLocal p (q.factorization p) ≤ 1 :=
      prod_le_one_real (fun p hp ↦ mullerNormLocal_nonneg (e := q.factorization p)
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))) fun p hp ↦
          (mullerNormLocal_lt_one (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
            (hmem_pos p (Finset.mem_of_mem_erase hp))).le
    nlinarith [mullerNormLocal_nonneg (e := q.factorization p₀) (Nat.prime_of_mem_primeFactors hp₀)]
  have hle_pair (p₁ p₂ : ℕ) (hp₁ : p₁ ∈ q.primeFactors) (hp₂ : p₂ ∈ q.primeFactors)
      (hne : p₁ ≠ p₂) :
      ∏ p ∈ q.primeFactors, mullerNormLocal p (q.factorization p) ≤
        mullerNormLocal p₁ (q.factorization p₁) * mullerNormLocal p₂ (q.factorization p₂) := by
    have hp₂' : p₂ ∈ q.primeFactors.erase p₁ := Finset.mem_erase.mpr ⟨hne.symm, hp₂⟩
    rw [← Finset.mul_prod_erase _ _ hp₁, ← Finset.mul_prod_erase _ _ hp₂', ← mul_assoc]
    have hrest : ∏ p ∈ (q.primeFactors.erase p₁).erase p₂,
        mullerNormLocal p (q.factorization p) ≤ 1 :=
      prod_le_one_real (fun p hp ↦ mullerNormLocal_nonneg (e := q.factorization p)
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))))
        fun p hp ↦ (mullerNormLocal_lt_one (Nat.prime_of_mem_primeFactors
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))
          (hmem_pos p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)))).le
    nlinarith [mul_nonneg
      (mullerNormLocal_nonneg (e := q.factorization p₁) (Nat.prime_of_mem_primeFactors hp₁))
      (mullerNormLocal_nonneg (e := q.factorization p₂) (Nat.prime_of_mem_primeFactors hp₂))]
  by_cases hcard : 2 ≤ q.primeFactors.card
  · by_cases h2 : 2 ∈ q.primeFactors
    · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem h2]; omega :
        0 < (q.primeFactors.erase 2).card)
      obtain ⟨hpne2, hpq⟩ := Finset.mem_erase.mp hp
      nlinarith [hle_pair 2 p h2 hpq hpne2.symm, mullerNormLocal_two_le_two_thirds (hmem_pos 2 h2),
        mullerNormLocal_lt_one (Nat.prime_of_mem_primeFactors hpq) (hmem_pos p hpq),
        mullerNormLocal_nonneg (e := q.factorization 2) Nat.prime_two,
        mullerNormLocal_nonneg (e := q.factorization p) (Nat.prime_of_mem_primeFactors hpq)]
    · by_cases hbad : ∃ p ∈ q.primeFactors, mullerNormLocal p (q.factorization p) < 2 / 3
      · obtain ⟨p, hp, hlt⟩ := hbad; exact (hle_single p hp).trans_lt hlt
      · push Not at hbad
        obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < q.primeFactors.card)
        have hclass (p : ℕ) (hp : p ∈ q.primeFactors) :
            (p = 3 ∧ q.factorization p = 1) ∨ (p = 5 ∧ q.factorization p = 1) ∨
              (p = 3 ∧ q.factorization p = 2) := by
          by_contra hnot
          exact absurd (mullerNormLocal_odd_lt_two_thirds (Nat.prime_of_mem_primeFactors hp)
            (fun h ↦ h2 (h ▸ hp)) (hmem_pos p hp)
            (fun h ↦ hnot (Or.inl h)) (fun h ↦ hnot (Or.inr (Or.inl h)))
            (fun h ↦ hnot (Or.inr (Or.inr h)))) (not_lt.mpr (hbad p hp))
        have h35 : Real.sqrt 3 / 2 * (Real.sqrt 5 / 3) < 2 / 3 := by
          have : (Real.sqrt 3 / 2 * (Real.sqrt 5 / 3)) ^ 2 < (2 / 3 : ℝ) ^ 2 := by
            rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by norm_num),
              Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 3, Real.sqrt_nonneg 5]
        have h25 : (2 / 3 : ℝ) * (Real.sqrt 5 / 3) < 2 / 3 := by
          have : (Real.sqrt 5 / 3) ^ 2 < 1 ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 5]
        have hprod_bound : mullerNormLocal p₁ (q.factorization p₁) *
            mullerNormLocal p₂ (q.factorization p₂) < 2 / 3 := by
          rcases hclass p₁ hp₁ with ⟨rfl, he1⟩ | ⟨rfl, he1⟩ | ⟨rfl, he1⟩ <;>
          rcases hclass p₂ hp₂ with ⟨rfl, he2⟩ | ⟨rfl, he2⟩ | ⟨rfl, he2⟩ <;>
          try exact absurd rfl hne
          · rw [he1, he2, mullerNormLocal_three_one, mullerNormLocal_five_one]; exact h35
          · rw [he1, he2, mullerNormLocal_five_one, mullerNormLocal_three_one, mul_comm]; exact h35
          · rw [he1, he2, mullerNormLocal_five_one, mullerNormLocal_three_two, mul_comm]; exact h25
          · rw [he1, he2, mullerNormLocal_three_two, mullerNormLocal_five_one]; exact h25
        exact (hle_pair p₁ p₂ hp₁ hp₂ hne).trans_lt hprod_bound
  · have hcard1 : q.primeFactors.card = 1 := by
      have hpos : 0 < q.primeFactors.card :=
        Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 2 ≤ q))
      omega
    obtain ⟨p, hpf⟩ := Finset.card_eq_one.mp hcard1
    have hp_mem : p ∈ q.primeFactors := hpf ▸ Finset.mem_singleton_self p
    have he1 := hmem_pos p hp_mem
    have hq_eq : q = p ^ q.factorization p := by
      have hfac := Nat.prod_factorization_pow_eq_self hq0
      rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at hfac
      exact hfac.symm
    rw [hpf, Finset.prod_singleton]
    by_cases hp2 : p = 2
    · subst hp2
      exact mullerNormLocal_two_lt_two_thirds he1 (fun he ↦ hne4 (by rw [hq_eq, he]; norm_num))
    · exact mullerNormLocal_odd_lt_two_thirds (Nat.prime_of_mem_primeFactors hp_mem) hp2 he1
        (by rintro ⟨rfl, he⟩; exact hne3 (by rw [hq_eq, he, pow_one]))
        (by rintro ⟨rfl, he⟩; rw [hq_eq, he, pow_one] at hmod; omega)
        (by rintro ⟨rfl, he⟩; rw [hq_eq, he] at hmod; omega)

private theorem eventually_lt_of_isBigO_log {f g : ℝ → ℝ} {A B : ℝ} (hAB : A < B)
    (hf : (fun N ↦ f N - A * N * Real.log N) =O[Filter.atTop] (fun N ↦ N))
    (hg : (fun N ↦ g N - B * N * Real.log N) =O[Filter.atTop] (fun N ↦ N)) :
    ∀ᶠ N : ℝ in Filter.atTop, f N < g N := by
  obtain ⟨C₁, hC₁⟩ := Asymptotics.isBigO_iff.mp hf
  obtain ⟨C₂, hC₂⟩ := Asymptotics.isBigO_iff.mp hg
  have hlog : ∀ᶠ N : ℝ in Filter.atTop, (|C₁| + |C₂| + 1) / (B - A) < Real.log N :=
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hC₁, hC₂, hlog, eventually_gt_atTop (0 : ℝ)] with N h1 h2 hln hN
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hN.le] at h1 h2
  have h1' : f N - A * N * Real.log N ≤ |C₁| * N :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) hN.le))
  have h2' : -(g N - B * N * Real.log N) ≤ |C₂| * N :=
    (neg_le_abs _).trans (h2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) hN.le))
  have hgap : (|C₁| + |C₂| + 1) < (B - A) * Real.log N := by
    rw [mul_comm]; exact (div_lt_iff₀ (sub_pos.mpr hAB)).mp hln
  nlinarith

private theorem isBigO_imagQuadPointwiseEnergy_two {D : ℤ} (hD : D < 0) :
    let q := (-(imagQuadNormForm D).discrim).natAbs
    (fun N : ℝ ↦ (imagQuadPointwiseEnergy D 2 N : ℝ) -
        (ModularForm.mullerBinaryConst q * Real.sqrt ((q : ℝ) / 4)) * N * Real.log N)
      =O[Filter.atTop] (fun N : ℝ ↦ N) := by
  intro q
  have hdisc_neg := discrim_imagQuadNormForm_neg hD
  have hscaled := isBigO_comp_div_sub_log (sq_pos_of_pos (imagQuadScale_pos hD))
    (TauCeti.BinaryQuadraticForm.muller_reprCount_sq_sum_Icc_zero
      (f := imagQuadNormForm D) (by simp) hdisc_neg (isPrimitive_imagQuadNormForm D))
  have hqR : (q : ℝ) = (-(imagQuadNormForm D).discrim : ℝ) := by
    have hqZ : (q : ℤ) = -(imagQuadNormForm D).discrim := Int.natAbs_of_nonneg (by omega)
    exact_mod_cast hqZ
  have hconst : ModularForm.mullerBinaryConst (-(imagQuadNormForm D).discrim).natAbs /
      imagQuadScale D ^ 2 = ModularForm.mullerBinaryConst q * Real.sqrt ((q : ℝ) / 4) := by
    change ModularForm.mullerBinaryConst q / imagQuadScale D ^ 2 = _
    have hs4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [imagQuadScale_sq hD, ← hqR, Real.sqrt_div (Nat.cast_nonneg q), hs4]; field_simp
  refine hscaled.congr' ?_ EventuallyEq.rfl
  filter_upwards with N
  simp only [imagQuadPointwiseEnergy_def, hconst, Nat.cast_sum, Nat.cast_pow]

/-- For every negative integer `D` (in particular, every squarefree negative `D`) with
`D ≡ 1 (mod 4)` and `D ≠ -3`, $E_{D, 2}(N) < E_{-3, 2}(N)$ for all sufficiently large `N`. -/
theorem imagQuadPointwiseEnergy_lt_neg_three {D : ℤ} (hD : D < 0) (hmod : D % 4 = 1)
    (hne : D ≠ -3) :
    ∀ᶠ N : ℝ in Filter.atTop, imagQuadPointwiseEnergy D 2 N < imagQuadPointwiseEnergy (-3) 2 N := by
  set q := (-(imagQuadNormForm D).discrim).natAbs
  have hdisc : (imagQuadNormForm D).discrim = D := by
    rw [discrim_imagQuadNormForm, ite_eq_left hmod]
  have hq_val : (q : ℤ) = -D := by dsimp [q]; rw [hdisc]; exact Int.natAbs_of_nonneg (by omega)
  have hlt := (mullerBinaryConst_mul_sqrt_lt_four (q := q) (by omega) (Or.inr (by omega))
    (by omega) (by omega)).trans four_lt_three_mul_sqrt_three
  filter_upwards [eventually_lt_of_isBigO_log hlt (isBigO_imagQuadPointwiseEnergy_two hD)
    isBigO_imagQuadPointwiseEnergy_neg_three_sub] with N hN
  exact_mod_cast hN

/-- For every negative integer `D` (in particular, every squarefree negative `D`) with
`D ≢ 1 (mod 4)` and `D ≠ -1`, $E_{D, 2}(N) < E_{-1, 2}(N)$ for all sufficiently large `N`. -/
theorem imagQuadPointwiseEnergy_lt_neg_one {D : ℤ} (hD : D < 0) (hmod : D % 4 ≠ 1)
    (hne : D ≠ -1) :
    ∀ᶠ N : ℝ in Filter.atTop, imagQuadPointwiseEnergy D 2 N < imagQuadPointwiseEnergy (-1) 2 N := by
  set q := (-(imagQuadNormForm D).discrim).natAbs
  have hdisc : (imagQuadNormForm D).discrim = 4 * D := by
    rw [discrim_imagQuadNormForm, ite_eq_right hmod]
  have hq_val : (q : ℤ) = -4 * D := by
    dsimp [q]; rw [hdisc]; linarith [Int.natAbs_of_nonneg (by omega : 0 ≤ -(4 * D))]
  have hlt := mullerBinaryConst_mul_sqrt_lt_four (q := q) (by omega) (Or.inl (by omega))
    (by omega) (by omega)
  filter_upwards [eventually_lt_of_isBigO_log hlt (isBigO_imagQuadPointwiseEnergy_two hD)
    isBigO_imagQuadPointwiseEnergy_neg_one_sub] with N hN
  exact_mod_cast hN

private theorem exists_isometry_hexagonalLattice_of_form_eq
    {L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))} [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Basis (Fin 2) ℤ L)
    (hnorm : ∀ x y : ℤ,
      ‖x • (b 0 : EuclideanSpace ℝ (Fin 2)) + y • (b 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (2 / Real.sqrt 3) * (((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).eval x y : ℤ) : ℝ)) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      L = ZLattice.comap ℝ hexagonalLattice e.toLinearEquiv.toLinearMap := by
  let B₁ := b.ofZLatticeBasis ℝ L
  let B₂ := hexagonalLatticeBasis.ofZLatticeBasis ℝ hexagonalLattice
  have hB₁ (i : Fin 2) : B₁ i = (b i : EuclideanSpace ℝ (Fin 2)) := b.ofZLatticeBasis_apply ℝ L i
  have hB₂ (i : Fin 2) : B₂ i = (hexagonalLatticeBasis i : EuclideanSpace ℝ (Fin 2)) :=
    hexagonalLatticeBasis.ofZLatticeBasis_apply ℝ hexagonalLattice i
  let equiv : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := B₁.equiv B₂ (Equiv.refl _)
  have hhex (x y : ℤ) :
      ‖x • (hexagonalLatticeBasis 0 : EuclideanSpace ℝ (Fin 2)) +
          y • (hexagonalLatticeBasis 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
        (2 / Real.sqrt 3) * (((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).eval x y : ℤ) : ℝ) := by
    rw [norm_sq_hexagonalLatticeBasis, TauCeti.BinaryQuadraticForm.eval_def]; push_cast; ring
  have hnorm_real (u v : EuclideanSpace ℝ (Fin 2))
      (hZ : ∀ x y : ℤ, ‖x • u + y • v‖ ^ 2 =
        (2 / Real.sqrt 3) * (((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).eval x y : ℤ) : ℝ))
      (x y : ℝ) : ‖x • u + y • v‖ ^ 2 = (2 / Real.sqrt 3) * (x ^ 2 + x * y + y ^ 2) := by
    have h10 := hZ 1 0; have h01 := hZ 0 1; have h11 := hZ 1 1
    simp only [one_smul, zero_smul, add_zero, zero_add, TauCeti.BinaryQuadraticForm.eval_def]
      at h10 h01 h11
    push_cast at h10 h01 h11
    have hinner : 2 * inner ℝ u v = 2 / Real.sqrt 3 := by linarith [norm_add_sq_real u v]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    nlinarith [sq_abs x, sq_abs y, sq_nonneg (x - y)]
  have he_norm (v : EuclideanSpace ℝ (Fin 2)) : ‖equiv v‖ = ‖v‖ := by
    have hv : v = B₁.repr v 0 • B₁ 0 + B₁.repr v 1 • B₁ 1 := by
      conv_lhs => rw [← B₁.sum_repr v, Fin.sum_univ_two]
    have hev : equiv v = B₁.repr v 0 • B₂ 0 + B₁.repr v 1 • B₂ 1 := by
      conv_lhs => rw [hv]; simp [equiv, map_add, map_smul]
    have hsq : ‖equiv v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [hev, hB₂ 0, hB₂ 1, hnorm_real _ _ hhex]
      conv_rhs => rw [hv, hB₁ 0, hB₁ 1, hnorm_real _ _ hnorm]
    nlinarith [norm_nonneg (equiv v), norm_nonneg v]
  refine ⟨{ equiv with norm_map' := he_norm }, ?_⟩
  ext v; rw [ZLattice.mem_comap]; constructor
  · intro hv
    have hv_eq : v = b.repr ⟨v, hv⟩ 0 • B₁ 0 + b.repr ⟨v, hv⟩ 1 • B₁ 1 := by
      conv_lhs => rw [← Subtype.coe_mk v hv, ← b.sum_repr ⟨v, hv⟩, Fin.sum_univ_two]
      simp [hB₁]
    change equiv v ∈ hexagonalLattice
    rw [hv_eq, map_add, map_zsmul, map_zsmul]
    simp only [equiv, Basis.equiv_apply, Equiv.refl_apply, hB₂]
    exact add_mem (zsmul_mem (hexagonalLatticeBasis 0).2 _)
      (zsmul_mem (hexagonalLatticeBasis 1).2 _)
  · intro hv
    let x := hexagonalLatticeBasis.repr ⟨equiv v, hv⟩ 0
    let y := hexagonalLatticeBasis.repr ⟨equiv v, hv⟩ 1
    have hev : equiv v = x • B₂ 0 + y • B₂ 1 := by
      have h := congrArg (Subtype.val : hexagonalLattice → EuclideanSpace ℝ (Fin 2))
        (hexagonalLatticeBasis.sum_repr ⟨equiv v, hv⟩)
      rw [Fin.sum_univ_two] at h; simpa [x, y, hB₂] using h.symm
    have hv_eq : v = x • B₁ 0 + y • B₁ 1 := equiv.injective <| by
      rw [hev, map_add, map_zsmul, map_zsmul]; simp [equiv, Equiv.refl_apply]
    rw [hv_eq, hB₁ 0, hB₁ 1]; exact add_mem (zsmul_mem (b 0).2 _) (zsmul_mem (b 1).2 _)

private theorem exists_sl2_smul_eq_one_one_one {f : TauCeti.BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hD : f.discrim = -3) :
    ∃ γ : SL(2, ℤ), γ • f = ⟨1, 1, 1⟩ := by
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  let fp : TauCeti.BinaryQuadraticForm.posDef 3 := ⟨f, by simpa [hD] using ha⟩
  obtain ⟨γ, hred⟩ := TauCeti.BinaryQuadraticForm.exists_smul_isReducedForm fp
  refine ⟨γ, ?_⟩
  have hmem := TauCeti.BinaryQuadraticForm.mem_posDef.mp (γ • fp).2
  have hdisc : (γ • fp).1.discrim = -3 := by simpa using hmem.1
  have ha' : 0 < (γ • fp).1.a := hmem.2
  obtain ⟨hba, hac, hsign⟩ := hred
  have hdisc' : (γ • fp).1.b ^ 2 - 4 * (γ • fp).1.a * (γ • fp).1.c = -3 := by
    simpa [TauCeti.BinaryQuadraticForm.discrim_def, _root_.discrim] using hdisc
  have h3ac : 3 * (γ • fp).1.a ^ 2 ≤ 3 := by
    have hbb : (γ • fp).1.b ^ 2 ≤ (γ • fp).1.a ^ 2 := by
      have : |(γ • fp).1.b| ≤ (γ • fp).1.a := hba
      nlinarith [abs_nonneg (γ • fp).1.b, le_abs_self (γ • fp).1.b, neg_le_abs (γ • fp).1.b]
    nlinarith
  have ha1 : (γ • fp).1.a = 1 := by nlinarith
  have hb1 : (γ • fp).1.b = 1 := by
    have h1 : |(γ • fp).1.b| ≤ 1 := by rw [← ha1]; exact hba
    have h2 : (γ • fp).1.b ^ 2 - 4 * (γ • fp).1.c = -3 := by rw [ha1] at hdisc'; linarith
    rcases (by rcases abs_le.mp h1; omega :
      (γ • fp).1.b = -1 ∨ (γ • fp).1.b = 0 ∨ (γ • fp).1.b = 1) with hb | hb | hb
    · exfalso; have hpos : 0 ≤ (γ • fp).1.b := hsign (Or.inl (by rw [hb, ha1]; norm_num)); omega
    · exfalso; rw [hb] at h2; omega
    · exact hb
  have hc1 : (γ • fp).1.c = 1 := by rw [ha1, hb1] at hdisc'; linarith
  change (γ • fp).1 = ⟨1, 1, 1⟩
  ext <;> first | exact ha1 | exact hb1 | exact hc1

/-- **Hexagonal Maximization at `k = 2`**: for every covolume-`1` planar lattice `L ⊆ ℝ²` not
linearly isometric to the covolume-`1` hexagonal lattice `hexagonalLattice`,
`pointwiseDistanceEnergy L 2 N < pointwiseDistanceEnergy hexagonalLattice 2 N` for all sufficiently
large `N`. -/
theorem pointwiseDistanceEnergy_two_lt_hexagonalLattice
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hcov : ZLattice.covolume L = 1)
    (hne : ¬ ∃ e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      L = ZLattice.comap ℝ hexagonalLattice e.toLinearEquiv.toLinearMap) :
    ∀ᶠ N : ℝ in Filter.atTop,
      pointwiseDistanceEnergy L 2 N < pointwiseDistanceEnergy hexagonalLattice 2 N := by
  have hhex_asymp : (fun N : ℝ ↦ (pointwiseDistanceEnergy hexagonalLattice 2 N : ℝ) -
      3 * Real.sqrt 3 * N * Real.log N) =O[Filter.atTop] (fun N : ℝ ↦ N) := by
    refine isBigO_imagQuadPointwiseEnergy_neg_three_sub.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
    have hnormhex (x y : ℤ) :
        ‖x • (hexagonalLatticeBasis 0 : EuclideanSpace ℝ (Fin 2)) +
            y • (hexagonalLatticeBasis 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          (2 / Real.sqrt 3) *
            (((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).eval x y : ℤ) : ℝ) := by
      rw [norm_sq_hexagonalLatticeBasis, TauCeti.BinaryQuadraticForm.eval_def]; push_cast; ring
    rw [pointwiseDistanceEnergy_eq_sum_reprCount_of_basis hexagonalLatticeBasis (by positivity)
      (by decide) (by decide) hnormhex (k := 2) (by decide) hN, imagQuadPointwiseEnergy_def,
      imagQuadNormForm_neg_three, imagQuadScale_neg_three_sq, Nat.cast_sum]
  by_cases hArith : IsArithmeticPlanarLattice L
  · obtain ⟨_, _, b, c, f, hc, ha, hD, hprim, hnorm⟩ :=
      (isArithmeticPlanarLattice_iff_exists_primitive L).mp hArith
    obtain ⟨hcov_sq, _, _⟩ := covolume_sq_and_posDef_of_basis_norm_sq b hc hnorm
    rw [hcov, one_pow] at hcov_sq
    set q : ℕ := (-f.discrim).natAbs
    have hq_val : (q : ℤ) = -f.discrim := Int.natAbs_of_nonneg (by omega)
    have hmod : q % 4 = 0 ∨ q % 4 = 3 := by
      have h := f.discrim_emod_four_eq_zero_or_one; omega
    have hqR : (q : ℝ) = (-f.discrim : ℝ) := by exact_mod_cast hq_val
    have hc_eq : c = 2 / Real.sqrt (q : ℝ) := by
      have h1 : c ^ 2 = 4 / (q : ℝ) := by
        rw [hqR]
        exact eq_div_of_mul_eq (by exact_mod_cast (by omega : -f.discrim ≠ 0)) (by linarith)
      have h2 : (2 / Real.sqrt (q : ℝ)) ^ 2 = 4 / (q : ℝ) := by
        rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]; norm_num
      have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      nlinarith [show 0 < 2 / Real.sqrt (q : ℝ) by positivity]
    have hq_ne3 : q ≠ 3 := by
      intro hq3
      obtain ⟨γ, hγ⟩ := exists_sl2_smul_eq_one_one_one ha (by omega)
      let M : Matrix (Fin 2) (Fin 2) ℤ := !![γ 1 1, -γ 0 1; -γ 1 0, γ 0 0]
      have hM_eq : M = (γ⁻¹ : SL(2, ℤ)).1 := by
        have h := congrArg Subtype.val (SpecialLinearGroup.SL2_inv_expl γ).symm
        ext i j; fin_cases i <;> fin_cases j
        · simpa [M] using congrFun (congrFun h 0) 0
        · simpa [M] using congrFun (congrFun h 0) 1
        · simpa [M] using congrFun (congrFun h 1) 0
        · simpa [M] using congrFun (congrFun h 1) 1
      have hinv1 : Matrix.toLin' M ∘ₗ Matrix.toLin' (γ : SL(2, ℤ)).1 = LinearMap.id := by
        rw [← Matrix.toLin'_mul, hM_eq, ← SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp
      have hinv2 : Matrix.toLin' (γ : SL(2, ℤ)).1 ∘ₗ Matrix.toLin' M = LinearMap.id := by
        rw [← Matrix.toLin'_mul, hM_eq, ← SpecialLinearGroup.coe_mul, mul_inv_cancel]; simp
      let lin : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := LinearEquiv.ofLinearMap
        (Matrix.toLin' M) (Matrix.toLin' (γ : SL(2, ℤ)).1) hinv1 hinv2
      let b' : Basis (Fin 2) ℤ L := b.map ((b.equivFun.trans lin).trans b.equivFun.symm)
      have hb'0 : (b' 0 : EuclideanSpace ℝ (Fin 2)) =
          γ 1 1 • (b 0 : EuclideanSpace ℝ (Fin 2)) +
            (-γ 1 0) • (b 1 : EuclideanSpace ℝ (Fin 2)) := by
        have h : b' 0 = γ 1 1 • b 0 + (-γ 1 0) • b 1 := by
          apply b.repr.injective; ext i; fin_cases i <;>
            simp [b', lin, M, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        simpa using congrArg (Subtype.val : L → EuclideanSpace ℝ (Fin 2)) h
      have hb'1 : (b' 1 : EuclideanSpace ℝ (Fin 2)) =
          (-γ 0 1) • (b 0 : EuclideanSpace ℝ (Fin 2)) +
            γ 0 0 • (b 1 : EuclideanSpace ℝ (Fin 2)) := by
        have h : b' 1 = (-γ 0 1) • b 0 + γ 0 0 • b 1 := by
          apply b.repr.injective; ext i; fin_cases i <;>
            simp [b', lin, M, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
        simpa using congrArg (Subtype.val : L → EuclideanSpace ℝ (Fin 2)) h
      have hnorm' (x y : ℤ) :
          ‖x • (b' 0 : EuclideanSpace ℝ (Fin 2)) + y • (b' 1 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
            (2 / Real.sqrt 3) *
              (((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).eval x y : ℤ) : ℝ) := by
        have hcomb : x • (b' 0 : EuclideanSpace ℝ (Fin 2)) + y • (b' 1 : EuclideanSpace ℝ (Fin 2)) =
            (γ 1 1 * x - γ 0 1 * y) • (b 0 : EuclideanSpace ℝ (Fin 2)) +
              (-γ 1 0 * x + γ 0 0 * y) • (b 1 : EuclideanSpace ℝ (Fin 2)) := by
          rw [hb'0, hb'1]; module
        rw [hcomb, hnorm, ← TauCeti.BinaryQuadraticForm.eval_smul γ f x y, hγ, hc_eq, hq3]
        norm_num
      exact hne (exists_isometry_hexagonalLattice_of_form_eq b' hnorm')
    have hlt : ModularForm.mullerBinaryConst q * Real.sqrt ((q : ℝ) / 4) < 3 * Real.sqrt 3 := by
      by_cases hq4 : q = 4
      · rw [hq4, ModularForm.mullerBinaryConst_four, show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num,
          Real.sqrt_one, mul_one]
        exact four_lt_three_mul_sqrt_three
      · exact (mullerBinaryConst_mul_sqrt_lt_four (by omega) hmod hq_ne3 hq4).trans
          four_lt_three_mul_sqrt_three
    have hscaled := isBigO_comp_div_sub_log hc
      (TauCeti.BinaryQuadraticForm.muller_reprCount_sq_sum_Icc_zero ha hD hprim)
    have hconst : ModularForm.mullerBinaryConst (-f.discrim).natAbs / c =
        ModularForm.mullerBinaryConst q * Real.sqrt ((q : ℝ) / 4) := by
      change ModularForm.mullerBinaryConst q / c = _
      have hs4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hc_eq, Real.sqrt_div (Nat.cast_nonneg q), hs4]; field_simp
    have hL_asymp : (fun N : ℝ ↦ (pointwiseDistanceEnergy L 2 N : ℝ) -
        (ModularForm.mullerBinaryConst q * Real.sqrt ((q : ℝ) / 4)) * N * Real.log N)
        =O[Filter.atTop] (fun N : ℝ ↦ N) := by
      refine hscaled.congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
      rw [pointwiseDistanceEnergy_eq_sum_reprCount_of_basis b hc ha hD hnorm
        (k := 2) (by decide) hN, hconst, Nat.cast_sum]
      simp only [Nat.cast_pow]
    filter_upwards [eventually_lt_of_isBigO_log hlt hL_asymp hhex_asymp] with N hN
    exact_mod_cast hN
  · have hL_O : (fun N : ℝ ↦ (pointwiseDistanceEnergy L 2 N : ℝ) - 0 * N * Real.log N)
        =O[Filter.atTop] (fun N : ℝ ↦ N) := by
      simpa using pointwiseDistanceEnergy_two_isBigO_of_not_isArithmetic hArith
    filter_upwards [eventually_lt_of_isBigO_log (by positivity : (0 : ℝ) < 3 * Real.sqrt 3)
      hL_O hhex_asymp] with N hN
    exact_mod_cast hN

/-- At `k = 0`, the covolume-`1` hexagonal lattice `hexagonalLattice` does NOT maximize
`pointwiseDistanceEnergy L 0 N`; on the contrary, the covolume-`1` lattice
$\mathbb{Z}(2^{-1/8}, 0) \oplus \mathbb{Z}(2^{-1/8}, 2^{1/8})$ satisfies
`pointwiseDistanceEnergy hexagonalLattice 0 N < pointwiseDistanceEnergy L 0 N` for all sufficiently
large `N` (proved under standard Lean axioms). -/
theorem exists_covolume_one_lattice_pointwiseDistanceEnergy_zero_gt_hexagonal :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L),
      ZLattice.covolume L = 1 ∧
      ∀ᶠ N : ℝ in Filter.atTop,
        pointwiseDistanceEnergy hexagonalLattice 0 N < pointwiseDistanceEnergy L 0 N := by
  let a₀ : ℝ := (2 : ℝ) ^ (-(1 / 8 : ℝ))
  have ha₀ : 0 < a₀ := by dsimp [a₀]; positivity
  let L₀ : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := planarUpperTriLattice a₀ a₀
  let _ : DiscreteTopology L₀ := discreteTopology_planarUpperTriLattice ha₀ a₀
  let _ : IsZLattice ℝ L₀ := isZLattice_planarUpperTriLattice ha₀ a₀
  refine ⟨L₀, inferInstance, inferInstance, covolume_planarUpperTriLattice ha₀ a₀, ?_⟩
  have ha0_pow4 : a₀ ^ 4 = (Real.sqrt 2)⁻¹ := by
    dsimp [a₀]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show -(1 / 8 : ℝ) * (4 : ℕ) = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
  have hL0_lower (N : ℝ) (hN : 0 ≤ N) :
      ((⌊Real.sqrt (N / 2) / a₀⌋₊ : ℝ) * (⌊Real.sqrt (N / 2) * a₀⌋₊ : ℝ)) ≤
        (pointwiseDistanceEnergy L₀ 0 N : ℝ) := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[a₀, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / a₀]
    have he0_mem : e₀ ∈ L₀ := by
      dsimp [L₀]; rw [planarUpperTriLattice_def]; exact Submodule.subset_span (Set.mem_insert _ _)
    have he1_mem : e₁ ∈ L₀ := by
      have hsub : (!₂[a₀, 1 / a₀] : EuclideanSpace ℝ (Fin 2)) - e₀ = e₁ := by
        ext i; fin_cases i <;> simp [e₀, e₁]
      rw [← hsub]; dsimp [L₀]; rw [planarUpperTriLattice_def]
      exact sub_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (by rw [← planarUpperTriLattice_def]; exact he0_mem)
    let X := Finset.range ⌊Real.sqrt (N / 2) / a₀⌋₊
    let Y := Finset.range ⌊Real.sqrt (N / 2) * a₀⌋₊
    let φ : ℕ × ℕ → ℝ := fun p ↦ a₀ ^ 2 * (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 / a₀ ^ 2
    have hφ_inj : Function.Injective φ := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
      have h1 : a₀ ^ 4 * (((x₁ : ℤ) ^ 2 - (x₂ : ℤ) ^ 2 : ℤ) : ℝ) =
          (((y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 : ℤ) : ℝ) := by
        have h : a₀ ^ 2 * (x₁ : ℝ) ^ 2 + (y₁ : ℝ) ^ 2 / a₀ ^ 2 =
            a₀ ^ 2 * (x₂ : ℝ) ^ 2 + (y₂ : ℝ) ^ 2 / a₀ ^ 2 := heq
        push_cast; field_simp [(sq_pos_of_pos ha₀).ne'] at h ⊢; linarith
      have hx : x₁ = x₂ := by
        by_contra hne
        have hdx_ne : ((x₁ : ℤ) ^ 2 - (x₂ : ℤ) ^ 2 : ℤ) ≠ 0 := fun h0 ↦
          hne (Nat.pow_left_injective two_ne_zero (by exact_mod_cast sub_eq_zero.mp h0))
        have hdy_ne : ((y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 : ℤ) ≠ 0 := by
          intro h0; rw [h0, Int.cast_zero] at h1
          have h4pos : (a₀ ^ 4 : ℝ) ≠ 0 := by positivity
          exact hdx_ne (Int.cast_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h4pos))
        have hdyR : (((y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hdy_ne
        let q : ℚ := (((x₁ : ℤ) ^ 2 - (x₂ : ℤ) ^ 2 : ℤ) : ℚ) /
          (((y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 : ℤ) : ℚ)
        have hs2 : Real.sqrt 2 = (q : ℝ) := by
          rw [ha0_pow4] at h1; dsimp [q]; rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
          field_simp [(by positivity : Real.sqrt 2 ≠ 0), hdyR] at h1 ⊢; linarith
        exact irrational_sqrt_two ⟨q, hs2.symm⟩
      subst hx
      have hy : (y₁ : ℝ) ^ 2 = (y₂ : ℝ) ^ 2 := by
        have h : a₀ ^ 2 * (x₁ : ℝ) ^ 2 + (y₁ : ℝ) ^ 2 / a₀ ^ 2 =
            a₀ ^ 2 * (x₁ : ℝ) ^ 2 + (y₂ : ℝ) ^ 2 / a₀ ^ 2 := heq
        field_simp [(sq_pos_of_pos ha₀).ne'] at h; linarith
      exact Prod.ext rfl (Nat.pow_left_injective two_ne_zero (by exact_mod_cast hy))
    have hcard_le : (X ×ˢ Y).card ≤ pointwiseDistanceEnergy L₀ 0 N := by
      rw [pointwiseDistanceEnergy_zero,
        Set.ncard_eq_toFinset_card _ (ZLattice.finite_representedNormsLE _ _)]
      refine Finset.card_le_card_of_injOn φ ?_ fun _ _ _ _ h ↦ hφ_inj h
      intro ⟨x, y⟩ hxy
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hxy)
      rw [Finset.mem_range] at hx hy
      have hx_le : (x : ℝ) ≤ Real.sqrt (N / 2) / a₀ :=
        le_trans (by exact_mod_cast hx.le) (Nat.floor_le (by positivity))
      have hy_le : (y : ℝ) ≤ Real.sqrt (N / 2) * a₀ :=
        le_trans (by exact_mod_cast hy.le) (Nat.floor_le (by positivity))
      have hax : a₀ * (x : ℝ) ≤ Real.sqrt (N / 2) := by
        simpa [mul_div_cancel₀ _ ha₀.ne'] using mul_le_mul_of_nonneg_left hx_le ha₀.le
      have hay : (y : ℝ) / a₀ ≤ Real.sqrt (N / 2) := (div_le_iff₀ ha₀).mpr hy_le
      have hleN : φ (x, y) ≤ N := by
        have h1 : a₀ ^ 2 * (x : ℝ) ^ 2 ≤ N / 2 := by
          have hpow := pow_le_pow_left₀ (by positivity) hax 2
          rw [mul_pow, Real.sq_sqrt (by linarith)] at hpow; exact hpow
        have h2 : (y : ℝ) ^ 2 / a₀ ^ 2 ≤ N / 2 := by
          have hpow := pow_le_pow_left₀ (by positivity) hay 2
          rw [div_pow, Real.sq_sqrt (by linarith)] at hpow; exact hpow
        dsimp [φ]; linarith
      refine Finset.mem_coe.mpr ((Set.Finite.mem_toFinset _).mpr
        (ZLattice.mem_representedNormsLE.mpr ⟨hleN, (x : ℤ) • e₀ + (y : ℤ) • e₁,
          ZLattice.mem_shell.mpr ⟨add_mem (zsmul_mem he0_mem _) (zsmul_mem he1_mem _), ?_⟩⟩))
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [e₀, e₁, PiLp.add_apply, PiLp.smul_apply, zsmul_eq_mul, Int.cast_natCast,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
      dsimp [φ]; ring
    rw [← show ((X ×ˢ Y).card : ℝ) =
        (⌊Real.sqrt (N / 2) / a₀⌋₊ : ℝ) * (⌊Real.sqrt (N / 2) * a₀⌋₊ : ℝ) by simp [X, Y]]
    exact_mod_cast hcard_le
  have hhex_upper (N : ℝ) (hN : 0 ≤ N) :
      (pointwiseDistanceEnergy hexagonalLattice 0 N : ℝ) ≤ (Real.sqrt 3 / 4) * N + 7 := by
    have hmod12 (x y : ℤ) :
        (x ^ 2 + x * y + y ^ 2) % 3 ≠ 2 ∧ (x ^ 2 + x * y + y ^ 2) % 4 ≠ 2 := by
      constructor
      · rw [show (x ^ 2 + x * y + y ^ 2) % 3 =
            ((x % 3) ^ 2 + (x % 3) * (y % 3) + (y % 3) ^ 2) % 3 by
          simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]]
        rcases (by omega : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2) with h | h | h <;>
        rcases (by omega : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2) with k | k | k <;> simp [h, k]
      · rw [show (x ^ 2 + x * y + y ^ 2) % 4 =
            ((x % 4) ^ 2 + (x % 4) * (y % 4) + (y % 4) ^ 2) % 4 by
          simp only [sq, Int.add_emod, Int.mul_emod, Int.emod_emod]]
        rcases (by omega : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3) with h | h | h | h <;>
        rcases (by omega : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3) with k | k | k | k <;>
          simp [h, k]
    let M : ℕ := ⌊N * Real.sqrt 3 / 2⌋₊
    let Good : Finset ℕ := (Finset.Icc 0 M).filter fun n ↦ n % 3 ≠ 2 ∧ n % 4 ≠ 2
    have hsub : (ZLattice.finite_representedNormsLE hexagonalLattice N).toFinset ⊆
        Good.image fun n : ℕ ↦ (2 / Real.sqrt 3) * (n : ℝ) := by
      intro t ht
      obtain ⟨htN, v, hv⟩ := ZLattice.mem_representedNormsLE.mp ((Set.Finite.mem_toFinset _).mp ht)
      obtain ⟨hvL, hvt⟩ := ZLattice.mem_shell.mp hv
      let x := hexagonalLatticeBasis.repr ⟨v, hvL⟩ 0
      let y := hexagonalLatticeBasis.repr ⟨v, hvL⟩ 1
      have hv_eq : x • (hexagonalLatticeBasis 0 : EuclideanSpace ℝ (Fin 2)) +
          y • (hexagonalLatticeBasis 1 : EuclideanSpace ℝ (Fin 2)) = v := by
        have h := congrArg (Subtype.val : hexagonalLattice → EuclideanSpace ℝ (Fin 2))
          (hexagonalLatticeBasis.sum_repr ⟨v, hvL⟩)
        rw [Fin.sum_univ_two] at h; exact h
      have hteq : t = (2 / Real.sqrt 3) * (((x ^ 2 + x * y + y ^ 2 : ℤ) : ℝ)) := by
        rw [← hvt, ← hv_eq, norm_sq_hexagonalLatticeBasis]; push_cast; ring
      have hnn : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
        have h0 : 0 ≤ (2 / Real.sqrt 3) * (((x ^ 2 + x * y + y ^ 2 : ℤ) : ℝ)) :=
          hteq ▸ hvt ▸ sq_nonneg ‖v‖
        exact_mod_cast (by nlinarith [show (0 : ℝ) < 2 / Real.sqrt 3 by positivity] :
          (0 : ℝ) ≤ ((x ^ 2 + x * y + y ^ 2 : ℤ) : ℝ))
      let n : ℕ := (x ^ 2 + x * y + y ^ 2).toNat
      have hn_cast : (n : ℤ) = x ^ 2 + x * y + y ^ 2 := Int.toNat_of_nonneg hnn
      have hn_le : n ≤ M := Nat.le_floor <| by
        have h1 : (2 / Real.sqrt 3) * (n : ℝ) ≤ N := by
          have : (2 / Real.sqrt 3) * (n : ℝ) = t := by rw [hteq, ← hn_cast, Int.cast_natCast]
          linarith
        have hs3 : (0 : ℝ) < Real.sqrt 3 := by positivity
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul_of_nonneg_right h1 hs3.le
        rw [mul_assoc, mul_comm (n : ℝ), ← mul_assoc, div_mul_cancel₀ _ hs3.ne'] at this; linarith
      have hgood : n % 3 ≠ 2 ∧ n % 4 ≠ 2 := by
        have h12 := hmod12 x y; rw [← hn_cast] at h12; exact ⟨by omega, by omega⟩
      refine Finset.mem_image.mpr ⟨n, Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hn_le⟩, hgood⟩, ?_⟩
      rw [hteq, ← hn_cast, Int.cast_natCast]
    have hgood_card : Good.card ≤ 6 * (M / 12 + 1) := by
      let B : Finset ℕ := (Finset.range (M / 12 + 1) ×ˢ ({0, 1, 3, 4, 7, 9} : Finset ℕ)).image
        fun qr ↦ 12 * qr.1 + qr.2
      have hGsub : Good ⊆ B := by
        intro n hn
        obtain ⟨hnI, h3, h4⟩ := Finset.mem_filter.mp hn
        have hnM : n ≤ M := (Finset.mem_Icc.mp hnI).2
        refine Finset.mem_image.mpr ⟨(n / 12, n % 12), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (by omega), ?_⟩, Nat.div_add_mod n 12⟩
        have hrem : n % 12 < 12 := Nat.mod_lt n (by decide)
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      calc Good.card ≤ B.card := Finset.card_le_card hGsub
        _ ≤ (Finset.range (M / 12 + 1) ×ˢ ({0, 1, 3, 4, 7, 9} : Finset ℕ)).card :=
            Finset.card_image_le
        _ = 6 * (M / 12 + 1) := by simp [mul_comm]
    have hE0_le : pointwiseDistanceEnergy hexagonalLattice 0 N ≤ 6 * (M / 12 + 1) := by
      rw [pointwiseDistanceEnergy_zero,
        Set.ncard_eq_toFinset_card _ (ZLattice.finite_representedNormsLE _ _)]
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hgood_card)
    have hE0_R : (pointwiseDistanceEnergy hexagonalLattice 0 N : ℝ) ≤ 6 * ((M : ℝ) / 12 + 1) := by
      have h1 : (pointwiseDistanceEnergy hexagonalLattice 0 N : ℝ) ≤
          6 * (((M / 12 : ℕ) : ℝ) + 1) := by exact_mod_cast hE0_le
      linarith [show ((M / 12 : ℕ) : ℝ) ≤ (M : ℝ) / 12 from (le_div_iff₀ (by norm_num)).mpr
        (by exact_mod_cast Nat.div_mul_le_self M 12)]
    linarith [Nat.floor_le (by positivity : 0 ≤ N * Real.sqrt 3 / 2)]
  have hcoeff : Real.sqrt 3 / 4 < 1 / 2 := by
    have : Real.sqrt 3 ^ 2 < 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hgap : (0 : ℝ) < 1 / 2 - Real.sqrt 3 / 4 := sub_pos.mpr hcoeff
  let C : ℝ := (a₀ + a₀⁻¹) / Real.sqrt 2
  have hsqrt_o :
      ∀ᶠ N : ℝ in Filter.atTop, C * Real.sqrt N + 8 < (1 / 2 - Real.sqrt 3 / 4) * N := by
    have htend : Tendsto (fun N : ℝ ↦ (C * Real.sqrt N + 8) / N) Filter.atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℝ ↦ C * (Real.sqrt N)⁻¹) Filter.atTop (𝓝 0) := by
        simpa using Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul C
      have h2 : Tendsto (fun N : ℝ ↦ (8 : ℝ) / N) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine (by simpa using h1.add h2 :
          Tendsto (fun N : ℝ ↦ C * (Real.sqrt N)⁻¹ + (8 : ℝ) / N) Filter.atTop (𝓝 0)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with N hN
      have hs : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
      have hinv : (Real.sqrt N)⁻¹ = Real.sqrt N / N :=
        (eq_div_iff hN.ne').mpr <| by
          calc (Real.sqrt N)⁻¹ * N = (Real.sqrt N)⁻¹ * (Real.sqrt N * Real.sqrt N) := by
                rw [Real.mul_self_sqrt hN.le]
            _ = Real.sqrt N := inv_mul_cancel_left₀ hs _
      rw [hinv]; ring
    filter_upwards [htend.eventually (gt_mem_nhds hgap), eventually_gt_atTop (0 : ℝ)] with N hlt hN
    exact (div_lt_iff₀ hN).mp hlt
  filter_upwards [hsqrt_o, eventually_ge_atTop (max (2 * a₀ ^ 2) (2 / a₀ ^ 2))] with N hN_big hN_ge
  have hN_nn : 0 ≤ N := le_trans (by positivity) ((le_max_left _ _).trans hN_ge)
  have h1_nn : 0 ≤ Real.sqrt (N / 2) / a₀ - 1 := by
    have hA : 2 * a₀ ^ 2 ≤ N := (le_max_left _ _).trans hN_ge
    have hsq : a₀ ^ 2 ≤ Real.sqrt (N / 2) ^ 2 := by rw [Real.sq_sqrt (by linarith)]; linarith
    rw [sub_nonneg, one_le_div ha₀]; nlinarith [Real.sqrt_nonneg (N / 2)]
  have h2_nn : 0 ≤ Real.sqrt (N / 2) * a₀ - 1 := by
    have hB : 2 / a₀ ^ 2 ≤ N := (le_max_right _ _).trans hN_ge
    have hsq : (1 / a₀) ^ 2 ≤ Real.sqrt (N / 2) ^ 2 := by
      rw [Real.sq_sqrt (by linarith), div_pow, one_pow]
      linarith [show 1 / a₀ ^ 2 = (2 / a₀ ^ 2) / 2 by ring]
    have hle : 1 / a₀ ≤ Real.sqrt (N / 2) := by nlinarith [Real.sqrt_nonneg (N / 2)]
    linarith [(div_le_iff₀ ha₀).mp hle]
  have hprod_lt := mul_lt_mul'' (Nat.sub_one_lt_floor (Real.sqrt (N / 2) / a₀))
    (Nat.sub_one_lt_floor (Real.sqrt (N / 2) * a₀)) h1_nn h2_nn
  have hexpand : (Real.sqrt (N / 2) / a₀ - 1) * (Real.sqrt (N / 2) * a₀ - 1) =
      N / 2 - C * Real.sqrt N + 1 := by
    have hsq2 : Real.sqrt (N / 2) ^ 2 = N / 2 := Real.sq_sqrt (by linarith)
    have hmul : (Real.sqrt (N / 2) / a₀) * (Real.sqrt (N / 2) * a₀) = N / 2 := by
      calc (Real.sqrt (N / 2) / a₀) * (Real.sqrt (N / 2) * a₀)
          = Real.sqrt (N / 2) ^ 2 := by field_simp [ha₀.ne']
        _ = N / 2 := hsq2
    have hmid : Real.sqrt (N / 2) / a₀ + Real.sqrt (N / 2) * a₀ = C * Real.sqrt N := by
      rw [Real.sqrt_div hN_nn 2]; dsimp [C]
      field_simp [ha₀.ne', (show Real.sqrt 2 ≠ 0 by positivity)]; ring
    linarith [show (Real.sqrt (N / 2) / a₀ - 1) * (Real.sqrt (N / 2) * a₀ - 1) =
      (Real.sqrt (N / 2) / a₀) * (Real.sqrt (N / 2) * a₀) -
        (Real.sqrt (N / 2) / a₀ + Real.sqrt (N / 2) * a₀) + 1 by ring]
  have hlow := hL0_lower N hN_nn
  have hup := hhex_upper N hN_nn
  exact_mod_cast (by linarith : (pointwiseDistanceEnergy hexagonalLattice 0 N : ℝ) <
    (pointwiseDistanceEnergy L₀ 0 N : ℝ))

/-! ### 3. Epstein Zeta Higher Moments and Minimization Conjecture -/

/-- For any positive-definite binary quadratic form `f` (`0 < f.a`, `f.discrim < 0`) and
`1 < s.re`, the Epstein zeta function `epsteinZeta f s` equals the punctured lattice double sum
$\sum_{(m, n) \ne (0, 0)} f(m, n)^{-s}$ (Eq. (5.4)). -/
theorem epsteinZeta_eq_punctured_sum {f : TauCeti.BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) {s : ℂ} (hs : 1 < s.re) :
    f.epsteinZeta s = ∑' p : {p : ℤ × ℤ // p ≠ 0}, ((f.eval p.1.1 p.1.2 : ℂ) ^ (-s)) :=
  TauCeti.BinaryQuadraticForm.epsteinZeta_eq_tsum_ne_zero ha hD hs

/-- For every positive-definite binary quadratic form `f` (`0 < f.a`, `f.discrim < 0`), every
`k : ℕ`, and every `s ∈ ℂ` with `1 < s.re`, the higher-moment Epstein zeta Dirichlet series
$Z_{f, k}(s) = \sum_{n=1}^\infty r_f(n)^k / n^s$ converges absolutely (Eq. (5.7)). -/
theorem epsteinZetaMoment_summable {f : TauCeti.BinaryQuadraticForm ℤ} (ha : 0 < f.a)
    (hD : f.discrim < 0) (k : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (f.reprCount n : ℂ) ^ k) s :=
  TauCeti.BinaryQuadraticForm.LSeriesSummable_reprCount_pow ha hD k hs

/-- Literal Conjecture 5.5 inequality (`main.tex:463-465`) on a positive-definite binary quadratic
form `f`: $\mathrm{Re}\,Z_{f, k}(s) \ge \mathrm{Re}\,Z_{Q_{-3}, k}(s)$ for all $k \ge 1$ and real
$s > 1$. -/
@[expose] def EpsteinHigherMomentMinBound (f : TauCeti.BinaryQuadraticForm ℤ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 1 < s →
    ((imagQuadNormForm (-3)).epsteinZetaMoment k (s : ℂ)).re ≤
      (f.epsteinZetaMoment k (s : ℂ)).re

/-- Defining formula for `EpsteinHigherMomentMinBound`. -/
theorem epsteinHigherMomentMinBound_def (f : TauCeti.BinaryQuadraticForm ℤ) :
    EpsteinHigherMomentMinBound f =
      (∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 1 < s →
        ((imagQuadNormForm (-3)).epsteinZetaMoment k (s : ℂ)).re ≤
          (f.epsteinZetaMoment k (s : ℂ)).re) := rfl

@[simp]
theorem epsteinHigherMomentMinBound_iff (f : TauCeti.BinaryQuadraticForm ℤ) :
    EpsteinHigherMomentMinBound f ↔
      ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 1 < s →
        ((imagQuadNormForm (-3)).epsteinZetaMoment k (s : ℂ)).re ≤
          (f.epsteinZetaMoment k (s : ℂ)).re := Iff.rfl

/-- Equivalence of `EpsteinHigherMomentMinBound f` with comparison against the Eisenstein form
`⟨1, 1, 1⟩`. -/
theorem epsteinHigherMomentMinBound_iff_eisenstein (f : TauCeti.BinaryQuadraticForm ℤ) :
    EpsteinHigherMomentMinBound f ↔
      ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 1 < s →
        ((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).epsteinZetaMoment k (s : ℂ)).re ≤
          (f.epsteinZetaMoment k (s : ℂ)).re := by
  rw [epsteinHigherMomentMinBound_iff, imagQuadNormForm_neg_three]

/-- **Refutation of Conjecture 5.5 (`EpsteinHigherMomentMinBound`) on the Gaussian Norm Form**:
without Cassels's covolume-normalization factor `(|disc(Q)| / 4)^(s / 2)`, the inequality
`EpsteinHigherMomentMinBound (imagQuadNormForm (-1))` fails at `(k, s) = (1, 4)`, since
`Z_{Q_{-1}, 1}(4) < 6 ≤ Z_{Q_{-3}, 1}(4)` (proved under standard Lean axioms). -/
theorem not_epsteinHigherMomentMinBound_gaussian :
    ¬ EpsteinHigherMomentMinBound (imagQuadNormForm (-1)) := by
  intro hConj
  have hle := (epsteinHigherMomentMinBound_iff_eisenstein _).mp hConj 1 le_rfl 4 (by norm_num)
  simp only [Complex.ofReal_ofNat] at hle
  have h1_eisen : ((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount 1 : ℝ) = 6 := by
    have h := TauCeti.BinaryQuadraticForm.reprCount_mk_one_one_one (n := 1) le_rfl
    norm_num at h; exact_mod_cast h
  have hsum_eisen : LSeriesSummable (fun n ↦
      ((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n : ℂ) ^ 1) (4 : ℂ) :=
    epsteinZetaMoment_summable (by decide) (by decide) 1 (by norm_num)
  have hsum_gauss : LSeriesSummable (fun n ↦
      ((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n : ℂ) ^ 1) (4 : ℂ) :=
    epsteinZetaMoment_summable (by decide) (by decide) 1 (by norm_num)
  have hterm_re (f : TauCeti.BinaryQuadraticForm ℤ) (n : ℕ) :
      (LSeries.term (fun m ↦ (f.reprCount m : ℂ) ^ 1) (4 : ℂ) n).re =
        if n = 0 then (0 : ℝ) else (f.reprCount n : ℝ) / ((n : ℝ) ^ 4) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [LSeries.term_of_ne_zero hn0, ite_eq_right hn0, pow_one,
        show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
      have hcast : ((f.reprCount n : ℂ) / ((n : ℂ) ^ 4)) =
          (((f.reprCount n : ℝ) / ((n : ℝ) ^ 4) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
  have hre_eq (f : TauCeti.BinaryQuadraticForm ℤ)
      (hs : LSeriesSummable (fun n ↦ (f.reprCount n : ℂ) ^ 1) (4 : ℂ)) :
      (f.epsteinZetaMoment 1 (4 : ℂ)).re =
        ∑' n : ℕ, if n = 0 then (0 : ℝ) else (f.reprCount n : ℝ) / ((n : ℝ) ^ 4) := by
    rw [TauCeti.BinaryQuadraticForm.epsteinZetaMoment_def, LSeries, Complex.re_tsum hs]
    exact tsum_congr (hterm_re f)
  have hreal_summable (f : TauCeti.BinaryQuadraticForm ℤ)
      (hs : LSeriesSummable (fun n ↦ (f.reprCount n : ℂ) ^ 1) (4 : ℂ)) :
      Summable (fun n : ℕ ↦
        if n = 0 then (0 : ℝ) else (f.reprCount n : ℝ) / ((n : ℝ) ^ 4)) :=
    (Complex.reCLM.summable hs).congr (hterm_re f)
  have heisen_ge_six : (6 : ℝ) ≤
      ((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).epsteinZetaMoment 1 (4 : ℂ)).re := by
    rw [hre_eq _ hsum_eisen]
    have hnn (n : ℕ) : 0 ≤ (if n = 0 then (0 : ℝ)
        else (((⟨1, 1, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n : ℝ) / ((n : ℝ) ^ 4))) := by
      split_ifs <;> positivity
    simpa [h1_eisen] using (hreal_summable _ hsum_eisen).le_tsum (1 : ℕ) (fun n _ ↦ hnn n)
  have hr_le (n : ℕ) (hn : 1 ≤ n) :
      ((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n : ℝ) ≤ 4 * (n : ℝ) := by
    have h1 : ((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n : ℤ) ≤
        4 * (n.divisors.card : ℤ) := by
      rw [TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one hn]
      have hsum_le : ∑ d ∈ n.divisors, TauCeti.kroneckerSym (-4) (d : ℤ) ≤
          ∑ _d ∈ n.divisors, (1 : ℤ) :=
        Finset.sum_le_sum fun d _ ↦ by
          rcases TauCeti.kroneckerSym_trichotomy (-4) (d : ℤ) with h | h | h <;> omega
      rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_le; linarith
    have hdiv_le : n.divisors.card ≤ n := (Finset.card_le_card fun d hd ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)⟩).trans (by simp)
    exact_mod_cast h1.trans (Nat.cast_le.mpr (Nat.mul_le_mul_left 4 hdiv_le))
  have hgauss_lt_six :
      ((imagQuadNormForm (-1)).epsteinZetaMoment 1 (4 : ℂ)).re < 6 := by
    rw [imagQuadNormForm_neg_one, hre_eq _ hsum_gauss]
    let f : ℕ → ℝ := fun n ↦ if n = 0 then 0
      else ((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n : ℝ) / ((n : ℝ) ^ 4)
    let g : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 4 else if n = 2 then 1 / 4
      else (4 / 3 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ))
    have hg_hasSum : HasSum g (59 / 12 : ℝ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
        dsimp [g]; split_ifs with h0 h1 h2
        · norm_num
        · norm_num
        · norm_num
        · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
          linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (n : ℝ) - 1)
            (by linarith : (n : ℝ) - 1 ≤ (n : ℝ))])]
      have hpart (m : ℕ) (hm : 3 ≤ m) :
          ∑ k ∈ Finset.range m, g k = 59 / 12 - (4 / 3 : ℝ) * (1 / ((m : ℝ) - 1)) := by
        induction m, hm using Nat.le_induction with
        | base => simp only [Finset.sum_range_succ, Finset.sum_range_zero, g]; norm_num
        | succ k hk ih =>
          rw [Finset.sum_range_succ, ih]; dsimp [g]
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          push_cast; ring
      have htend : Tendsto (fun m : ℕ ↦ 59 / 12 - (4 / 3 : ℝ) * (1 / ((m : ℝ) - 1)))
          Filter.atTop (𝓝 (59 / 12)) := by
        have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) - 1)) Filter.atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub (hinv.const_mul (4 / 3 : ℝ))
      refine htend.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with m hm; exact (hpart m hm).symm
    have hfg (n : ℕ) : f n ≤ g n := by
      dsimp [f, g]; rcases eq_or_ne n 0 with rfl | hn0; · simp
      rw [ite_eq_right hn0, ite_eq_right hn0]; rcases eq_or_ne n 1 with rfl | hn1
      · simp only [↓reduceIte]
        have h := TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one (n := 1) le_rfl
        norm_num at h
        rw [show ((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount 1 : ℝ) = 4 by
          exact_mod_cast h]; norm_num
      rw [ite_eq_right hn1]; rcases eq_or_ne n 2 with rfl | hn2
      · simp only [↓reduceIte]
        have h := TauCeti.BinaryQuadraticForm.reprCount_mk_one_zero_one (n := 2) (by decide)
        rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide),
          show TauCeti.kroneckerSym (-4) (1 : ℕ) = 1 by simp [TauCeti.kroneckerSym_one_right],
          show TauCeti.kroneckerSym (-4) (2 : ℕ) = 0 by
            rw [TauCeti.kroneckerSym_eq_zero_iff]; decide] at h; norm_num at h
        rw [show ((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount 2 : ℝ) = 4 by
          exact_mod_cast h]; norm_num
      rw [ite_eq_right hn2]; have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast (by omega : 3 ≤ n)
      have h1 : ((⟨1, 0, 1⟩ : TauCeti.BinaryQuadraticForm ℤ).reprCount n : ℝ) / ((n : ℝ) ^ 4) ≤
          4 / ((n : ℝ) ^ 3) := by
        have hle' := div_le_div_of_nonneg_right (hr_le n (by omega))
          (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 4)
        have heq : 4 * (n : ℝ) / ((n : ℝ) ^ 4) = 4 / ((n : ℝ) ^ 3) := by
          field_simp [(by linarith : (n : ℝ) ≠ 0)]
        linarith
      have h2 : 4 / ((n : ℝ) ^ 3) ≤ (4 / 3 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) := by
        rw [show (4 / 3 : ℝ) * (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
            4 / (3 * ((n : ℝ) - 1) * (n : ℝ)) by
          field_simp [(by linarith : (n : ℝ) - 1 ≠ 0), (by linarith : (n : ℝ) ≠ 0)]; ring]
        exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith)
          (by nlinarith [sq_nonneg ((n : ℝ) - 3)])
      exact h1.trans h2
    have htsum_le : ∑' n, f n ≤ 59 / 12 :=
      hg_hasSum.tsum_eq ▸ (hreal_summable _ hsum_gauss).tsum_le_tsum hfg hg_hasSum.summable
    change ∑' n, f n < 6; linarith
  linarith

end Papers.arxiv_2211_12682
