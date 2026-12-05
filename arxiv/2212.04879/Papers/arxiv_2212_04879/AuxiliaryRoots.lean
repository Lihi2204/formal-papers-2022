module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georges Bastin, Jean-Michel Coron, Amaury
   Hayat, "Diffusion and robustness of boundary feedback stabilization of hyperbolic systems",
   arXiv:2212.04879, https://arxiv.org/abs/2212.04879, DOI:
   https://doi.org/10.1007/s00498-022-00335-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2212_04879.ViscousSpectrum

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Auxiliary Characteristic Roots and Small-Viscosity Cluster-Point Geometry

Lean 4 formalization under standard Lean axioms of the auxiliary variable
$z = \sqrt{1 + 4 \eta s}$, the auxiliary function $X_\eta(z)$, the transformed characteristic
equation, the nonzero auxiliary root locus $\mathcal{Z}_\eta$, the small-viscosity exclusion of
the double-root point $s = -1 / (4 \eta)$, and the asymptotic cluster-point bounds for sequences
$z_n \in \mathcal{Z}_{\eta_n}$ as $\eta_n \to 0^+$ from Georges Bastin, Jean-Michel Coron, and
Amaury Hayat, *Diffusion and robustness of boundary feedback stabilization of hyperbolic systems*
(`arXiv:2212.04879v1`, Section 4 and Appendix B).

## Main declarations

- `Papers.arxiv_2212_04879.auxCharX`, `Papers.arxiv_2212_04879.auxCharEq`,
  `Papers.arxiv_2212_04879.auxCharX_cSqrt_viscousDisc`,
  `Papers.arxiv_2212_04879.unperturbedTransfer_eq_div_auxCharX`,
  `Papers.arxiv_2212_04879.auxCharEq_cSqrt_viscousDisc`: the auxiliary exponential combination
  $X_\eta(z)$, the transformed characteristic function, and exact bridges to
  `viscousTransferDenom` and `unperturbedTransfer`.
- `Papers.arxiv_2212_04879.nonzeroAuxRoots`,
  `Papers.arxiv_2212_04879.div_sq_add_exp_mul_sub_one_of_mem_nonzeroAuxRoots`,
  `Papers.arxiv_2212_04879.exists_sign_eq_of_mem_nonzeroAuxRoots`: the nonzero root set
  $\mathcal{Z}_\eta$, normalized quadratic equation for $X_\eta(z) / z$, and radical sign formula.
- `Papers.arxiv_2212_04879.mem_unperturbedSpectrum_iff_cSqrt_mem_nonzeroAuxRoots`,
  `Papers.arxiv_2212_04879.neg_inv_four_eta_notMem_unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.viscousDisc_ne_zero_of_mem_unperturbedSpectrum`,
  `Papers.arxiv_2212_04879.cSqrt_viscousDisc_mem_nonzeroAuxRoots_of_mem_unperturbedSpectrum`:
  equivalence between $\mathcal{S}_\eta$ and $\mathcal{Z}_\eta$ away from the double root and
  unconditional mapping $s \mapsto \sqrt{1 + 4 \eta s} \in \mathcal{Z}_\eta$ for
  $0 < \eta \le 1/12$.
- `Papers.arxiv_2212_04879.abs_re_lt_one_add_of_re_sq_ge_of_mem_nonzeroAuxRoots`,
  `Papers.arxiv_2212_04879.re_sq_le_one_add_of_mem_nonzeroAuxRoots`,
  `Papers.arxiv_2212_04879.eventually_re_sq_le_one_add_of_mem_nonzeroAuxRoots`,
  `Papers.arxiv_2212_04879.ereal_re_sq_le_one_of_mapClusterPt_nonzeroAuxRoots`,
  `Papers.arxiv_2212_04879.re_sq_le_one_of_mapClusterPt_nonzeroAuxRoots`,
  `Papers.arxiv_2212_04879.re_sq_eq_one_and_im_eq_zero_of_mapClusterPt_nonzeroAuxRoots`,
  `Papers.arxiv_2212_04879.eq_one_or_eq_neg_one_of_mapClusterPt_nonzeroAuxRoots`: quantitative
  small-viscosity bounds and cluster-point characterizations in $\overline{\mathbb{R}}$ and
  $\mathbb{C}$.

## Source correspondence

- `arxiv-2022-12-09.tex` (`arXiv:2212.04879v1`):
  - Section 4 (`\label{sectionclosedloop}`, lines 386–436): `\eqref{defz}`, `\eqref{defX}`,
    `\eqref{charac2}`, `\eqref{eq22}`, `\eqref{sequence-eta}`, and Lemma 1.
  - Appendix B (`\label{app_proof-lemma-1}`, lines 964–1061): proof of Lemma 1, Parts (a) and (b).

## Formalization notes

- At Section 4, line 402 (`arXiv:2212.04879v1`), multiplying the transfer-denominator
  characteristic equation by $z^2$ introduces $z = 0$ as an extraneous root of `\eqref{charac2}`
  rather than a genuine element of $\mathcal{S}_\eta$: at $s = -1 / (4 \eta)$ one has
  $f_\eta(-1 / (4 \eta)) = e^{1 / (2 \eta)} / (1 + 1 / (2 \eta))$, which does not solve
  $f_\eta(s)^2 - f_\eta(s) e^{-s} - 1 = 0$ for $\eta = 1/2$
  (`neg_half_notMem_unperturbedSpectrum_half` in `ViscousSpectrum`) or for any $0 < \eta \le 1/12$
  (`neg_inv_four_eta_notMem_unperturbedSpectrum`). Consequently, every $s \in \mathcal{S}_\eta$ for
  $0 < \eta \le 1/12$ automatically satisfies $1 + 4 \eta s \neq 0$ and maps into the nonzero root
  set $\mathcal{Z}_\eta$.
-/

public section

namespace Papers.arxiv_2212_04879

/-! ### Auxiliary exponential function and transformed characteristic equation -/

/-- The auxiliary complex function
$X_\eta(z) = \frac{1 + z}{2} e^{-(1 - z) / (2 \eta)} - \frac{1 - z}{2} e^{-(1 + z) / (2 \eta)}$
associated with the spatial characteristic roots in the variable $z = \sqrt{1 + 4 \eta s}$. -/
noncomputable def auxCharX (η : ℝ) (z : ℂ) : ℂ :=
  (1 + z) / 2 * Complex.exp (-(1 - z) / (2 * (η : ℂ))) -
    (1 - z) / 2 * Complex.exp (-(1 + z) / (2 * (η : ℂ)))

/-- Unfolding equation for `auxCharX`. -/
theorem auxCharX_def (η : ℝ) (z : ℂ) :
    auxCharX η z =
      (1 + z) / 2 * Complex.exp (-(1 - z) / (2 * (η : ℂ))) -
        (1 - z) / 2 * Complex.exp (-(1 + z) / (2 * (η : ℂ))) := by rfl

@[simp, grind =]
theorem auxCharX_zero (η : ℝ) : auxCharX η 0 = 0 := by
  simp [auxCharX]

/-- Odd symmetry $X_\eta(-z) = -X_\eta(z)$ of `auxCharX` with respect to $z$. -/
theorem auxCharX_neg (η : ℝ) (z : ℂ) : auxCharX η (-z) = -auxCharX η z := by
  rw [auxCharX_def, auxCharX_def]
  have h1 : (-(1 - -z) : ℂ) = -(1 + z) := by ring
  have h2 : (-(1 + -z) : ℂ) = -(1 - z) := by ring
  rw [h1, h2]
  ring

/-- For $\eta \neq 0$ and all $s \in \mathbb{C}$, evaluating `auxCharX` at
$z = \mathrm{cSqrt}(\mathrm{viscousDisc}(\eta, 0, s))$ equals $z$ times the analytic transfer
denominator `viscousTransferDenom η 0 s`. -/
theorem auxCharX_cSqrt_viscousDisc {η : ℝ} (hη : η ≠ 0) (s : ℂ) :
    auxCharX η (cSqrt (viscousDisc η 0 s)) =
      cSqrt (viscousDisc η 0 s) * viscousTransferDenom η 0 s := by
  have hm := cSqrt_mul_viscousTransferDenom hη 0 s
  dsimp only at hm
  rw [hm, viscousLambda1_def, viscousLambda2_def, auxCharX_def]
  have h0 : ((1 + (0 : ℝ) : ℝ) : ℂ) = 1 := by norm_num
  rw [h0, ← neg_div, ← neg_div]

/-- Away from the double characteristic root ($\mathrm{viscousDisc}(\eta, 0, s) \neq 0$) for
$\eta \neq 0$, the unperturbed viscous transfer function equals $z / X_\eta(z)$ with
$z = \mathrm{cSqrt}(\mathrm{viscousDisc}(\eta, 0, s))$. -/
theorem unperturbedTransfer_eq_div_auxCharX {η : ℝ} (hη : η ≠ 0) {s : ℂ}
    (hdisc : viscousDisc η 0 s ≠ 0) :
    unperturbedTransfer η s =
      cSqrt (viscousDisc η 0 s) / auxCharX η (cSqrt (viscousDisc η 0 s)) := by
  rw [unperturbedTransfer_def, viscousTransfer_def, auxCharX_cSqrt_viscousDisc hη s]
  have hz : cSqrt (viscousDisc η 0 s) ≠ 0 := cSqrt_ne_zero hdisc
  calc (viscousTransferDenom η 0 s)⁻¹
      = 1 / viscousTransferDenom η 0 s := (one_div _).symm
    _ = (cSqrt (viscousDisc η 0 s) * 1) /
          (cSqrt (viscousDisc η 0 s) * viscousTransferDenom η 0 s) :=
        (mul_div_mul_left 1 (viscousTransferDenom η 0 s) hz).symm
    _ = cSqrt (viscousDisc η 0 s) /
          (cSqrt (viscousDisc η 0 s) * viscousTransferDenom η 0 s) := by rw [mul_one]

/-- Left-hand side $X_\eta(z)^2 + z e^{-(z^2 - 1) / (4 \eta)} X_\eta(z) - z^2$ of the transformed
characteristic equation in the variable $z$. -/
noncomputable def auxCharEq (η : ℝ) (z : ℂ) : ℂ :=
  auxCharX η z ^ 2 + z * Complex.exp (-(z ^ 2 - 1) / (4 * (η : ℂ))) * auxCharX η z - z ^ 2

/-- Unfolding equation for `auxCharEq`. -/
theorem auxCharEq_def (η : ℝ) (z : ℂ) :
    auxCharEq η z =
      auxCharX η z ^ 2 + z * Complex.exp (-(z ^ 2 - 1) / (4 * (η : ℂ))) * auxCharX η z -
        z ^ 2 := by rfl

@[simp, grind =]
theorem auxCharEq_zero (η : ℝ) : auxCharEq η 0 = 0 := by
  simp [auxCharEq]

/-- Even symmetry `auxCharEq η (-z) = auxCharEq η z` of the transformed characteristic function. -/
theorem auxCharEq_neg (η : ℝ) (z : ℂ) : auxCharEq η (-z) = auxCharEq η z := by
  rw [auxCharEq_def, auxCharEq_def, auxCharX_neg, neg_sq]
  ring

/-- Global factorization relating `auxCharEq` at
$z = \mathrm{cSqrt}(\mathrm{viscousDisc}(\eta, 0, s))$ to the denominator-cleared characteristic
expression for $\mathcal{S}_\eta$ when $\eta \neq 0$. -/
theorem auxCharEq_cSqrt_viscousDisc {η : ℝ} (hη : η ≠ 0) (s : ℂ) :
    auxCharEq η (cSqrt (viscousDisc η 0 s)) =
      -viscousDisc η 0 s *
        (1 - viscousTransferDenom η 0 s * Complex.exp (-s) -
          viscousTransferDenom η 0 s ^ 2) := by
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη
  rw [auxCharEq_def, auxCharX_cSqrt_viscousDisc hη s, mul_pow, sq_cSqrt]
  have hexp : -(viscousDisc η 0 s - 1) / (4 * (η : ℂ)) = -s := by
    rw [viscousDisc_zero_eps]
    field_simp [hηc]
    ring
  rw [hexp]
  have hmul : cSqrt (viscousDisc η 0 s) * cSqrt (viscousDisc η 0 s) = viscousDisc η 0 s := by
    rw [← sq, sq_cSqrt]
  linear_combination
    Complex.exp (-s) * viscousTransferDenom η 0 s * hmul

/-! ### Nonzero auxiliary root set, radical sign equation, and spectrum bridge -/

/-- The set
$\mathcal{Z}_\eta = \{z \in \mathbb{C} \mid z \neq 0 \wedge \mathrm{auxCharEq}(\eta, z) = 0\}$
of nonzero roots of the transformed characteristic equation. -/
def nonzeroAuxRoots (η : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ 0 ∧ auxCharEq η z = 0}

/-- Unfolding equation for `nonzeroAuxRoots`. -/
theorem nonzeroAuxRoots_def (η : ℝ) :
    nonzeroAuxRoots η = {z : ℂ | z ≠ 0 ∧ auxCharEq η z = 0} := by rfl

@[simp, grind =]
theorem mem_nonzeroAuxRoots_iff {η : ℝ} {z : ℂ} :
    z ∈ nonzeroAuxRoots η ↔ z ≠ 0 ∧ auxCharEq η z = 0 := Iff.rfl

/-- Sign-symmetry invariance $-z \in \mathcal{Z}_\eta \iff z \in \mathcal{Z}_\eta$. -/
theorem neg_mem_nonzeroAuxRoots_iff {η : ℝ} {z : ℂ} :
    -z ∈ nonzeroAuxRoots η ↔ z ∈ nonzeroAuxRoots η := by
  rw [mem_nonzeroAuxRoots_iff, mem_nonzeroAuxRoots_iff, neg_ne_zero, auxCharEq_neg]

/-- Every $z \in \mathcal{Z}_\eta$ satisfies the normalized quadratic equation
$(X_\eta(z) / z)^2 + e^{-(z^2 - 1) / (4 \eta)} (X_\eta(z) / z) - 1 = 0$. -/
theorem div_sq_add_exp_mul_sub_one_of_mem_nonzeroAuxRoots {η : ℝ} {z : ℂ}
    (hz : z ∈ nonzeroAuxRoots η) :
    (auxCharX η z / z) ^ 2 +
      Complex.exp (-(z ^ 2 - 1) / (4 * (η : ℂ))) * (auxCharX η z / z) - 1 = 0 := by
  rcases hz with ⟨hz0, heq⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hz0)
  rw [mul_zero]
  rw [auxCharEq_def] at heq
  calc z ^ 2 * ((auxCharX η z / z) ^ 2 +
          Complex.exp (-(z ^ 2 - 1) / (4 * (η : ℂ))) * (auxCharX η z / z) - 1)
      = auxCharX η z ^ 2 +
          z * Complex.exp (-(z ^ 2 - 1) / (4 * (η : ℂ))) * auxCharX η z - z ^ 2 := by
        field_simp [hz0]
    _ = 0 := heq

/-- Solving the quadratic equation in $X_\eta(z) / z$ shows that every $z \in \mathcal{Z}_\eta$
satisfies $\frac{1 + z}{z} e^{-(1 - z) / (2 \eta)} - \frac{1 - z}{z} e^{-(1 + z) / (2 \eta)} =
-e^{-(z^2 - 1) / (4 \eta)} + \sigma \sqrt{e^{-(z^2 - 1) / (2 \eta)} + 4}$ for some sign
$\sigma \in \{1, -1\}$. -/
theorem exists_sign_eq_of_mem_nonzeroAuxRoots {η : ℝ} {z : ℂ}
    (hz : z ∈ nonzeroAuxRoots η) :
    ∃ σ : ℂ, (σ = 1 ∨ σ = -1) ∧
      (1 + z) / z * Complex.exp (-(1 - z) / (2 * (η : ℂ))) -
        (1 - z) / z * Complex.exp (-(1 + z) / (2 * (η : ℂ))) =
      -Complex.exp (-(z ^ 2 - 1) / (4 * (η : ℂ))) +
        σ * cSqrt (Complex.exp (-(z ^ 2 - 1) / (2 * (η : ℂ))) + 4) := by
  have hquad := div_sq_add_exp_mul_sub_one_of_mem_nonzeroAuxRoots hz
  set q : ℂ := auxCharX η z / z
  set w : ℂ := Complex.exp (-(z ^ 2 - 1) / (4 * (η : ℂ)))
  set R : ℂ := cSqrt (Complex.exp (-(z ^ 2 - 1) / (2 * (η : ℂ))) + 4)
  have hw_sq : w ^ 2 = Complex.exp (-(z ^ 2 - 1) / (2 * (η : ℂ))) := by
    dsimp only [w]
    rw [sq, ← Complex.exp_add]
    congr 1
    rcases eq_or_ne (η : ℂ) 0 with hη0 | hη0
    · simp [hη0]
    · field_simp [hη0]; ring
  have hsq : (2 * q + w) ^ 2 = R ^ 2 := by
    rw [sq_cSqrt]
    linear_combination 4 * hquad + hw_sq
  have h2q : 2 * q =
      (1 + z) / z * Complex.exp (-(1 - z) / (2 * (η : ℂ))) -
        (1 - z) / z * Complex.exp (-(1 + z) / (2 * (η : ℂ))) := by
    dsimp only [q]
    rw [auxCharX_def]
    have hz0 : z ≠ 0 := hz.1
    field_simp [hz0]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [← h2q]
    linear_combination hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [← h2q]
    linear_combination hneg

/-- For $\eta \neq 0$ and $s \in \mathbb{C}$ with $\mathrm{viscousDisc}(\eta, 0, s) \neq 0$,
membership $s \in \mathcal{S}_\eta$ is equivalent to
$\mathrm{cSqrt}(\mathrm{viscousDisc}(\eta, 0, s)) \in \mathcal{Z}_\eta$. -/
theorem mem_unperturbedSpectrum_iff_cSqrt_mem_nonzeroAuxRoots {η : ℝ} (hη : η ≠ 0)
    {s : ℂ} (hdisc : viscousDisc η 0 s ≠ 0) :
    s ∈ unperturbedSpectrum η ↔ cSqrt (viscousDisc η 0 s) ∈ nonzeroAuxRoots η := by
  rw [unperturbedSpectrum_iff_denom, mem_nonzeroAuxRoots_iff, auxCharEq_cSqrt_viscousDisc hη s]
  have hz : cSqrt (viscousDisc η 0 s) ≠ 0 := cSqrt_ne_zero hdisc
  have hneg : -viscousDisc η 0 s ≠ 0 := neg_ne_zero.mpr hdisc
  exact ⟨fun h ↦ ⟨hz, by rw [h, mul_zero]⟩, fun ⟨_, h⟩ ↦ (mul_eq_zero.mp h).resolve_left hneg⟩

/-- For every small positive viscosity $0 < \eta \le 1/12$, the double characteristic root point
$s = -1 / (4 \eta)$ does not belong to `unperturbedSpectrum η`. -/
theorem neg_inv_four_eta_notMem_unperturbedSpectrum {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / 12) : (-1 / (4 * (η : ℂ))) ∉ unperturbedSpectrum η := by
  rw [unperturbedSpectrum_iff_denom]
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  have hdisc : viscousDisc η 0 (-1 / (4 * (η : ℂ))) = 0 := by
    rw [viscousDisc_zero_eps]; field_simp [hηc]; ring
  rw [viscousTransferDenom_of_viscousDisc_eq_zero hdisc]
  set t : ℝ := 1 / (4 * η)
  have ht_ge : 3 ≤ t := by
    dsimp only [t]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hexp1 : -((1 + (0 : ℝ) : ℝ) : ℂ) / (2 * (η : ℂ)) = ((-2 * t : ℝ) : ℂ) := by
    dsimp only [t]; push_cast; field_simp [hηc]; ring
  have hlin1 : 1 + ((1 + (0 : ℝ) : ℝ) : ℂ) / (2 * (η : ℂ)) = ((1 + 2 * t : ℝ) : ℂ) := by
    dsimp only [t]; push_cast; field_simp [hηc]; ring
  have hexp2 : -(-1 / (4 * (η : ℂ))) = ((t : ℝ) : ℂ) := by
    dsimp only [t]; push_cast; field_simp [hηc]
  rw [hexp1, hlin1, hexp2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  intro h
  have hcast :
      (1 : ℂ) - ((Real.exp (-2 * t) : ℝ) : ℂ) * ((1 + 2 * t : ℝ) : ℂ) *
          ((Real.exp t : ℝ) : ℂ) -
        (((Real.exp (-2 * t) : ℝ) : ℂ) * ((1 + 2 * t : ℝ) : ℂ)) ^ 2 =
      ((1 - (1 + 2 * t) * (Real.exp (-2 * t) * Real.exp t) -
          (1 + 2 * t) ^ 2 * (Real.exp (-2 * t) * Real.exp (-2 * t)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, ← Real.exp_add, ← Real.exp_add, show -2 * t + t = -t by ring,
    show -2 * t + -2 * t = -(4 * t) by ring] at h
  have hreal : 1 - (1 + 2 * t) * Real.exp (-t) - (1 + 2 * t) ^ 2 * Real.exp (-(4 * t)) = 0 :=
    Complex.ofReal_eq_zero.mp h
  have hs_nn : 0 ≤ t - 3 := by linarith
  have hpow1 : (1 + t / 4) ^ 4 ≤ Real.exp t := by
    have hbase : 1 + t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
    calc (1 + t / 4) ^ 4
        ≤ Real.exp (t / 4) ^ 4 := pow_le_pow_left₀ (by positivity) hbase 4
      _ = Real.exp ((4 : ℕ) * (t / 4)) := (Real.exp_nat_mul (t / 4) 4).symm
      _ = Real.exp t := by congr 1; push_cast; ring
  have hpow2 : (1 + t) ^ 4 ≤ Real.exp (4 * t) := by
    have hbase : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    calc (1 + t) ^ 4
        ≤ Real.exp t ^ 4 := pow_le_pow_left₀ (by positivity) hbase 4
      _ = Real.exp ((4 : ℕ) * t) := (Real.exp_nat_mul t 4).symm
      _ = Real.exp (4 * t) := by norm_num
  have hpoly1 : 4 / 5 * (1 + t / 4) ^ 4 - (1 + 2 * t) =
      (161 + 732 * (t - 3) + 294 * (t - 3) ^ 2 + 28 * (t - 3) ^ 3 + (t - 3) ^ 4) / 320 := by ring
  have hpoly2 : 1 / 5 * (1 + t) ^ 4 - (1 + 2 * t) ^ 2 =
      (11 + 116 * (t - 3) + 76 * (t - 3) ^ 2 + 16 * (t - 3) ^ 3 + (t - 3) ^ 4) / 5 := by ring
  have hlt1 : (1 + 2 * t) * Real.exp (-t) < 4 / 5 := by
    have hpos1 : 0 < 4 / 5 * (1 + t / 4) ^ 4 - (1 + 2 * t) := by rw [hpoly1]; positivity
    have hbound : 1 + 2 * t < 4 / 5 * Real.exp t := by linarith
    calc (1 + 2 * t) * Real.exp (-t)
        < 4 / 5 * Real.exp t * Real.exp (-t) :=
          mul_lt_mul_of_pos_right hbound (Real.exp_pos (-t))
      _ = 4 / 5 * Real.exp (t + -t) := by rw [mul_assoc, ← Real.exp_add]
      _ = 4 / 5 := by simp
  have hlt2 : (1 + 2 * t) ^ 2 * Real.exp (-(4 * t)) < 1 / 5 := by
    have hpos2 : 0 < 1 / 5 * (1 + t) ^ 4 - (1 + 2 * t) ^ 2 := by rw [hpoly2]; positivity
    have hbound : (1 + 2 * t) ^ 2 < 1 / 5 * Real.exp (4 * t) := by linarith
    calc (1 + 2 * t) ^ 2 * Real.exp (-(4 * t))
        < 1 / 5 * Real.exp (4 * t) * Real.exp (-(4 * t)) :=
          mul_lt_mul_of_pos_right hbound (Real.exp_pos (-(4 * t)))
      _ = 1 / 5 * Real.exp (4 * t + -(4 * t)) := by rw [mul_assoc, ← Real.exp_add]
      _ = 1 / 5 := by simp
  linarith

/-- For $0 < \eta \le 1/12$, every spectral value $s \in \mathcal{S}_\eta$ avoids the double-root
locus ($\mathrm{viscousDisc}(\eta, 0, s) \neq 0$). -/
theorem viscousDisc_ne_zero_of_mem_unperturbedSpectrum {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ 1 / 12) {s : ℂ} (hs : s ∈ unperturbedSpectrum η) :
    viscousDisc η 0 s ≠ 0 := by
  intro hdisc
  have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  rw [viscousDisc_zero_eps] at hdisc
  have hs_eq : s = -1 / (4 * (η : ℂ)) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hηc)
    calc 4 * (η : ℂ) * s = (1 + 4 * (η : ℂ) * s) - 1 := by ring
      _ = 0 - 1 := by rw [hdisc]
      _ = 4 * (η : ℂ) * (-1 / (4 * (η : ℂ))) := by field_simp [hηc]; ring
  rw [hs_eq] at hs
  exact neg_inv_four_eta_notMem_unperturbedSpectrum hη_pos hη_le hs

/-- For $0 < \eta \le 1/12$, every $s \in \mathcal{S}_\eta$ maps via $z = \sqrt{1 + 4 \eta s}$
into the nonzero auxiliary root set $\mathcal{Z}_\eta$. -/
theorem cSqrt_viscousDisc_mem_nonzeroAuxRoots_of_mem_unperturbedSpectrum {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 12) {s : ℂ} (hs : s ∈ unperturbedSpectrum η) :
    cSqrt (viscousDisc η 0 s) ∈ nonzeroAuxRoots η :=
  (mem_unperturbedSpectrum_iff_cSqrt_mem_nonzeroAuxRoots hη_pos.ne'
    (viscousDisc_ne_zero_of_mem_unperturbedSpectrum hη_pos hη_le hs)).mp hs

/-! ### Small-viscosity exponential growth/decay estimates and cluster-point geometry -/

private lemma complex_sq_re (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
  rw [sq, Complex.mul_re, ← sq, ← sq]

private lemma div_ofReal_re (w : ℂ) (r : ℝ) : (w / (r : ℂ)).re = w.re / r := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul, mul_comm,
    ← div_eq_mul_inv]

private lemma norm_le_two_of_sq_add_mul_sub_eq_zero {u b c : ℂ}
    (heq : u ^ 2 + b * u - c = 0) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖u‖ ≤ 2 := by
  have hu2 : u ^ 2 = c - b * u := by linear_combination heq
  have hsq : ‖u‖ ^ 2 ≤ 1 + ‖u‖ := by
    calc ‖u‖ ^ 2 = ‖u ^ 2‖ := (norm_pow u 2).symm
      _ = ‖c - b * u‖ := by rw [hu2]
      _ ≤ ‖c‖ + ‖b * u‖ := norm_sub_le c (b * u)
      _ = ‖c‖ + ‖b‖ * ‖u‖ := by rw [norm_mul]
      _ ≤ 1 + 1 * ‖u‖ := add_le_add hc (mul_le_mul_of_nonneg_right hb (norm_nonneg u))
      _ = 1 + ‖u‖ := by ring
  nlinarith [norm_nonneg u]

private lemma half_mul_exp_sub_one_le_norm_div {η : ℝ} (hη : 0 < η) {z : ℂ} (hz : 1 < z.re) :
    1 / 2 * Real.exp ((z.re - 1) / (2 * η)) - 1 ≤ ‖auxCharX η z / z‖ := by
  have hznorm : 1 < ‖z‖ := hz.trans_le (Complex.re_le_norm z)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hηc : (2 * (η : ℂ)) = ((2 * η : ℝ) : ℂ) := by push_cast; rfl
  set A : ℂ := (1 + z⁻¹) / 2 * Complex.exp ((z - 1) / (2 * (η : ℂ)))
  set B : ℂ := (1 - z⁻¹) / 2 * Complex.exp (-(z + 1) / (2 * (η : ℂ)))
  have hdecomp : auxCharX η z / z = A + B := by
    dsimp only [A, B]
    rw [auxCharX_def]
    have h1 : (-(1 - z) : ℂ) = z - 1 := by ring
    have h2 : (-(1 + z) : ℂ) = -(z + 1) := by ring
    rw [h1, h2]
    field_simp [hz0]
    ring
  have hinv_re : 0 < (z⁻¹).re := by
    rw [Complex.inv_re]
    exact div_pos (by linarith) (Complex.normSq_pos.mpr hz0)
  have hcoeffA : 1 / 2 ≤ ‖(1 + z⁻¹) / 2‖ := by
    have hre : 1 / 2 ≤ ((1 + z⁻¹) / 2).re := by
      have hdiv : ((1 + z⁻¹) / (2 : ℂ)).re = (1 + (z⁻¹).re) / 2 := by
        rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_ofReal_re, Complex.add_re,
          Complex.one_re]
      rw [hdiv]
      linarith
    exact hre.trans (Complex.re_le_norm _)
  have hnormA : 1 / 2 * Real.exp ((z.re - 1) / (2 * η)) ≤ ‖A‖ := by
    dsimp only [A]
    rw [norm_mul, Complex.norm_exp, hηc, div_ofReal_re]
    simp only [Complex.sub_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_right hcoeffA (Real.exp_nonneg _)
  have hcoeffB : ‖(1 - z⁻¹) / 2‖ ≤ 1 := by
    have hinv_le : ‖z⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hznorm.le
    calc ‖(1 - z⁻¹) / 2‖ = ‖1 - z⁻¹‖ / 2 := by simp
      _ ≤ (‖(1 : ℂ)‖ + ‖z⁻¹‖) / 2 := by gcongr; exact norm_sub_le 1 z⁻¹
      _ = (1 + ‖z⁻¹‖) / 2 := by simp
      _ ≤ (1 + 1) / 2 := by linarith
      _ = 1 := by norm_num
  have hexpB : ‖Complex.exp (-(z + 1) / (2 * (η : ℂ)))‖ ≤ 1 := by
    rw [Complex.norm_exp, hηc, div_ofReal_re]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hnormB : ‖B‖ ≤ 1 := by
    dsimp only [B]
    rw [norm_mul]
    calc ‖(1 - z⁻¹) / 2‖ * ‖Complex.exp (-(z + 1) / (2 * (η : ℂ)))‖
        ≤ 1 * 1 := mul_le_mul hcoeffB hexpB (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have htri : ‖A‖ - ‖B‖ ≤ ‖A + B‖ := by
    have h := norm_add_le (A + B) (-B)
    simp only [add_neg_cancel_right, norm_neg] at h
    linarith
  rw [hdecomp]
  linarith

/-- Quantitative small-viscosity root localization: if $0 < \eta < \delta / 24$ and
$z \in \mathcal{Z}_\eta$ satisfies $1 - \delta / 2 \le \mathrm{Re}(z^2)$, then
$|\mathrm{Re}\,z| < 1 + \delta$. -/
theorem abs_re_lt_one_add_of_re_sq_ge_of_mem_nonzeroAuxRoots {δ η : ℝ} (hη_pos : 0 < η)
    (hη_lt : η < δ / 24) {z : ℂ} (hz : z ∈ nonzeroAuxRoots η)
    (hre_sq : 1 - δ / 2 ≤ (z ^ 2).re) : |z.re| < 1 + δ := by
  have hδ : 0 < δ := by linarith
  by_contra! habs
  set w : ℂ := if 0 ≤ z.re then z else -z
  have hw_mem : w ∈ nonzeroAuxRoots η := by
    dsimp only [w]
    split_ifs
    · exact hz
    · exact neg_mem_nonzeroAuxRoots_iff.mpr hz
  have hw_re : w.re = |z.re| := by
    dsimp only [w]
    split_ifs with hnn
    · exact (abs_of_nonneg hnn).symm
    · simp [abs_of_neg (not_le.mp hnn)]
  have hw_sq : w ^ 2 = z ^ 2 := by
    dsimp only [w]
    split_ifs <;> simp
  set a : ℝ := w.re
  have ha_ge : 1 + δ ≤ a := by rw [← hw_re] at habs; exact habs
  have ha_gt_one : 1 < a := by linarith
  have hw_re_sq : 1 - δ / 2 ≤ (w ^ 2).re := by rw [hw_sq]; exact hre_sq
  set q : ℂ := auxCharX η w / w
  set W : ℂ := Complex.exp (-(w ^ 2 - 1) / (4 * (η : ℂ)))
  set r : ℝ := Real.exp ((1 - a) / (4 * η))
  set u : ℂ := (r : ℂ) * q
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hu_quad : u ^ 2 + ((r : ℂ) * W) * u - (r : ℂ) ^ 2 = 0 := by
    have hq := div_sq_add_exp_mul_sub_one_of_mem_nonzeroAuxRoots hw_mem
    dsimp only [u, q, W] at hq ⊢
    linear_combination (r : ℂ) ^ 2 * hq
  have hrc_norm : ‖(r : ℂ) ^ 2‖ ≤ 1 := by
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    nlinarith
  have hrW_norm : ‖(r : ℂ) * W‖ ≤ 1 := by
    have h4η : (4 * (η : ℂ)) = ((4 * η : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    dsimp only [r, W]
    rw [Complex.norm_exp, h4η, div_ofReal_re, ← Real.exp_add]
    simp only [Complex.neg_re, Complex.sub_re, Complex.one_re]
    rw [show (1 - a) / (4 * η) + -((w ^ 2).re - 1) / (4 * η) =
      (2 - a - (w ^ 2).re) / (4 * η) by ring]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hu_le : ‖u‖ ≤ 2 := norm_le_two_of_sq_add_mul_sub_eq_zero hu_quad hrW_norm hrc_norm
  have hq_ge : 1 / 2 * Real.exp ((a - 1) / (2 * η)) - 1 ≤ ‖q‖ :=
    half_mul_exp_sub_one_le_norm_div hη_pos ha_gt_one
  have hu_eq : ‖u‖ = r * ‖q‖ := by
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hprod_exp : r * Real.exp ((a - 1) / (2 * η)) = Real.exp ((a - 1) / (4 * η)) := by
    dsimp only [r]
    rw [← Real.exp_add]
    congr 1
    have hη0 : η ≠ 0 := hη_pos.ne'
    field_simp [hη0]
    ring
  have hexp_gt : 7 < Real.exp ((a - 1) / (4 * η)) := by
    have hdiv_gt : 6 < (a - 1) / (4 * η) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith [Real.add_one_le_exp ((a - 1) / (4 * η))]
  have hu_gt : 2 < ‖u‖ := by
    have hmul_le : r * (1 / 2 * Real.exp ((a - 1) / (2 * η)) - 1) ≤ r * ‖q‖ :=
      mul_le_mul_of_nonneg_left hq_ge hr_pos.le
    have hlhs : r * (1 / 2 * Real.exp ((a - 1) / (2 * η)) - 1) =
        1 / 2 * (r * Real.exp ((a - 1) / (2 * η))) - r := by ring
    rw [hlhs, hprod_exp, ← hu_eq] at hmul_le
    linarith
  linarith

/-- Quantitative small-viscosity upper bound on $\mathrm{Re}(z^2)$: for
$0 < \eta < (\sqrt{1 + c} - 1) / 24$, every $z \in \mathcal{Z}_\eta$ satisfies
$\mathrm{Re}(z^2) \le 1 + c$. -/
theorem re_sq_le_one_add_of_mem_nonzeroAuxRoots {c η : ℝ} (hη_pos : 0 < η)
    (hη_lt : η < (Real.sqrt (1 + c) - 1) / 24) {z : ℂ} (hz : z ∈ nonzeroAuxRoots η) :
    (z ^ 2).re ≤ 1 + c := by
  by_contra! hgt
  set δ : ℝ := Real.sqrt (1 + c) - 1
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hc : 0 < c := by
    by_contra! hc0
    have hle : Real.sqrt (1 + c) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_one] at hle
    dsimp only [δ] at hδ
    linarith
  have habs : |z.re| < 1 + δ :=
    abs_re_lt_one_add_of_re_sq_ge_of_mem_nonzeroAuxRoots hη_pos hη_lt hz (by linarith)
  have habs_eq : 1 + δ = Real.sqrt (1 + c) := by dsimp only [δ]; ring
  rw [habs_eq] at habs
  have hsq_lt : z.re ^ 2 < 1 + c := by
    calc z.re ^ 2 = |z.re| ^ 2 := (sq_abs z.re).symm
      _ < Real.sqrt (1 + c) ^ 2 := pow_lt_pow_left₀ habs (abs_nonneg _) two_ne_zero
      _ = 1 + c := Real.sq_sqrt (by linarith)
  have hre_le : (z ^ 2).re ≤ z.re ^ 2 := by
    rw [complex_sq_re]
    linarith [sq_nonneg z.im]
  linarith

/-- Uniform asymptotic upper bound: along any positive viscosity sequence $\eta_n \to 0$ and any
associated sequence $z_n \in \mathcal{Z}_{\eta_n}$, for every $c > 0$ one eventually has
$\mathrm{Re}(z_n^2) \le 1 + c$. -/
theorem eventually_re_sq_le_one_add_of_mem_nonzeroAuxRoots {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in Filter.atTop, (z n ^ 2).re ≤ 1 + c := by
  have hsqrt_gt : 1 < Real.sqrt (1 + c) := by
    nth_rw 1 [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hthresh : 0 < (Real.sqrt (1 + c) - 1) / 24 := by linarith
  filter_upwards [hη_lim.eventually (gt_mem_nhds hthresh)] with n hn
  exact re_sq_le_one_add_of_mem_nonzeroAuxRoots (hη_pos n) hn (hz n)

private lemma mapClusterPt_of_strictMono_tendsto {α : Type*} [TopologicalSpace α]
    {f : ℕ → α} {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : α}
    (hlim : Filter.Tendsto (fun k ↦ f (φ k)) Filter.atTop (nhds x)) :
    MapClusterPt x Filter.atTop f := by
  rw [mapClusterPt_iff_frequently]
  intro s hs
  rw [Filter.frequently_atTop]
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hlim.eventually_mem hs)
  intro N
  exact ⟨φ (max N K), (le_max_left N K).trans (hφ.id_le _), hK (max N K) (le_max_right N K)⟩

/-- Extended-real cluster-point bound: if $\eta_n > 0$ tends to $0$, $z_n \in \mathcal{Z}_{\eta_n}$,
and $\bar{r} \in \overline{\mathbb{R}}$ is a cluster point of $\mathrm{Re}(z_n^2)$, then
$\bar{r} \le 1$ (that is, $\bar{r} \in [-\infty, 1]$). -/
theorem ereal_re_sq_le_one_of_mapClusterPt_nonzeroAuxRoots {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) {rBar : EReal}
    (hcluster : MapClusterPt rBar Filter.atTop (fun n ↦ (((z n ^ 2).re : ℝ) : EReal))) :
    rBar ≤ 1 := by
  by_contra! hgt
  obtain ⟨c, hc_pos, hc_lt⟩ : ∃ c : ℝ, 0 < c ∧ ((1 + c : ℝ) : EReal) < rBar := by
    induction rBar using EReal.rec with
    | bot => exact absurd hgt (not_lt_of_ge bot_le)
    | coe x =>
      have hx : 1 < x := EReal.coe_lt_coe_iff.mp hgt
      exact ⟨(x - 1) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact ⟨1, one_pos, EReal.coe_lt_top _⟩
  have hfreq : ∃ᶠ n in Filter.atTop,
      (((z n ^ 2).re : ℝ) : EReal) ∈ Set.Ioi ((1 + c : ℝ) : EReal) :=
    (mapClusterPt_iff_frequently.mp hcluster) _ (Ioi_mem_nhds hc_lt)
  have hev := eventually_re_sq_le_one_add_of_mem_nonzeroAuxRoots hη_pos hη_lim hz hc_pos
  obtain ⟨n, hn_gt, hn_le⟩ := (hfreq.and_eventually hev).exists
  have hn_gt' : 1 + c < (z n ^ 2).re := EReal.coe_lt_coe_iff.mp hn_gt
  linarith

/-- Subsequence form of `ereal_re_sq_le_one_of_mapClusterPt_nonzeroAuxRoots`. -/
theorem ereal_re_sq_le_one_of_tendsto_subseq_nonzeroAuxRoots {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {rBar : EReal}
    (hlim : Filter.Tendsto (fun k ↦ (((z (φ k) ^ 2).re : ℝ) : EReal)) Filter.atTop (nhds rBar)) :
    rBar ≤ 1 :=
  ereal_re_sq_le_one_of_mapClusterPt_nonzeroAuxRoots hη_pos hη_lim hz
    (mapClusterPt_of_strictMono_tendsto hφ hlim)

/-- Finite complex cluster-point bound: if $\eta_n > 0$ tends to $0$,
$z_n \in \mathcal{Z}_{\eta_n}$, and $\bar{z} \in \mathbb{C}$ is a cluster point of $(z_n)$, then
$\mathrm{Re}(\bar{z}^2) \le 1$. -/
theorem re_sq_le_one_of_mapClusterPt_nonzeroAuxRoots {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) {zBar : ℂ}
    (hcluster : MapClusterPt zBar Filter.atTop z) : (zBar ^ 2).re ≤ 1 := by
  by_contra! hgt
  set c : ℝ := ((zBar ^ 2).re - 1) / 2
  have hc : 0 < c := by dsimp only [c]; linarith
  have hopen : IsOpen {w : ℂ | 1 + c < (w ^ 2).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_pow 2))
  have hmem : zBar ∈ {w : ℂ | 1 + c < (w ^ 2).re} := by
    rw [Set.mem_ofPred_eq]
    dsimp only [c]
    linarith
  have hfreq := (mapClusterPt_iff_frequently.mp hcluster) _ (hopen.mem_nhds hmem)
  have hev := eventually_re_sq_le_one_add_of_mem_nonzeroAuxRoots hη_pos hη_lim hz hc
  obtain ⟨n, hn_gt, hn_le⟩ := (hfreq.and_eventually hev).exists
  rw [Set.mem_ofPred_eq] at hn_gt
  linarith

/-- Subsequence form of `re_sq_le_one_of_mapClusterPt_nonzeroAuxRoots`. -/
theorem re_sq_le_one_of_tendsto_subseq_nonzeroAuxRoots {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {zBar : ℂ} (hlim : Filter.Tendsto (z ∘ φ) Filter.atTop (nhds zBar)) :
    (zBar ^ 2).re ≤ 1 :=
  re_sq_le_one_of_mapClusterPt_nonzeroAuxRoots hη_pos hη_lim hz
    (mapClusterPt_of_strictMono_tendsto hφ hlim)

/-- Boundary-case cluster-point rigidity: if $\eta_n > 0$ tends to $0$,
$z_n \in \mathcal{Z}_{\eta_n}$, and a complex cluster point $\bar{z}$ of $(z_n)$ satisfies
$\mathrm{Re}(\bar{z}^2) = 1$, then $(\mathrm{Re}\,\bar{z})^2 = 1$ and $\mathrm{Im}\,\bar{z} = 0$. -/
theorem re_sq_eq_one_and_im_eq_zero_of_mapClusterPt_nonzeroAuxRoots {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) {zBar : ℂ}
    (hcluster : MapClusterPt zBar Filter.atTop z) (hre : (zBar ^ 2).re = 1) :
    zBar.re ^ 2 = 1 ∧ zBar.im = 0 := by
  have hdiff : zBar.re ^ 2 - zBar.im ^ 2 = 1 := by rw [← complex_sq_re]; exact hre
  have him0 : zBar.im = 0 := by
    by_contra him
    have him_sq : 0 < zBar.im ^ 2 := sq_pos_of_ne_zero him
    have habs_gt : 1 < |zBar.re| := by
      have hsq_gt : 1 ^ 2 < |zBar.re| ^ 2 := by rw [sq_abs]; nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) hsq_gt
    set δ : ℝ := (|zBar.re| - 1) / 2
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    set V : Set ℂ := {w : ℂ | 1 + δ < |w.re| ∧ 1 - δ / 2 < (w ^ 2).re}
    have hopen : IsOpen V :=
      (isOpen_lt continuous_const (continuous_abs.comp Complex.continuous_re)).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_pow 2)))
    have hmem : zBar ∈ V := by
      refine ⟨?_, ?_⟩
      · dsimp only [δ]; linarith
      · rw [hre]; linarith
    have hfreq := (mapClusterPt_iff_frequently.mp hcluster) _ (hopen.mem_nhds hmem)
    have hev : ∀ᶠ n in Filter.atTop, η n < δ / 24 :=
      hη_lim.eventually (gt_mem_nhds (by positivity))
    obtain ⟨n, ⟨hn_abs, hn_re_sq⟩, hn_η⟩ := (hfreq.and_eventually hev).exists
    have hlt := abs_re_lt_one_add_of_re_sq_ge_of_mem_nonzeroAuxRoots (hη_pos n) hn_η
      (hz n) hn_re_sq.le
    linarith
  exact ⟨by nlinarith, him0⟩

/-- Subsequence form of `re_sq_eq_one_and_im_eq_zero_of_mapClusterPt_nonzeroAuxRoots`. -/
theorem re_sq_eq_one_and_im_eq_zero_of_tendsto_subseq_nonzeroAuxRoots {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {zBar : ℂ} (hlim : Filter.Tendsto (z ∘ φ) Filter.atTop (nhds zBar))
    (hre : (zBar ^ 2).re = 1) : zBar.re ^ 2 = 1 ∧ zBar.im = 0 :=
  re_sq_eq_one_and_im_eq_zero_of_mapClusterPt_nonzeroAuxRoots hη_pos hη_lim hz
    (mapClusterPt_of_strictMono_tendsto hφ hlim) hre

/-- Every complex cluster point $\bar{z}$ of $z_n \in \mathcal{Z}_{\eta_n}$ (with $\eta_n > 0$ and
$\eta_n \to 0$) satisfying $\mathrm{Re}(\bar{z}^2) = 1$ must equal $1$ or $-1$. -/
theorem eq_one_or_eq_neg_one_of_mapClusterPt_nonzeroAuxRoots {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) {zBar : ℂ}
    (hcluster : MapClusterPt zBar Filter.atTop z) (hre : (zBar ^ 2).re = 1) :
    zBar = 1 ∨ zBar = -1 := by
  obtain ⟨hre_sq, him0⟩ :=
    re_sq_eq_one_and_im_eq_zero_of_mapClusterPt_nonzeroAuxRoots hη_pos hη_lim hz hcluster hre
  rcases sq_eq_one_iff.mp hre_sq with hpos | hneg
  · exact Or.inl (Complex.ext hpos him0)
  · exact Or.inr (Complex.ext hneg (by simpa using him0))

/-- Subsequence form of `eq_one_or_eq_neg_one_of_mapClusterPt_nonzeroAuxRoots`. -/
theorem eq_one_or_eq_neg_one_of_tendsto_subseq_nonzeroAuxRoots {η : ℕ → ℝ}
    (hη_pos : ∀ n, 0 < η n) (hη_lim : Filter.Tendsto η Filter.atTop (nhds 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ nonzeroAuxRoots (η n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {zBar : ℂ} (hlim : Filter.Tendsto (z ∘ φ) Filter.atTop (nhds zBar))
    (hre : (zBar ^ 2).re = 1) : zBar = 1 ∨ zBar = -1 :=
  eq_one_or_eq_neg_one_of_mapClusterPt_nonzeroAuxRoots hη_pos hη_lim hz
    (mapClusterPt_of_strictMono_tendsto hφ hlim) hre

end Papers.arxiv_2212_04879
