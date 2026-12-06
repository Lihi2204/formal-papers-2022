module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.DirichletQuasi
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Papers.arxiv_2205_04576.Defs
public import Papers.arxiv_2205_04576.ZetaZeroPhase

import PaperLib.NumberTheory.DirichletCharacter.GaussSum
import Papers.arxiv_2205_04576.CharacterSums
import Papers.arxiv_2205_04576.ExplicitFormula
import Papers.arxiv_2205_04576.VonMangoldtTwist

/-!
# Reformulation of $\mathrm{GRH}[9/10]$ via Zeros of $\zeta(s)$ (Main Theorems and Disproofs)

This module proves the two main theorems of Banks (`arXiv:2205.04576`) linking the Riemann
Hypothesis and $\mathrm{GRH}[9/10]$ (`GeneralizedQuasiRiemannHypothesis (9 / 10)`) via weighted
sums over nontrivial zeros of $\zeta(s)$ alone, together with compiling disproofs of the literal
unrescaled formula `(1.3)` and the literal sign in the Gauss-sum inversion `(5.3)`–`(5.4)`,
and intended-domain non-vacuity checks.

## Main declarations

- `Papers.arxiv_2205_04576.generalizedQuasiRiemannHypothesis_nine_tenths_of_zetaZero_bound`:
  assuming `RiemannHypothesis`, if the repaired weighted zero-sum bound holds for all
  $B \in C_c^\infty(\mathbb{R}^+)$, $0 < m < q$ with $(m, q) = 1$, and $\varepsilon > 0$, then
  `GeneralizedQuasiRiemannHypothesis (9 / 10)` holds.
- `Papers.arxiv_2205_04576.exists_norm_zetaZero_sum_add_moebius_le_of_GQRH`:
  assuming `RiemannHypothesis` and `GeneralizedQuasiRiemannHypothesis (9 / 10)`, the repaired
  weighted zero-sum bound holds for every $B \in C_c^\infty(\mathbb{R}^+)$, $0 < m$ with
  $(m, q) = 1$, and $\varepsilon > 0$.
- `Papers.arxiv_2205_04576.generalizedQuasiRiemannHypothesis_nine_tenths_iff_zetaZero_bound`:
  combined equivalence under `RiemannHypothesis`.
- `Papers.arxiv_2205_04576.not_literal_eq_superbound_of_RH`:
  compiling disproof under `RiemannHypothesis` of the literal printed bound `(1.3)`
  (`\label{eq:superbound}`) at $q = 2$, $m = 1$, $B = \mathrm{bumpIoi}$, $\varepsilon = 1/20$,
  showing that the missing factor $\xi^{-1/2}$ and rescaling $\gamma / (2\pi \xi X)$ are
  mathematically essential.
- `Papers.arxiv_2205_04576.not_literal_eq_chi_basic`:
  compiling disproof of the literal printed prefactor $\chi(-1)\tau(\chi)/q$ in `(5.3)`
  (`\label{eq:chi-basic}`) at the primitive odd character modulo $3$ and $n = 1$.
- `Papers.arxiv_2205_04576.nonvacuity_bumpIoi_primitive_mod_three`:
  intended-domain witness verifying joint satisfiability of the hypotheses on the non-degenerate
  test function `bumpIoi`, rational $\xi = 1 / 3$, and the odd primitive Dirichlet character
  modulo $3$.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 1 (Theorem 1.1, eq. `(1.3)`, lines 178–192) and Section 5
  (lines 824–877): `generalizedQuasiRiemannHypothesis_nine_tenths_of_zetaZero_bound`.
- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 1 (Theorem 1.2, lines 201–206) and Section 5 (lines 879–896):
  `exists_norm_zetaZero_sum_add_moebius_le_of_GQRH`.
- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Equation `(1.3)` (lines 181–186): `not_literal_eq_superbound_of_RH`.
- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Equation `(5.3)` (lines 838–842): `not_literal_eq_chi_basic`.

## Formalization notes

- Equation (1.3) (lines 181–186) omits the prefactor $\xi^{-1/2}$ and the
  rescaling factor $\xi$ inside $B(\gamma / (2\pi \xi X))$ that appear in (2.2) and Theorem 4.1.
  Under `RiemannHypothesis`, the literal form fails at $q = 2, m = 1, B = \mathrm{bumpIoi},
  \varepsilon = 1/20$ (`not_literal_eq_superbound_of_RH`); the repaired theorems restore
  $\xi^{-1/2 - i\gamma}$ and $B(\gamma / (2\pi \xi X))$.
- Equation (5.3) (lines 838–842) includes an extra factor $\chi(-1)$ in
  front of $\tau(\chi) / q$ when paired with $\mathbf{e}(-n m / q)$, which fails for every odd
  primitive character (`not_literal_eq_chi_basic`). The repaired identity without $\chi(-1)$ is
  proved in `primitive_dirichletCharacter_eq_gaussSum_div_mul_sum_fourierChar`.
-/

public section

namespace Papers.arxiv_2205_04576

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate Distributions ContDiff

/-! ### 1. Main Theorems (`thm:RHvsGRH` and `thm:RHvsGRH2`) -/

private lemma riemannHypothesis_implies_principal_quasiRH
    (hRH : RiemannHypothesis) {q : ℕ} [NeZero q] :
    (1 : DirichletCharacter ℂ q).QuasiRiemannHypothesis (9 / 10) := by
  have h12 : (1 : DirichletCharacter ℂ q).QuasiRiemannHypothesis (1 / 2) :=
    (DirichletCharacter.quasiRiemannHypothesis_one_half_iff q).mpr hRH
  exact h12.mono (by norm_num)

/-- Assuming `RiemannHypothesis`, if for every smooth compactly supported test function
$B \in C_c^\infty(\mathbb{R}^+)$, every reduced rational $\xi = m / q$ with $0 < m < q$ and
$(m, q) = 1$, and every $\varepsilon > 0$, the repaired weighted zeta-zero sum bound
$$\sum_{\rho} \xi^{-1/2 - i\mathrm{Im}\,\rho}\,\mathcal{Z}(\rho)\,
    B\!\left(\frac{\mathrm{Im}\,\rho}{2\pi \xi X}\right)
  + \frac{\mu(q)}{\varphi(q)} \sum_{n \ge 1} \Lambda(n)\,B\!\left(\frac{n}{X}\right)
  \ll_{\xi, B, \varepsilon} X^{9 / 10 + \varepsilon}$$
holds for all $X > X_B$, then `GeneralizedQuasiRiemannHypothesis (9 / 10)` holds. -/
theorem generalizedQuasiRiemannHypothesis_nine_tenths_of_zetaZero_bound
    (hRH : RiemannHypothesis)
    (hbound : ∀ (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {q m : ℕ} [NeZero q],
      0 < m → m < q → Nat.Coprime m q → ∀ {ε : ℝ}, 0 < ε →
        ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
          ‖(∑' i : Complex.ZetaZeroIdx,
                (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^
                  ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
                zetaZeroPhase (Complex.zetaZeroVal i) *
                B ((Complex.zetaZeroVal i).im /
                  (2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X))) +
              ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
                (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
            C * X ^ (9 / 10 + ε)) :
    GeneralizedQuasiRiemannHypothesis (9 / 10) := by
  classical
  rw [generalizedQuasiRiemannHypothesis_iff]
  intro q hq_inst χ
  by_cases hχ1 : χ = 1
  · subst hχ1
    exact riemannHypothesis_implies_principal_quasiRH hRH
  · -- Reduce to the primitive character inducing `χ`.
    rw [← DirichletCharacter.quasiRiemannHypothesis_primitiveCharacter_iff χ
      (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    set q' : ℕ := χ.conductor
    let _ : NeZero q' := inferInstance
    let χ' : DirichletCharacter ℂ q' := χ.primitiveCharacter
    have hχ'_prim : χ'.IsPrimitive := χ.primitiveCharacter_isPrimitive
    have hχ'_ne1 : χ' ≠ 1 := by
      intro h1
      have hcond_eq : χ'.conductor = q' :=
        (DirichletCharacter.isPrimitive_def (χ := χ')).mp hχ'_prim
      have hcond1 : q' = 1 := by
        rw [← hcond_eq]
        exact DirichletCharacter.eq_one_iff_conductor_eq_one.mp h1
      exact hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hcond1)
    have hq'_gt1 : 1 < q' := by
      have hpos : 0 < q' := NeZero.pos q'
      have hne1 : q' ≠ 1 := fun h1 ↦ hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
      omega
    rw [quasiRiemannHypothesis_iff_forall_testFunction_bound_cutoffX hχ'_ne1 (by norm_num)]
    intro B ε hε
    let Mset : Finset ℕ := (Finset.Ioo 0 q').filter (fun m ↦ Nat.Coprime m q')
    have hper_m : ∀ m : ℕ, 0 < m → m < q' → Nat.Coprime m q' →
        ∃ C_m : ℝ, 0 < C_m ∧ ∀ X : ℝ, cutoffX B < X →
          ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
              ((ArithmeticFunction.moebius q' : ℂ) / (Nat.totient q' : ℂ)) *
                (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
            C_m * X ^ (9 / 10 + ε) := by
      intro m hm_pos hm_lt hcop
      have hξ_pos : (0 : ℝ) < (m : ℝ) / (q' : ℝ) := by positivity
      obtain ⟨C₁, hC₁_pos, hC₁⟩ :=
        exists_norm_vonMangoldt_twist_add_zetaZero_sum_le hRH hξ_pos B
      obtain ⟨C₂, hC₂_pos, hC₂⟩ := hbound B hm_pos hm_lt hcop hε
      refine ⟨C₁ + C₂, by positivity, fun X hX ↦ ?_⟩
      have hX_ge1 : 1 ≤ X := by linarith [ten_le_cutoffX B]
      have hpow : X ^ (9 / 10 : ℝ) ≤ X ^ (9 / 10 + ε) :=
        Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
      let S_tw : ℂ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
        (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)
      let S_Z : ℂ := ∑' i : Complex.ZetaZeroIdx,
        (((m : ℝ) / (q' : ℝ) : ℝ) : ℂ) ^
            ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
          zetaZeroPhase (Complex.zetaZeroVal i) *
          B ((Complex.zetaZeroVal i).im / (2 * Real.pi * ((m : ℝ) / (q' : ℝ)) * X))
      let F_q : ℂ := ((ArithmeticFunction.moebius q' : ℂ) / (Nat.totient q' : ℂ)) *
        (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))
      have hid : S_tw - F_q = (S_tw + S_Z) - (S_Z + F_q) := by ring
      have h1 : ‖S_tw + S_Z‖ ≤ C₁ * X ^ (9 / 10 + ε) :=
        (hC₁ X hX).trans (mul_le_mul_of_nonneg_left hpow hC₁_pos.le)
      have h2 : ‖S_Z + F_q‖ ≤ C₂ * X ^ (9 / 10 + ε) := hC₂ X hX
      change ‖S_tw - F_q‖ ≤ (C₁ + C₂) * X ^ (9 / 10 + ε)
      rw [hid]
      calc ‖(S_tw + S_Z) - (S_Z + F_q)‖
          ≤ ‖S_tw + S_Z‖ + ‖S_Z + F_q‖ := norm_sub_le _ _
        _ ≤ C₁ * X ^ (9 / 10 + ε) + C₂ * X ^ (9 / 10 + ε) := add_le_add h1 h2
        _ = (C₁ + C₂) * X ^ (9 / 10 + ε) := by ring
    have hchoose : ∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧
        (m ∈ Mset → ∀ X : ℝ, cutoffX B < X →
          ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
              ((ArithmeticFunction.moebius q' : ℂ) / (Nat.totient q' : ℂ)) *
                (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
            C_m * X ^ (9 / 10 + ε)) := by
      intro m
      by_cases hm : m ∈ Mset
      · obtain ⟨hm_ioo, hcop⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm_pos, hm_lt⟩ := Finset.mem_Ioo.mp hm_ioo
        obtain ⟨C_m, hC_m_pos, hC_m⟩ := hper_m m hm_pos hm_lt hcop
        exact ⟨C_m, hC_m_pos, fun _ ↦ hC_m⟩
      · exact ⟨1, zero_lt_one, fun h ↦ (hm h).elim⟩
    choose C_m hC_m_pos hC_m_bd using hchoose
    let C_sum : ℝ := ∑ m ∈ Mset, C_m m
    have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun m _ ↦ (hC_m_pos m).le
    let pre : ℂ := gaussSum χ' ZMod.stdAddChar / (q' : ℂ)
    refine ⟨‖pre‖ * C_sum + 1, by positivity, fun X hX ↦ ?_⟩
    have hX_pos : 0 < X := (cutoffX_pos B).trans hX
    obtain ⟨_, b, ha_pos, hab, hsupp⟩ := exists_Icc_tsupport_subset B
    have hb_pos : 0 < b := ha_pos.trans hab
    have hb_supp : tsupport (B : ℝ → ℂ) ⊆ Set.Iic b := hsupp.trans fun _ hu ↦ hu.2
    let N : ℕ := ⌊b * X⌋₊ + 2
    have hN_gt : b * X < (N : ℝ) := by
      dsimp only [N]; push_cast; linarith [Nat.lt_floor_add_one (b * X)]
    let F_q : ℂ := ((ArithmeticFunction.moebius q' : ℂ) / (Nat.totient q' : ℂ)) *
      (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))
    have hcalcu :
        (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ' n * B ((n : ℝ) / X)) =
          pre * ∑ m ∈ Mset, starRingEnd ℂ (χ' m) *
            ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
              F_q) := by
      have htsum_chi :
          (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ' n * B ((n : ℝ) / X)) =
            ∑ n ∈ Finset.Ico 1 N,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ' n * B ((n : ℝ) / X) :=
        tsum_mul_testFunction_eq_sum_Ico _ (by simp) hb_supp hX_pos hN_gt
      have htsum_m : ∀ m : ℕ,
          (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
              (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) =
            ∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
              (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X) :=
        fun m ↦ tsum_mul_testFunction_eq_sum_Ico _ (by simp) hb_supp hX_pos hN_gt
      have horth : (∑ m ∈ Mset, starRingEnd ℂ (χ' m) * F_q) = 0 := by
        rw [← Finset.sum_mul, sum_conj_dirichletCharacter_coprime_eq_zero hχ'_ne1, zero_mul]
      calc (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * χ' n * B ((n : ℝ) / X))
          = ∑ n ∈ Finset.Ico 1 N,
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ' n * B ((n : ℝ) / X) := htsum_chi
        _ = ∑ n ∈ Finset.Ico 1 N,
              pre * ∑ m ∈ Mset, starRingEnd ℂ (χ' m) *
                ((ArithmeticFunction.vonMangoldt n : ℂ) *
                  (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) *
                  B ((n : ℝ) / X)) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [primitive_dirichletCharacter_eq_gaussSum_div_mul_sum_fourierChar hq'_gt1 hχ'_prim n]
            dsimp only [pre, Mset]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = pre * ∑ m ∈ Mset, starRingEnd ℂ (χ' m) *
              (∑ n ∈ Finset.Ico 1 N, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
        _ = pre * ∑ m ∈ Mset, starRingEnd ℂ (χ' m) *
              (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) := by
            congr 1
            exact Finset.sum_congr rfl fun m _ ↦ by rw [htsum_m m]
        _ = pre * ((∑ m ∈ Mset, starRingEnd ℂ (χ' m) *
              (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X))) -
              ∑ m ∈ Mset, starRingEnd ℂ (χ' m) * F_q) := by rw [horth, sub_zero]
        _ = pre * ∑ m ∈ Mset, starRingEnd ℂ (χ' m) *
              ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
                F_q) := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcalcu, norm_mul]
    have hnorm_sum :
        ‖∑ m ∈ Mset, starRingEnd ℂ (χ' m) *
            ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
              F_q)‖ ≤ C_sum * X ^ (9 / 10 + ε) := by
      calc ‖∑ m ∈ Mset, starRingEnd ℂ (χ' m) *
              ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                  (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
                F_q)‖
          ≤ ∑ m ∈ Mset, ‖starRingEnd ℂ (χ' m) *
              ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                  (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
                F_q)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Mset, C_m m * X ^ (9 / 10 + ε) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            rw [norm_mul, Complex.norm_conj]
            have hχ_le : ‖χ' m‖ ≤ 1 := χ'.norm_le_one m
            calc ‖χ' m‖ * ‖(∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                    (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
                    F_q‖
                ≤ 1 * (C_m m * X ^ (9 / 10 + ε)) :=
                  mul_le_mul hχ_le (hC_m_bd m hm X hX) (norm_nonneg _) zero_le_one
              _ = C_m m * X ^ (9 / 10 + ε) := one_mul _
        _ = C_sum * X ^ (9 / 10 + ε) := by rw [← Finset.sum_mul]
    calc ‖pre‖ * ‖∑ m ∈ Mset, starRingEnd ℂ (χ' m) *
            ((∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
                (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q' : ℝ))) : ℂ) * B ((n : ℝ) / X)) -
              F_q)‖
        ≤ ‖pre‖ * (C_sum * X ^ (9 / 10 + ε)) := mul_le_mul_of_nonneg_left hnorm_sum (norm_nonneg _)
      _ = (‖pre‖ * C_sum) * X ^ (9 / 10 + ε) := by ring
      _ ≤ (‖pre‖ * C_sum + 1) * X ^ (9 / 10 + ε) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Assuming `RiemannHypothesis` and `GeneralizedQuasiRiemannHypothesis (9 / 10)`, for every
smooth compactly supported test function $B \in C_c^\infty(\mathbb{R}^+)$, every reduced positive
rational $\xi = m / q$ with $0 < m$ and $(m, q) = 1$, and every $\varepsilon > 0$, there exists
$C > 0$ such that for all $X > X_B$,
$$\left\|\sum_{\rho} \xi^{-1/2 - i\mathrm{Im}\,\rho}\,\mathcal{Z}(\rho)\,
    B\!\left(\frac{\mathrm{Im}\,\rho}{2\pi \xi X}\right)
  + \frac{\mu(q)}{\varphi(q)} \sum_{n \ge 1} \Lambda(n)\,B\!\left(\frac{n}{X}\right)\right\|
  \le C X^{9 / 10 + \varepsilon}.$$ -/
theorem exists_norm_zetaZero_sum_add_moebius_le_of_GQRH
    (hRH : RiemannHypothesis)
    (hGRH : GeneralizedQuasiRiemannHypothesis (9 / 10))
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    {q m : ℕ} [NeZero q] (hm_pos : 0 < m) (hcop : Nat.Coprime m q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
      ‖(∑' i : Complex.ZetaZeroIdx,
            (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^
              ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
            zetaZeroPhase (Complex.zetaZeroVal i) *
            B ((Complex.zetaZeroVal i).im /
              (2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X))) +
          ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
            (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
        C * X ^ (9 / 10 + ε) := by
  have hξ_pos : (0 : ℝ) < (m : ℝ) / (q : ℝ) := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
    exact div_pos (Nat.cast_pos.mpr hm_pos) hq_pos
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_vonMangoldt_twist_add_zetaZero_sum_le hRH hξ_pos B
  have hmodGRH : DirichletCharacter.ModQuasiRiemannHypothesis q (9 / 10) :=
    hGRH.modQuasiRiemannHypothesis q
  obtain ⟨C₂, hC₂_pos, hC₂⟩ :=
    exists_norm_vonMangoldt_fourierChar_sub_moebius_le hcop (by norm_num) hmodGRH B hε
  refine ⟨C₁ + C₂, by positivity, fun X hX ↦ ?_⟩
  have hX_ge1 : 1 ≤ X := by linarith [ten_le_cutoffX B]
  have hpow : X ^ (9 / 10 : ℝ) ≤ X ^ (9 / 10 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  let S_tw : ℂ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
    (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) * B ((n : ℝ) / X)
  let S_Z : ℂ := ∑' i : Complex.ZetaZeroIdx,
    (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^
        ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
      zetaZeroPhase (Complex.zetaZeroVal i) *
      B ((Complex.zetaZeroVal i).im / (2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X))
  let F_q : ℂ := ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
    (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))
  have hid : S_Z + F_q = (S_tw + S_Z) - (S_tw - F_q) := by ring
  have h1 : ‖S_tw + S_Z‖ ≤ C₁ * X ^ (9 / 10 + ε) :=
    (hC₁ X hX).trans (mul_le_mul_of_nonneg_left hpow hC₁_pos.le)
  have h2 : ‖S_tw - F_q‖ ≤ C₂ * X ^ (9 / 10 + ε) := hC₂ X hX_ge1
  change ‖S_Z + F_q‖ ≤ (C₁ + C₂) * X ^ (9 / 10 + ε)
  rw [hid]
  calc ‖(S_tw + S_Z) - (S_tw - F_q)‖
      ≤ ‖S_tw + S_Z‖ + ‖S_tw - F_q‖ := norm_sub_le _ _
    _ ≤ C₁ * X ^ (9 / 10 + ε) + C₂ * X ^ (9 / 10 + ε) := add_le_add h1 h2
    _ = (C₁ + C₂) * X ^ (9 / 10 + ε) := by ring

/-- Combined equivalence under `RiemannHypothesis`: `GeneralizedQuasiRiemannHypothesis (9 / 10)`
holds if and only if the repaired weighted zeta-zero sum bound holds for every
$B \in C_c^\infty(\mathbb{R}^+)$, every reduced rational $\xi = m / q$ with $0 < m < q$ and
$(m, q) = 1$, and every $\varepsilon > 0$. -/
theorem generalizedQuasiRiemannHypothesis_nine_tenths_iff_zetaZero_bound
    (hRH : RiemannHypothesis) :
    GeneralizedQuasiRiemannHypothesis (9 / 10) ↔
      ∀ (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {q m : ℕ} [NeZero q],
        0 < m → m < q → Nat.Coprime m q → ∀ {ε : ℝ}, 0 < ε →
          ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
            ‖(∑' i : Complex.ZetaZeroIdx,
                  (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^
                    ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
                  zetaZeroPhase (Complex.zetaZeroVal i) *
                  B ((Complex.zetaZeroVal i).im /
                    (2 * Real.pi * ((m : ℝ) / (q : ℝ)) * X))) +
                ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
                  (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
              C * X ^ (9 / 10 + ε) :=
  ⟨fun hGRH B _ _ _ hm_pos _ hcop _ hε ↦
      exists_norm_zetaZero_sum_add_moebius_le_of_GQRH hRH hGRH B hm_pos hcop hε,
    generalizedQuasiRiemannHypothesis_nine_tenths_of_zetaZero_bound hRH⟩

/-! ### 2. Compiling Disproofs of Source Statement Discrepancies -/

/-- Under `RiemannHypothesis`, the unrescaled weighted zeta-zero sum bound—omitting the factor
$\xi^{-1/2}$ and evaluating $B(\gamma / (2\pi X))$ instead of $B(\gamma / (2\pi \xi X))$—fails at
$q = 2$, $m = 1$ ($\xi = 1 / 2$), $B = \mathrm{bumpIoi}$, and $\varepsilon = 1 / 20$. -/
theorem not_literal_eq_superbound_of_RH (hRH : RiemannHypothesis) :
    ¬ ∀ (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) {q m : ℕ} [NeZero q],
        0 < m → m < q → Nat.Coprime m q → ∀ {ε : ℝ}, 0 < ε →
          ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
            ‖(∑' i : Complex.ZetaZeroIdx,
                  (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) ^ (-((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
                  zetaZeroPhase (Complex.zetaZeroVal i) *
                  B ((Complex.zetaZeroVal i).im / (2 * Real.pi * X))) +
                ((ArithmeticFunction.moebius q : ℂ) / (Nat.totient q : ℂ)) *
                  (∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * B ((n : ℝ) / X))‖ ≤
              C * X ^ (9 / 10 + ε) := by
  intro hlit
  -- Instantiate the literal bound at `B = bumpIoi`, `q = 2`, `m = 1`, `ε = 1 / 20`.
  have hcop : Nat.Coprime 1 2 := Nat.coprime_one_left 2
  obtain ⟨C_lit, hC_lit_pos, hC_lit⟩ :=
    hlit bumpIoi (q := 2) (m := 1) (by norm_num) (by norm_num) hcop (ε := 1 / 20) (by norm_num)
  -- Unconditional `ModQuasiRiemannHypothesis 2 (9 / 10)` (there are no nonprincipal characters
  -- mod 2), so the repaired bound holds at `q = 2`, `m = 1`, `ξ = 1 / 2`, `ε = 1 / 20`.
  have hξ_pos : (0 : ℝ) < (1 : ℝ) / (2 : ℝ) := by norm_num
  obtain ⟨C_tw, hC_tw_pos, hC_tw⟩ :=
    exists_norm_vonMangoldt_twist_add_zetaZero_sum_le hRH hξ_pos bumpIoi
  have hmod2 : DirichletCharacter.ModQuasiRiemannHypothesis 2 (9 / 10) :=
    DirichletCharacter.modQuasiRiemannHypothesis_mod_two (9 / 10)
  obtain ⟨C_al, hC_al_pos, hC_al⟩ :=
    exists_norm_vonMangoldt_fourierChar_sub_moebius_le (q := 2) (m := 1) hcop
      (by norm_num : (1 / 2 : ℝ) ≤ 9 / 10) hmod2 bumpIoi (ε := 1 / 20) (by norm_num)
  -- Unweighted RH asymptotic for `bumpIoi`.
  obtain ⟨C_rh, hC_rh_pos, hC_rh⟩ :=
    exists_norm_vonMangoldt_testFunction_sub_main_le_of_RH hRH bumpIoi
  -- Key positive integral `I₀ = ∫ u > 0, (bumpIoi u).re > 0`.
  set I₀ : ℝ := ∫ u in Set.Ioi (0 : ℝ), (bumpIoi u).re
  have hI₀_pos : 0 < I₀ := integral_bumpIoi_re_pos
  have hI₀_eq : (∫ u in Set.Ioi (0 : ℝ), (bumpIoi u : ℂ)) = (I₀ : ℂ) := integral_bumpIoi_eq
  -- Compute `μ(2) / φ(2) = -1`.
  have hmu_phi : ((ArithmeticFunction.moebius 2 : ℂ) / (Nat.totient 2 : ℂ)) = -1 := by
    have hmu : ArithmeticFunction.moebius 2 = -1 := by
      simpa using ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have hphi : Nat.totient 2 = 1 := Nat.totient_two
    rw [hmu, hphi]
    norm_num
  -- Relate the literal zero sum at `X` to the repaired zero sum at `2 * X`!
  -- Notice `1 / (2 * π * (1/2) * (2 * X)) = 1 / (2 * π * X)`, so the `bumpIoi` arguments match,
  -- while the prefactor differs by `(1/2)^(-1/2) = √2`!
  let Z_lit (X : ℝ) : ℂ :=
    ∑' i : Complex.ZetaZeroIdx,
      (((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ^ (-((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
      zetaZeroPhase (Complex.zetaZeroVal i) *
      bumpIoi ((Complex.zetaZeroVal i).im / (2 * Real.pi * X))
  let Z_rep (Y : ℝ) : ℂ :=
    ∑' i : Complex.ZetaZeroIdx,
      (((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ^
        ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) *
      zetaZeroPhase (Complex.zetaZeroVal i) *
      bumpIoi ((Complex.zetaZeroVal i).im / (2 * Real.pi * ((1 : ℝ) / (2 : ℝ)) * Y))
  let S_B (X : ℝ) : ℂ :=
    ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) * bumpIoi ((n : ℝ) / X)
  have hZ_scale : ∀ X : ℝ, Z_rep (2 * X) = (((Real.sqrt 2 : ℝ) : ℂ)) * Z_lit X := by
    intro X
    dsimp only [Z_rep, Z_lit]
    rw [← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    have harg : (Complex.zetaZeroVal i).im / (2 * Real.pi * ((1 : ℝ) / (2 : ℝ)) * (2 * X)) =
        (Complex.zetaZeroVal i).im / (2 * Real.pi * X) := by ring
    rw [harg]
    have hne : (((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ≠ 0 := by norm_num
    have hsplit : (((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ^
          ((-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I) =
        (((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ^ (-1 / 2 : ℂ) *
          (((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ^ (-((Complex.zetaZeroVal i).im : ℂ) * Complex.I) := by
      have hexp : (-1 / 2 : ℂ) - ((Complex.zetaZeroVal i).im : ℂ) * Complex.I =
          (-1 / 2 : ℂ) + (-((Complex.zetaZeroVal i).im : ℂ) * Complex.I) := by ring
      rw [hexp, Complex.cpow_add _ _ hne]
    have hsqrt2 : (((1 : ℝ) / (2 : ℝ) : ℝ) : ℂ) ^ (-1 / 2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
      have hreal : ((1 : ℝ) / 2) ^ (-1 / 2 : ℝ) = Real.sqrt 2 := by
        rw [one_div, Real.inv_rpow (by norm_num),
          show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, Real.sqrt_eq_rpow]
      rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num),
        hreal]
    rw [hsplit, hsqrt2]
    ring
  -- For `X > cutoffX bumpIoi`, combine:
  -- 1. `‖Z_lit X - S_B X‖ ≤ C_lit * X^(19/20)` (from `hC_lit` and `hmu_phi`)
  -- 2. `‖Z_rep (2*X) - S_B (2*X)‖ ≤ (C_tw + C_al) * (2*X)^(19/20)` (from `hC_tw`, `hC_al`)
  -- 3. `‖S_B X - I₀ * X‖ ≤ C_rh * X^(1/2)` and `‖S_B (2*X) - I₀ * (2*X)‖ ≤ C_rh * (2*X)^(1/2)`
  -- Hence `‖(2 - √2) * I₀ * X‖ ≤ K * X^(19/20)` for all `X > cutoffX bumpIoi`, contradiction!
  have hcoeff_pos : 0 < (2 - Real.sqrt 2) * I₀ := by
    have hlt : Real.sqrt 2 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact mul_pos (by linarith) hI₀_pos
  let K : ℝ := Real.sqrt 2 * C_lit + (C_tw + C_al) * (2 : ℝ) ^ (19 / 20 : ℝ) +
    Real.sqrt 2 * C_rh + C_rh * (2 : ℝ) ^ (1 / 2 : ℝ)
  have hK_pos : 0 < K := by positivity
  let X : ℝ := max (cutoffX bumpIoi + 1) ((K / ((2 - Real.sqrt 2) * I₀) + 1) ^ (20 : ℕ))
  have hX_cut : cutoffX bumpIoi < X := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hX_ge10 : 10 ≤ X := (ten_le_cutoffX bumpIoi).trans hX_cut.le
  have hX_ge1 : 1 ≤ X := by linarith
  have hX_pos : 0 < X := by linarith
  have h2X_cut : cutoffX bumpIoi < 2 * X := by linarith
  have h2X_ge1 : 1 ≤ 2 * X := by linarith
  -- Bound `Z_lit X - S_B X`.
  have h1 : ‖Z_lit X - S_B X‖ ≤ C_lit * X ^ (19 / 20 : ℝ) := by
    have h := hC_lit X hX_cut
    rw [hmu_phi, neg_one_mul, ← sub_eq_add_neg] at h
    have hexp : (9 / 10 : ℝ) + 1 / 20 = 19 / 20 := by norm_num
    rw [hexp] at h
    simpa only [Z_lit, S_B, Nat.cast_one, Nat.cast_ofNat] using h
  -- Bound `Z_rep (2 * X) - S_B (2 * X)`.
  have h2 : ‖Z_rep (2 * X) - S_B (2 * X)‖ ≤ (C_tw + C_al) * (2 * X) ^ (19 / 20 : ℝ) := by
    let S_tw2 : ℂ := ∑' n : ℕ, (ArithmeticFunction.vonMangoldt n : ℂ) *
      (Real.fourierChar (-(n : ℝ) * ((1 : ℝ) / (2 : ℝ))) : ℂ) * bumpIoi ((n : ℝ) / (2 * X))
    have htw := hC_tw (2 * X) h2X_cut
    have hal := hC_al (2 * X) h2X_ge1
    rw [hmu_phi, neg_one_mul, sub_neg_eq_add] at hal
    have hexp : (9 / 10 : ℝ) + 1 / 20 = 19 / 20 := by norm_num
    rw [hexp] at hal
    have hal' : ‖S_tw2 + S_B (2 * X)‖ ≤ C_al * (2 * X) ^ (19 / 20 : ℝ) := by
      simpa only [S_tw2, S_B, Nat.cast_one, Nat.cast_ofNat] using hal
    have hpow2 : (2 * X) ^ (9 / 10 : ℝ) ≤ (2 * X) ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h2X_ge1 (by norm_num)
    have htw' : ‖S_tw2 + Z_rep (2 * X)‖ ≤ C_tw * (2 * X) ^ (19 / 20 : ℝ) :=
      htw.trans (mul_le_mul_of_nonneg_left hpow2 hC_tw_pos.le)
    have hid : Z_rep (2 * X) - S_B (2 * X) = (S_tw2 + Z_rep (2 * X)) - (S_tw2 + S_B (2 * X)) := by
      ring
    rw [hid]
    calc ‖(S_tw2 + Z_rep (2 * X)) - (S_tw2 + S_B (2 * X))‖
        ≤ ‖S_tw2 + Z_rep (2 * X)‖ + ‖S_tw2 + S_B (2 * X)‖ := norm_sub_le _ _
      _ ≤ C_tw * (2 * X) ^ (19 / 20 : ℝ) + C_al * (2 * X) ^ (19 / 20 : ℝ) := add_le_add htw' hal'
      _ = (C_tw + C_al) * (2 * X) ^ (19 / 20 : ℝ) := by ring
  -- Bound `S_B X - X * I₀` and `S_B (2 * X) - 2 * X * I₀`.
  have h3 : ‖S_B X - (X : ℂ) * (I₀ : ℂ)‖ ≤ C_rh * X ^ (1 / 2 : ℝ) := by
    simpa only [S_B, hI₀_eq] using hC_rh X hX_cut
  have h4 : ‖S_B (2 * X) - ((2 * X : ℝ) : ℂ) * (I₀ : ℂ)‖ ≤ C_rh * (2 * X) ^ (1 / 2 : ℝ) := by
    simpa only [S_B, hI₀_eq] using hC_rh (2 * X) h2X_cut
  -- Algebraic identity isolating `((2 - √2) * I₀ * X : ℂ)`.
  have hmain_id : (((2 - Real.sqrt 2) * I₀ * X : ℝ) : ℂ) =
      (((Real.sqrt 2 : ℝ) : ℂ) * (Z_lit X - S_B X)) - (Z_rep (2 * X) - S_B (2 * X)) +
        (((Real.sqrt 2 : ℝ) : ℂ) * (S_B X - (X : ℂ) * (I₀ : ℂ))) -
        (S_B (2 * X) - ((2 * X : ℝ) : ℂ) * (I₀ : ℂ)) := by
    rw [hZ_scale X]
    push_cast
    ring
  have hnorm_lhs : ‖(((2 - Real.sqrt 2) * I₀ * X : ℝ) : ℂ)‖ = (2 - Real.sqrt 2) * I₀ * X := by
    rw [Complex.norm_of_nonneg (mul_nonneg hcoeff_pos.le hX_pos.le)]
  have hupper : (2 - Real.sqrt 2) * I₀ * X ≤ K * X ^ (19 / 20 : ℝ) := by
    rw [← hnorm_lhs, hmain_id]
    have htri1 := norm_sub_le
      ((((Real.sqrt 2 : ℝ) : ℂ) * (Z_lit X - S_B X)) - (Z_rep (2 * X) - S_B (2 * X)) +
        (((Real.sqrt 2 : ℝ) : ℂ) * (S_B X - (X : ℂ) * (I₀ : ℂ))))
      (S_B (2 * X) - ((2 * X : ℝ) : ℂ) * (I₀ : ℂ))
    have htri2 := norm_add_le
      ((((Real.sqrt 2 : ℝ) : ℂ) * (Z_lit X - S_B X)) - (Z_rep (2 * X) - S_B (2 * X)))
      (((Real.sqrt 2 : ℝ) : ℂ) * (S_B X - (X : ℂ) * (I₀ : ℂ)))
    have htri3 := norm_sub_le
      (((Real.sqrt 2 : ℝ) : ℂ) * (Z_lit X - S_B X))
      (Z_rep (2 * X) - S_B (2 * X))
    have hn1 : ‖((Real.sqrt 2 : ℝ) : ℂ) * (Z_lit X - S_B X)‖ ≤
        Real.sqrt 2 * C_lit * X ^ (19 / 20 : ℝ) := by
      rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg 2)]
      calc Real.sqrt 2 * ‖Z_lit X - S_B X‖
          ≤ Real.sqrt 2 * (C_lit * X ^ (19 / 20 : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)
        _ = Real.sqrt 2 * C_lit * X ^ (19 / 20 : ℝ) := by ring
    have hn2 : ‖Z_rep (2 * X) - S_B (2 * X)‖ ≤
        (C_tw + C_al) * (2 : ℝ) ^ (19 / 20 : ℝ) * X ^ (19 / 20 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hX_pos.le] at h2
      linarith
    have hpow_half : X ^ (1 / 2 : ℝ) ≤ X ^ (19 / 20 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hn3 : ‖((Real.sqrt 2 : ℝ) : ℂ) * (S_B X - (X : ℂ) * (I₀ : ℂ))‖ ≤
        Real.sqrt 2 * C_rh * X ^ (19 / 20 : ℝ) := by
      rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg 2)]
      calc Real.sqrt 2 * ‖S_B X - (X : ℂ) * (I₀ : ℂ)‖
          ≤ Real.sqrt 2 * (C_rh * X ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg 2)
        _ ≤ Real.sqrt 2 * (C_rh * X ^ (19 / 20 : ℝ)) := by gcongr
        _ = Real.sqrt 2 * C_rh * X ^ (19 / 20 : ℝ) := by ring
    have hn4 : ‖S_B (2 * X) - ((2 * X : ℝ) : ℂ) * (I₀ : ℂ)‖ ≤
        C_rh * (2 : ℝ) ^ (1 / 2 : ℝ) * X ^ (19 / 20 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hX_pos.le] at h4
      calc ‖S_B (2 * X) - ((2 * X : ℝ) : ℂ) * (I₀ : ℂ)‖
          ≤ C_rh * ((2 : ℝ) ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) := h4
        _ ≤ C_rh * ((2 : ℝ) ^ (1 / 2 : ℝ) * X ^ (19 / 20 : ℝ)) := by gcongr
        _ = C_rh * (2 : ℝ) ^ (1 / 2 : ℝ) * X ^ (19 / 20 : ℝ) := by ring
    dsimp only [K]
    linarith
  -- Compare `X ^ (1 / 20)` against `K / ((2 - √2) * I₀)` for contradiction.
  have hX_split : X = X ^ (1 / 20 : ℝ) * X ^ (19 / 20 : ℝ) := by
    rw [← Real.rpow_add hX_pos]
    norm_num
  have hX20_le : X ^ (1 / 20 : ℝ) ≤ K / ((2 - Real.sqrt 2) * I₀) := by
    rw [le_div_iff₀ hcoeff_pos]
    have hmul : (2 - Real.sqrt 2) * I₀ * X ^ (1 / 20 : ℝ) * X ^ (19 / 20 : ℝ) ≤
        K * X ^ (19 / 20 : ℝ) := by
      calc (2 - Real.sqrt 2) * I₀ * X ^ (1 / 20 : ℝ) * X ^ (19 / 20 : ℝ)
          = (2 - Real.sqrt 2) * I₀ * (X ^ (1 / 20 : ℝ) * X ^ (19 / 20 : ℝ)) := by ring
        _ = (2 - Real.sqrt 2) * I₀ * X := by rw [← hX_split]
        _ ≤ K * X ^ (19 / 20 : ℝ) := hupper
    have hcancel := le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hX_pos (19 / 20 : ℝ))
    linarith
  have hX20_gt : K / ((2 - Real.sqrt 2) * I₀) + 1 ≤ X ^ (1 / 20 : ℝ) := by
    have hbase_nn : 0 ≤ K / ((2 - Real.sqrt 2) * I₀) + 1 := by positivity
    have hle : (K / ((2 - Real.sqrt 2) * I₀) + 1) ^ (20 : ℕ) ≤ X := le_max_right _ _
    have hrpow := Real.rpow_le_rpow (pow_nonneg hbase_nn 20) hle (by norm_num : (0 : ℝ) ≤ 1 / 20)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn] at hrpow
    simpa [show (20 : ℝ) * (1 / 20 : ℝ) = 1 by norm_num] using hrpow
  linarith

private def oddCharModThreeInt : ZMod 3 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => -1

private lemma oddCharModThreeInt_mul (a b : ZMod 3) :
    oddCharModThreeInt (a * b) = oddCharModThreeInt a * oddCharModThreeInt b := by
  decide +revert

private noncomputable def oddCharModThree : DirichletCharacter ℂ 3 where
  toFun a := (oddCharModThreeInt a : ℂ)
  map_one' := by simp [oddCharModThreeInt]
  map_mul' a b := by
    rw [oddCharModThreeInt_mul, Int.cast_mul]
  map_nonunit' a ha := by
    fin_cases a
    · simp [oddCharModThreeInt]
    · exact (ha isUnit_one).elim
    · have hu : IsUnit (2 : ZMod 3) := isUnit_iff_exists_inv.mpr ⟨2, by decide⟩
      exact (ha hu).elim

private lemma oddCharModThree_ne_one : oddCharModThree ≠ 1 := by
  intro h1
  have h2 := DFunLike.congr_fun h1 (2 : ZMod 3)
  have hu : IsUnit (2 : ZMod 3) := isUnit_iff_exists_inv.mpr ⟨2, by decide⟩
  rw [MulChar.one_apply hu] at h2
  have hval : oddCharModThree (2 : ZMod 3) = -1 := by
    change ((oddCharModThreeInt (2 : ZMod 3) : ℤ) : ℂ) = -1
    norm_num [oddCharModThreeInt]
  rw [hval] at h2
  norm_num at h2

private lemma oddCharModThree_neg_one : oddCharModThree (-1 : ZMod 3) = -1 := by
  change ((oddCharModThreeInt (-1 : ZMod 3) : ℤ) : ℂ) = -1
  rw [show oddCharModThreeInt (-1 : ZMod 3) = -1 by decide]
  norm_num

private lemma oddCharModThree_isPrimitive : oddCharModThree.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : oddCharModThree.conductor ∣ 3 :=
    DirichletCharacter.conductor_dvd_level oddCharModThree
  have hne1 : oddCharModThree.conductor ≠ 1 := fun h1 ↦
    oddCharModThree_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact (hne1 h1).elim
  · exact h3

/-- Disproof of the extra $\chi(-1)$ factor in the primitive Gauss-sum Fourier inversion: for the
primitive odd Dirichlet character modulo $3$ and $n = 1$,
$\chi(1) = 1 \ne -1 = \frac{\chi(-1)\,\tau(\chi)}{3} \sum_{0 < m < 3,\, (m, 3) = 1}
\overline{\chi}(m)\,\mathbf{e}(-m / 3)$. -/
theorem not_literal_eq_chi_basic :
    ¬ ∀ {q : ℕ} [NeZero q], 1 < q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ n : ℕ,
        χ n = (χ (-1) * gaussSum χ ZMod.stdAddChar / (q : ℂ)) *
          ∑ m ∈ (Finset.Ioo 0 q).filter (fun m ↦ Nat.Coprime m q),
            starRingEnd ℂ (χ m) *
              (Real.fourierChar (-(n : ℝ) * ((m : ℝ) / (q : ℝ))) : ℂ) := by
  intro hlit
  have hbad := hlit (q := 3) (by norm_num) oddCharModThree oddCharModThree_isPrimitive 1
  have hgood := primitive_dirichletCharacter_eq_gaussSum_div_mul_sum_fourierChar
    (q := 3) (by norm_num) oddCharModThree_isPrimitive 1
  have hχ1 : oddCharModThree (1 : ℕ) = 1 := by simp
  rw [hχ1, oddCharModThree_neg_one] at hbad
  rw [hχ1] at hgood
  set S : ℂ := ∑ m ∈ (Finset.Ioo 0 3).filter (fun m ↦ Nat.Coprime m 3),
    starRingEnd ℂ (oddCharModThree m) *
      (Real.fourierChar (-((1 : ℕ) : ℝ) * ((m : ℝ) / ((3 : ℕ) : ℝ))) : ℂ)
  have hbad' : (1 : ℂ) = (-1 * gaussSum oddCharModThree ZMod.stdAddChar / ((3 : ℕ) : ℂ)) * S :=
    hbad
  have hgood' : (1 : ℂ) = (gaussSum oddCharModThree ZMod.stdAddChar / ((3 : ℕ) : ℂ)) * S :=
    hgood
  have hneg : (1 : ℂ) = -1 := by
    calc (1 : ℂ)
        = (-1 * gaussSum oddCharModThree ZMod.stdAddChar / ((3 : ℕ) : ℂ)) * S := hbad'
      _ = -((gaussSum oddCharModThree ZMod.stdAddChar / ((3 : ℕ) : ℂ)) * S) := by ring
      _ = -1 := by rw [← hgood']
  norm_num at hneg

/-! ### 3. Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity check: there exist a nontrivial smooth compactly supported
test function $B \in C_c^\infty(\mathbb{R}^+)$ (`bumpIoi` with strictly positive integral), a
reduced rational $\xi = 1 / 3$ ($0 < 1 < 3$, $(1, 3) = 1$), a primitive nonprincipal Dirichlet
character $\chi$ modulo $3$, and a scale $X > X_B$ satisfying all hypotheses of the paper's
stationary-phase, character-sum, and main theorems simultaneously. -/
theorem nonvacuity_bumpIoi_primitive_mod_three :
    ∃ (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (q m : ℕ) (_ : NeZero q)
      (χ : DirichletCharacter ℂ q) (X : ℝ),
      0 < (∫ u in Set.Ioi (0 : ℝ), (B u).re) ∧
      0 < m ∧ m < q ∧ Nat.Coprime m q ∧
      χ ≠ 1 ∧ χ.IsPrimitive ∧ cutoffX B < X :=
  ⟨bumpIoi, 3, 1, inferInstance, oddCharModThree, cutoffX bumpIoi + 1, integral_bumpIoi_re_pos,
    by norm_num, by norm_num, Nat.coprime_one_left 3, oddCharModThree_ne_one,
    oddCharModThree_isPrimitive, by linarith⟩

end Papers.arxiv_2205_04576
