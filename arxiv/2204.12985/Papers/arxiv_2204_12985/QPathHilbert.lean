module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni de Felice, Bob Coecke, "Quantum
   Linear Optics via String Diagrams", arXiv:2204.12985, https://arxiv.org/abs/2204.12985, DOI:
   https://doi.org/10.4204/EPTCS.394.6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12985.FockHilbert
public import Papers.arxiv_2204_12985.QPathSemantics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hilbert-Space Adjointness and Unboundedness Obstructions in $\mathbf{QPath}$ (Section 4)

This module bridges the algebraic `ModuleCat.{0} ℂ` ($\mathbf{Vect}_\otimes$) semantics
`qpathBosonicInterp` of $\mathbf{QPath}$ (`QPathSemantics.lean`, matching `main.tex:365,380,416`)
with the genuine Mathlib Hilbert spaces $\ell^2(\mathbb{N})$ (`BosonicFockL2 1`) and
$\ell^2(\mathbb{N} \times \mathbb{N})$ (`BModePairL2`, matching `main.tex:520-530, 605`).

## Main definitions

* `Papers.arxiv_2204_12985.BModePairL2`, `bModeTensorToL2`: two-mode bosonic Fock Hilbert space
  $\ell^2(\mathbb{N} \times \mathbb{N})$ and dense isometric embedding of
  `BosonicFock 1 ⊗[ℂ] BosonicFock 1`.

## Main results

* `Papers.arxiv_2204_12985.bosonicFock_delta_mu_adjoint`: formal Hilbert adjointness
  $\mathcal{B}(\mu) = \mathcal{B}(\delta)^\dagger$ on the dense pre-Hilbert domain
  (`main.tex:527`).
* `Papers.arxiv_2204_12985.bosonicFock_delta_l2_norm_sq`:
  $\lVert \mathcal{B}(\delta)\ket{n} \rVert_{\ell^2}^2 = 2^n$.
* `Papers.arxiv_2204_12985.not_exists_bounded_qpath_delta`, `not_exists_bounded_qpath_mu`,
  `not_exists_bounded_qpath_scalar`: rigorous proofs that $\mathcal{B}(\delta)$, $\mathcal{B}(\mu)$,
  and $\mathcal{B}(r)$ ($\lVert r \rVert > 1$) admit no bounded linear extensions on $\ell^2$,
  witnessing why `qpathBosonicInterp` must target $\mathbf{Vect}_\otimes$ rather than bounded
  operators in $\mathbf{Hilb}_\otimes$ (`main.tex:520-530, 605`).
* `Papers.arxiv_2204_12985.qpath_scalar_contraction`: when $\lVert r \rVert \le 1$,
  $\mathcal{B}(r)$ is a contraction on $\ell^2(\mathbb{N})$.

## References

* Giovanni de Felice, Bob Coecke, *Quantum Linear Optics via String Diagrams*, QPL 2022,
  arXiv:2204.12985v1, DOI:10.4204/EPTCS.394.6.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Papers.arxiv_2204_12985

public section

private lemma bosonic_fin1_eq_hilb (s : Fin 1 → ℕ) : s = fun _ ↦ s 0 := by
  funext i; fin_cases i; rfl

private lemma bosonicKet1_eq_single (n : ℕ) :
    bosonicKet1 n = Finsupp.single (fun _ : Fin 1 ↦ n) 1 := by
  ext s
  have h1 : bosonicKet1 n s = bosonicBra1Hom (s 0) (bosonicKet1 n) := by
    rw [bosonicBra1Hom_apply]
    congr 1
    funext i; fin_cases i; rfl
  rw [h1, bosonicBra1Hom_bosonicKet1, Finsupp.single_apply]
  by_cases hns : n = s 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hns),
      ite_eq_left_of_eq_true _ _ (eq_true (by funext i; fin_cases i; exact hns))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hns),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ hns (congrFun h 0)))]

/-- Two-mode bosonic Fock Hilbert space $\ell^2(\mathbb{N} \times \mathbb{N})$ representing
$l^2(\mathbb{N}) \hat{\otimes} l^2(\mathbb{N})$. -/
abbrev BModePairL2 : Type := L2Hilbert ((Fin 1 → ℕ) × (Fin 1 → ℕ))

/-- Canonical dense isometric embedding of the algebraic two-mode tensor product
`BosonicFock 1 ⊗[ℂ] BosonicFock 1` into `BModePairL2`. -/
noncomputable def bModeTensorToL2 : (BosonicFock 1 ⊗[ℂ] BosonicFock 1) →ₗ[ℂ] BModePairL2 :=
  (finsuppL2Embed ((Fin 1 → ℕ) × (Fin 1 → ℕ))).comp
    (finsuppTensorFinsupp' ℂ (Fin 1 → ℕ) (Fin 1 → ℕ)).toLinearMap

theorem bModeTensorToL2_tmul_single (a b : ℕ) (c d : ℂ) :
    bModeTensorToL2 (Finsupp.single (fun _ : Fin 1 ↦ a) c ⊗ₜ[ℂ]
        Finsupp.single (fun _ : Fin 1 ↦ b) d) =
      lp.single 2 (fun _ : Fin 1 ↦ a, fun _ : Fin 1 ↦ b) (c * d) := by
  rw [bModeTensorToL2, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, finsuppL2Embed_single]

theorem bModeTensorToL2_tmul_ket (a b : ℕ) :
    bModeTensorToL2 (bosonicKet1 a ⊗ₜ[ℂ] bosonicKet1 b) =
      lp.single 2 (fun _ : Fin 1 ↦ a, fun _ : Fin 1 ↦ b) 1 := by
  rw [bosonicKet1_eq_single a, bosonicKet1_eq_single b]
  simpa using bModeTensorToL2_tmul_single a b 1 1

private lemma qpath_delta_apply_ket (n : ℕ) :
    (qpathBosonicInterp.map qDelta :
        bosonicFockFunctor.obj (MatPlus.mk 1) ⟶
          bosonicFockFunctor.obj (MatPlus.mk 1) ⊗ bosonicFockFunctor.obj (MatPlus.mk 1))
        (bosonicKet1 n) =
      ∑ k ∈ Finset.range (n + 1),
        (Real.sqrt (n.choose k : ℝ) : ℂ) • (bosonicKet1 k ⊗ₜ[ℂ] bosonicKet1 (n - k)) := by
  change qpathBosonicInterpLin.map qLinDelta (bosonicKet1 n) = _
  rw [qpathBosonicInterpLin_delta]
  exact bosonicFock_delta_apply n

private lemma qpath_mu_apply_ket (a b : ℕ) :
    (qpathBosonicInterp.map qMu :
        bosonicFockFunctor.obj (MatPlus.mk 1) ⊗ bosonicFockFunctor.obj (MatPlus.mk 1) ⟶
          bosonicFockFunctor.obj (MatPlus.mk 1))
        (bosonicKet1 a ⊗ₜ[ℂ] bosonicKet1 b) =
      (Real.sqrt ((a + b).choose a : ℝ) : ℂ) • bosonicKet1 (a + b) := by
  change qpathBosonicInterpLin.map qLinMu (bosonicKet1 a ⊗ₜ[ℂ] bosonicKet1 b) = _
  rw [qpathBosonicInterpLin_mu]
  exact bosonicFock_mu_apply a b

private lemma qpath_scalar_apply_ket (r : ℂ) (n : ℕ) :
    (qpathBosonicInterp.map (qScalar r) :
        bosonicFockFunctor.obj (MatPlus.mk 1) ⟶ bosonicFockFunctor.obj (MatPlus.mk 1))
        (bosonicKet1 n) =
      r ^ n • bosonicKet1 n := by
  change qpathBosonicInterpLin.map (qLinScalar r) (bosonicKet1 n) = _
  rw [qpathBosonicInterpLin_scalar]
  exact bosonicFock_scalar_apply r n

/-- **Formal Hilbert adjointness $\mathcal{B}(\mu) = \mathcal{B}(\delta)^\dagger$
(`main.tex:527`)**: on the dense algebraic Fock domain `BosonicFock 1`,
$\langle \mathcal{B}(\delta) v, w \rangle = \langle v, \mathcal{B}(\mu) w \rangle$. -/
theorem bosonicFock_delta_mu_adjoint (v : BosonicFock 1)
    (w : BosonicFock 1 ⊗[ℂ] BosonicFock 1) :
    @inner ℂ BModePairL2 _
        (bModeTensorToL2
          ((qpathBosonicInterp.map qDelta :
              bosonicFockFunctor.obj (MatPlus.mk 1) ⟶
                bosonicFockFunctor.obj (MatPlus.mk 1) ⊗ bosonicFockFunctor.obj (MatPlus.mk 1)) v))
        (bModeTensorToL2 w) =
      @inner ℂ (BosonicFockL2 1) _
        (bosonicFockToL2 1 v)
        (bosonicFockToL2 1
          ((qpathBosonicInterp.map qMu :
              bosonicFockFunctor.obj (MatPlus.mk 1) ⊗ bosonicFockFunctor.obj (MatPlus.mk 1) ⟶
                bosonicFockFunctor.obj (MatPlus.mk 1)) w)) := by
  let fDelta : BosonicFock 1 →ₗ[ℂ] (BosonicFock 1 ⊗[ℂ] BosonicFock 1) :=
    (qpathBosonicInterp.map qDelta :
      bosonicFockFunctor.obj (MatPlus.mk 1) ⟶
        bosonicFockFunctor.obj (MatPlus.mk 1) ⊗ bosonicFockFunctor.obj (MatPlus.mk 1)).hom
  let fMu : (BosonicFock 1 ⊗[ℂ] BosonicFock 1) →ₗ[ℂ] BosonicFock 1 :=
    (qpathBosonicInterp.map qMu :
      bosonicFockFunctor.obj (MatPlus.mk 1) ⊗ bosonicFockFunctor.obj (MatPlus.mk 1) ⟶
        bosonicFockFunctor.obj (MatPlus.mk 1)).hom
  change @inner ℂ BModePairL2 _ (bModeTensorToL2 (fDelta v)) (bModeTensorToL2 w) =
    @inner ℂ (BosonicFockL2 1) _ (bosonicFockToL2 1 v) (bosonicFockToL2 1 (fMu w))
  induction v using Finsupp.induction_linear with
  | zero => simp [inner_zero_left]
  | add v₁ v₂ ih₁ ih₂ =>
    rw [map_add, map_add, inner_add_left, ih₁, ih₂, map_add, inner_add_left]
  | single s c =>
    have hs : s = fun _ : Fin 1 ↦ s 0 := bosonic_fin1_eq_hilb s
    rw [hs]
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ ih₁ ih₂ =>
      rw [map_add, inner_add_right, ih₁, ih₂, map_add, map_add, inner_add_right]
    | tmul u₁ u₂ =>
      induction u₁ using Finsupp.induction_linear with
      | zero => simp [TensorProduct.zero_tmul, inner_zero_right]
      | add a₁ a₂ ih₁ ih₂ =>
        rw [TensorProduct.add_tmul, map_add, inner_add_right, ih₁, ih₂, map_add, map_add,
          inner_add_right]
      | single x cx =>
        induction u₂ using Finsupp.induction_linear with
        | zero => simp [TensorProduct.tmul_zero, inner_zero_right]
        | add b₁ b₂ ih₁ ih₂ =>
          rw [TensorProduct.tmul_add, map_add, inner_add_right, ih₁, ih₂, map_add, map_add,
            inner_add_right]
        | single y cy =>
          have hx : x = fun _ : Fin 1 ↦ x 0 := bosonic_fin1_eq_hilb x
          have hy : y = fun _ : Fin 1 ↦ y 0 := bosonic_fin1_eq_hilb y
          rw [hx, hy]
          have hsc : Finsupp.single (fun _ : Fin 1 ↦ s 0) c = c • bosonicKet1 (s 0) := by
            rw [bosonicKet1_eq_single, Finsupp.smul_single, smul_eq_mul, mul_one]
          have hxc : Finsupp.single (fun _ : Fin 1 ↦ x 0) cx = cx • bosonicKet1 (x 0) := by
            rw [bosonicKet1_eq_single, Finsupp.smul_single, smul_eq_mul, mul_one]
          have hyc : Finsupp.single (fun _ : Fin 1 ↦ y 0) cy = cy • bosonicKet1 (y 0) := by
            rw [bosonicKet1_eq_single, Finsupp.smul_single, smul_eq_mul, mul_one]
          have hfd : fDelta (bosonicKet1 (s 0)) =
              ∑ k ∈ Finset.range (s 0 + 1),
                (Real.sqrt ((s 0).choose k : ℝ) : ℂ) •
                  (bosonicKet1 k ⊗ₜ[ℂ] bosonicKet1 (s 0 - k)) :=
            qpath_delta_apply_ket (s 0)
          have hfm : fMu (bosonicKet1 (x 0) ⊗ₜ[ℂ] bosonicKet1 (y 0)) =
              (Real.sqrt ((x 0 + y 0).choose (x 0) : ℝ) : ℂ) • bosonicKet1 (x 0 + y 0) :=
            qpath_mu_apply_ket (x 0) (y 0)
          have hket : @inner ℂ BModePairL2 _
              (bModeTensorToL2 (fDelta (bosonicKet1 (s 0))))
              (bModeTensorToL2 (bosonicKet1 (x 0) ⊗ₜ[ℂ] bosonicKet1 (y 0))) =
              @inner ℂ (BosonicFockL2 1) _
                (bosonicFockToL2 1 (bosonicKet1 (s 0)))
                (bosonicFockToL2 1 (fMu (bosonicKet1 (x 0) ⊗ₜ[ℂ] bosonicKet1 (y 0)))) := by
            rw [hfd, hfm, map_sum, sum_inner, map_smul, inner_smul_right,
              bModeTensorToL2_tmul_ket, bosonicKet1_eq_single (s 0), finsuppL2Embed_single]
            have hleft : ∑ k ∈ Finset.range (s 0 + 1),
                @inner ℂ BModePairL2 _
                  (bModeTensorToL2 ((Real.sqrt ((s 0).choose k : ℝ) : ℂ) •
                    (bosonicKet1 k ⊗ₜ[ℂ] bosonicKet1 (s 0 - k))))
                  (lp.single 2 (fun _ : Fin 1 ↦ x 0, fun _ : Fin 1 ↦ y 0) 1) =
                if x 0 ≤ s 0 ∧ y 0 = s 0 - x 0 then
                  (Real.sqrt ((s 0).choose (x 0) : ℝ) : ℂ)
                else 0 := by
              have hterm : ∀ k ∈ Finset.range (s 0 + 1),
                  @inner ℂ BModePairL2 _
                    (bModeTensorToL2 ((Real.sqrt ((s 0).choose k : ℝ) : ℂ) •
                      (bosonicKet1 k ⊗ₜ[ℂ] bosonicKet1 (s 0 - k))))
                    (lp.single 2 (fun _ : Fin 1 ↦ x 0, fun _ : Fin 1 ↦ y 0) 1) =
                  if k = x 0 ∧ s 0 - k = y 0 then
                    (Real.sqrt ((s 0).choose k : ℝ) : ℂ)
                  else 0 := by
                intro k _
                rw [map_smul, bModeTensorToL2_tmul_ket, inner_smul_left, lp.inner_single_left,
                  lp.single_apply, Pi.single_apply]
                simp only [inner, star_one, mul_one, Complex.conj_ofReal]
                by_cases hk : (fun _ : Fin 1 ↦ k, fun _ : Fin 1 ↦ s 0 - k) =
                    (fun _ : Fin 1 ↦ x 0, fun _ : Fin 1 ↦ y 0)
                · have hk1 : k = x 0 := congrFun (congrArg Prod.fst hk) 0
                  have hk2 : s 0 - k = y 0 := congrFun (congrArg Prod.snd hk) 0
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hk),
                    ite_eq_left_of_eq_true _ _ (eq_true ⟨hk1, hk2⟩), mul_one]
                · have hne : ¬ (k = x 0 ∧ s 0 - k = y 0) := by
                    rintro ⟨h1, h2⟩
                    exact hk (Prod.ext (funext fun _ ↦ h1) (funext fun _ ↦ h2))
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hk),
                    ite_eq_right_of_eq_false _ _ (eq_false hne), mul_zero]
              rw [Finset.sum_congr rfl hterm]
              by_cases hxy : x 0 ≤ s 0 ∧ y 0 = s 0 - x 0
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hxy), Finset.sum_eq_single (x 0)]
                · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, hxy.2.symm⟩)]
                · intro k _ hk
                  rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hk h.1)]
                · intro hx0; exact (hx0 (Finset.mem_range.mpr (Nat.lt_succ_of_le hxy.1))).elim
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy), Finset.sum_eq_zero]
                intro k hk
                by_cases hkx : k = x 0 ∧ s 0 - k = y 0
                · exfalso; apply hxy
                  exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hk) |> fun h ↦ hkx.1 ▸ h,
                    hkx.1 ▸ hkx.2.symm⟩
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hkx)]
            have hright : @inner ℂ (BosonicFockL2 1) _
                (lp.single 2 (fun _ : Fin 1 ↦ s 0) 1)
                (bosonicFockToL2 1 (bosonicKet1 (x 0 + y 0))) =
                if x 0 ≤ s 0 ∧ y 0 = s 0 - x 0 then 1 else 0 := by
              rw [bosonicKet1_eq_single, finsuppL2Embed_single, lp.inner_single_left,
                lp.single_apply, Pi.single_apply]
              simp only [inner, star_one, mul_one]
              by_cases hsxy : (fun _ : Fin 1 ↦ s 0) = (fun _ : Fin 1 ↦ x 0 + y 0)
              · have hs' : s 0 = x 0 + y 0 := congrFun hsxy 0
                have hcond : x 0 ≤ s 0 ∧ y 0 = s 0 - x 0 := by omega
                rw [ite_eq_left_of_eq_true _ _ (eq_true hsxy),
                  ite_eq_left_of_eq_true _ _ (eq_true hcond)]
              · have hcond : ¬ (x 0 ≤ s 0 ∧ y 0 = s 0 - x 0) := by
                  intro h; apply hsxy; ext; omega
                rw [ite_eq_right_of_eq_false _ _ (eq_false hsxy),
                  ite_eq_right_of_eq_false _ _ (eq_false hcond)]
            rw [hleft, hright]
            by_cases hxy : x 0 ≤ s 0 ∧ y 0 = s 0 - x 0
            · have hsxy : s 0 = x 0 + y 0 := by omega
              rw [ite_eq_left_of_eq_true _ _ (eq_true hxy),
                ite_eq_left_of_eq_true _ _ (eq_true hxy), mul_one, hsxy]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hxy),
                ite_eq_right_of_eq_false _ _ (eq_false hxy), mul_zero]
          rw [hsc, hxc, hyc, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
            TensorProduct.tmul_smul]
          simp only [map_smul, inner_smul_left, inner_smul_right, hket]

/-- Exact $\ell^2$-norm squared of $\mathcal{B}(\delta)\ket{n}$ (`main.tex:526`):
$\lVert \mathcal{B}(\delta)\ket{n} \rVert_{\ell^2}^2 = \sum_{k=0}^n \binom{n}{k} = 2^n$. -/
theorem bosonicFock_delta_l2_norm_sq (n : ℕ) :
    ‖bModeTensorToL2 (qpathBosonicInterp.map qDelta (bosonicKet1 n))‖ ^ 2 = (2 : ℝ) ^ n := by
  rw [qpath_delta_apply_ket, map_sum]
  have hsingle : ∀ k : ℕ,
      bModeTensorToL2 ((Real.sqrt (n.choose k : ℝ) : ℂ) •
        (bosonicKet1 k ⊗ₜ[ℂ] bosonicKet1 (n - k))) =
      lp.single 2 (fun _ : Fin 1 ↦ k, fun _ : Fin 1 ↦ n - k)
        (Real.sqrt (n.choose k : ℝ) : ℂ) := by
    intro k
    rw [map_smul, bModeTensorToL2_tmul_ket, ← lp.single_smul, smul_eq_mul, mul_one]
  simp_rw [hsingle]
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      @inner ℂ BModePairL2 _
        (lp.single 2 (fun _ : Fin 1 ↦ k, fun _ : Fin 1 ↦ n - k)
          (Real.sqrt (n.choose k : ℝ) : ℂ))
        (∑ l ∈ Finset.range (n + 1),
          lp.single 2 (fun _ : Fin 1 ↦ l, fun _ : Fin 1 ↦ n - l)
            (Real.sqrt (n.choose l : ℝ) : ℂ)) =
      ((n.choose k : ℝ) : ℂ) := by
    intro k hk
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [lp.inner_single_left, lp.single_apply_self]
      simp [inner, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    · intro l _ hlk
      have hne : (fun _ : Fin 1 ↦ l, fun _ : Fin 1 ↦ n - l) ≠
          (fun _ : Fin 1 ↦ k, fun _ : Fin 1 ↦ n - k) := by
        intro h; apply hlk; exact congrFun (congrArg Prod.fst h) 0
      rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
      simp only [hne.symm, reduceIte, inner_zero_right]
    · intro hkm; exact (hkm hk).elim
  rw [Finset.sum_congr rfl hterm, map_sum]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact_mod_cast Nat.sum_range_choose n

/-- **Unboundedness of $\mathcal{B}(\delta)$ on $\ell^2(\mathbb{N})$ (`main.tex:526`)**:
since $\lVert \mathcal{B}(\delta)\ket{n} \rVert_{\ell^2} = 2^{n/2} \to \infty$, no bounded linear
operator $T : \ell^2(\mathbb{N}) \to_b \ell^2(\mathbb{N} \times \mathbb{N})$ agrees with
$\mathcal{B}(\delta)$ on all number states $\ket{n}$. -/
theorem not_exists_bounded_qpath_delta :
    ¬ ∃ T : BosonicFockL2 1 →L[ℂ] BModePairL2,
      ∀ n : ℕ, T (lp.single 2 (fun _ : Fin 1 ↦ n) 1) =
        bModeTensorToL2 (qpathBosonicInterp.map qDelta (bosonicKet1 n)) := by
  rintro ⟨T, hT⟩
  have hle : ∀ n : ℕ, (2 : ℝ) ^ n ≤ ‖T‖ ^ 2 := by
    intro n
    have hnorm := T.le_opNorm (lp.single 2 (fun _ : Fin 1 ↦ n) 1)
    rw [hT n, lp.norm_single (by norm_num), norm_one, mul_one] at hnorm
    have hnonneg : 0 ≤ ‖bModeTensorToL2 (qpathBosonicInterp.map qDelta (bosonicKet1 n))‖ :=
      norm_nonneg _
    have hsq := sq_le_sq' (by linarith [norm_nonneg T]) hnorm
    rwa [bosonicFock_delta_l2_norm_sq] at hsq
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖T‖ ^ 2) (by norm_num : (1 : ℝ) < 2)
  exact not_le.mpr hn (hle n)

private lemma two_pow_le_central_binom (n : ℕ) : 2 ^ n ≤ (2 * n).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have h2 : (2 * n + 1).choose (n + 1) = (2 * n + 1).choose n :=
      Nat.choose_symm_of_eq_add (by omega)
    have h3 : (2 * n).choose n ≤ (2 * n + 1).choose n :=
      Nat.choose_le_choose n (Nat.le_succ (2 * n))
    rw [h1, Nat.choose_succ_succ, h2, pow_succ']
    omega

/-- **Unboundedness of $\mathcal{B}(\mu)$ on $\ell^2(\mathbb{N} \times \mathbb{N})$
(`main.tex:527`)**: since $\lVert \mathcal{B}(\mu)(\ket{n} \otimes \ket{n}) \rVert_{\ell^2}^2 =
\binom{2n}{n} \ge 2^n \to \infty$, no bounded linear operator agrees with $\mathcal{B}(\mu)$ on
all product number states $\ket{n} \otimes \ket{n}$. -/
theorem not_exists_bounded_qpath_mu :
    ¬ ∃ T : BModePairL2 →L[ℂ] BosonicFockL2 1,
      ∀ n : ℕ, T (bModeTensorToL2 (bosonicKet1 n ⊗ₜ[ℂ] bosonicKet1 n)) =
        bosonicFockToL2 1 (qpathBosonicInterp.map qMu (bosonicKet1 n ⊗ₜ[ℂ] bosonicKet1 n)) := by
  rintro ⟨T, hT⟩
  have hle : ∀ n : ℕ, (2 : ℝ) ^ n ≤ ‖T‖ ^ 2 := by
    intro n
    have hnorm := T.le_opNorm (bModeTensorToL2 (bosonicKet1 n ⊗ₜ[ℂ] bosonicKet1 n))
    rw [hT n, bModeTensorToL2_tmul_ket, lp.norm_single (by norm_num), norm_one, mul_one,
      qpath_mu_apply_ket, bosonicKet1_eq_single, map_smul, finsuppL2Embed_single, ← lp.single_smul,
      smul_eq_mul, mul_one, lp.norm_single (by norm_num), Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm
    have hsq : Real.sqrt (((n + n).choose n : ℝ)) ^ 2 ≤ ‖T‖ ^ 2 :=
      sq_le_sq' (by linarith [Real.sqrt_nonneg (((n + n).choose n : ℝ)), norm_nonneg T]) hnorm
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have h2n : (2 : ℝ) ^ n ≤ ((n + n).choose n : ℝ) := by
      rw [← two_mul]
      exact_mod_cast two_pow_le_central_binom n
    exact h2n.trans hsq
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (‖T‖ ^ 2) (by norm_num : (1 : ℝ) < 2)
  exact not_le.mpr hn (hle n)

/-- **Unboundedness of $\mathcal{B}(r)$ in $\mathbf{QPath}$ (`main.tex:530`)**: for $\lVert r \rVert
> 1$, no bounded linear operator on $\ell^2(\mathbb{N})$ agrees with `qpathBosonicInterp.map
(qScalar r)` on all number states $\ket{n}$. -/
theorem not_exists_bounded_qpath_scalar {r : ℂ} (hr : 1 < ‖r‖) :
    ¬ ∃ T : BosonicFockL2 1 →L[ℂ] BosonicFockL2 1,
      ∀ n : ℕ, T (lp.single 2 (fun _ : Fin 1 ↦ n) 1) =
        bosonicFockToL2 1 (qpathBosonicInterp.map (qScalar r) (bosonicKet1 n)) := by
  rintro ⟨T, hT⟩
  have hle : ∀ n : ℕ, ‖r‖ ^ n ≤ ‖T‖ := by
    intro n
    have hnorm := T.le_opNorm (lp.single 2 (fun _ : Fin 1 ↦ n) 1)
    rw [hT n, qpath_scalar_apply_ket, bosonicKet1_eq_single, map_smul, finsuppL2Embed_single,
      ← lp.single_smul, smul_eq_mul, mul_one, lp.norm_single (by norm_num),
      lp.norm_single (by norm_num), norm_one, mul_one, norm_pow] at hnorm
    exact hnorm
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖T‖ hr
  exact not_le.mpr hn (hle n)

/-- When $\lVert r \rVert \le 1$, $\mathcal{B}(r)$ is a contraction on $\ell^2(\mathbb{N})$. -/
theorem qpath_scalar_contraction {r : ℂ} (hr : ‖r‖ ≤ 1) (v : BosonicFock 1) :
    ‖bosonicFockToL2 1
        ((qpathBosonicInterp.map (qScalar r) :
            bosonicFockFunctor.obj (MatPlus.mk 1) ⟶ bosonicFockFunctor.obj (MatPlus.mk 1)) v)‖ ≤
      ‖bosonicFockToL2 1 v‖ := by
  let fScalar : BosonicFock 1 →ₗ[ℂ] BosonicFock 1 :=
    (qpathBosonicInterp.map (qScalar r) :
      bosonicFockFunctor.obj (MatPlus.mk 1) ⟶ bosonicFockFunctor.obj (MatPlus.mk 1)).hom
  change ‖bosonicFockToL2 1 (fScalar v)‖ ≤ ‖bosonicFockToL2 1 v‖
  have hsq : ‖bosonicFockToL2 1 (fScalar v)‖ ^ 2 ≤ ‖bosonicFockToL2 1 v‖ ^ 2 := by
    have hv : ∀ s : Fin 1 → ℕ, fScalar v s = r ^ (s 0) * v s := by
      intro s
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ =>
        rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂, mul_add]
      | single t c =>
        have ht : t = fun _ : Fin 1 ↦ t 0 := bosonic_fin1_eq_hilb t
        rw [ht]
        have htc : Finsupp.single (fun _ : Fin 1 ↦ t 0) c = c • bosonicKet1 (t 0) := by
          rw [bosonicKet1_eq_single, Finsupp.smul_single, smul_eq_mul, mul_one]
        have hfk : fScalar (bosonicKet1 (t 0)) = r ^ t 0 • bosonicKet1 (t 0) :=
          qpath_scalar_apply_ket r (t 0)
        rw [htc, map_smul, hfk, Finsupp.smul_apply, Finsupp.smul_apply,
          smul_eq_mul, smul_eq_mul, Finsupp.smul_apply, smul_eq_mul, bosonicKet1_eq_single,
          Finsupp.single_apply]
        by_cases hts : (fun _ : Fin 1 ↦ t 0) = s
        · subst hts; simp [mul_comm]
        · simp [hts]
    rw [finsuppL2Embed_norm_sq, finsuppL2Embed_norm_sq]
    have hsub : (fScalar v).support ⊆ v.support := by
      intro s hs
      rw [Finsupp.mem_support_iff] at hs ⊢
      rw [hv] at hs
      exact fun h0 ↦ hs (by simp [h0])
    calc
      ∑ s ∈ (fScalar v).support, ‖(fScalar v) s‖ ^ 2
          ≤ ∑ s ∈ v.support, ‖(fScalar v) s‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ sq_nonneg _)
      _ ≤ ∑ s ∈ v.support, ‖v s‖ ^ 2 := by
            refine Finset.sum_le_sum fun s _ ↦ ?_
            rw [hv, norm_mul, norm_pow, mul_pow]
            have hpow : (‖r‖ ^ s 0) ^ 2 ≤ 1 := by
              exact pow_le_one₀ (pow_nonneg (norm_nonneg r) _) (pow_le_one₀ (norm_nonneg r) hr)
            nlinarith [sq_nonneg ‖v s‖]
  nlinarith [norm_nonneg (bosonicFockToL2 1 (fScalar v)), norm_nonneg (bosonicFockToL2 1 v)]

end

end Papers.arxiv_2204_12985
