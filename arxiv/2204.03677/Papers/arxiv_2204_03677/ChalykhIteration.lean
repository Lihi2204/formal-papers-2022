module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Misha Feigin, Martin Vrabec, "Bispectrality
   of $AG_2$ Calogero-Moser-Sutherland system", arXiv:2204.03677 (v1),
   https://arxiv.org/abs/2204.03677, DOI: https://doi.org/10.1007/s11040-022-09440-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03677.ChalykhSeed
public import Papers.arxiv_2204_03677.FirstDualOperator
public import Papers.arxiv_2204_03677.SecondDualOperator
public import Papers.arxiv_2204_03677.ShiftOpFaithfulness
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Chalykh Iteration for the $AG_2$ Dual Difference Operators $\mathcal{D}_1$ and $\mathcal{D}_2$

Establishes, under standard Lean axioms, the one-step asymptotic shift action (Lemma 5.2)
with a polynomial degree-drop bridge (`ratFuncDeg_applyRatExp_chalykh_le`), and proves the
shared $k$-step, $M$-step, and $(M+1)$-step Chalykh iteration and eigenfunction theorems for
both `ag2FirstDualOp` and `ag2SecondDualOp`.

## Source correspondence

In `AG2RationalBispectrality.tex` (`arXiv:2204.03677v1`):
* Section 5 (, lines 934–1037): Lemma 5.2 (`chalykh_one_step`), Theorem 5.3
  iteration (`chalykh_iterate_step`, `chalykh_M_step`, `chalykh_eigenfunction`,
  `chalykh_M_step_firstDualOp`, `chalykh_eigenfunction_firstDualOp`).
* Section 6 (, lines 1213–1238):
  `chalykh_M_step_secondDualOp`, `chalykh_eigenfunction_secondDualOp`.

## Formalization notes

See `ChalykhSeed.lean` (`ag2SeedPolyTeX_mul_exp_notMem_ag2QuasiInvariantSubring`).
-/

public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2204_03677

/-! ### 3. Lemma 5.2 and Polynomial Degree-Drop Bridge -/

section Lemma52AndBridge

/-- Vanishing of $\sum_{\tau \in S} \kappa_\tau \langle \tau, \gamma \rangle$ under negation
symmetry $\tau \in S \implies -\tau \in S$ and $\kappa_{-\tau} = \kappa_\tau$. -/
theorem sum_mul_bilinPair_eq_zero_of_neg {n : ℕ} {S : Finset (Fin n → ℂ)}
    {κ : (Fin n → ℂ) → ℂ} (hS_neg : ∀ τ ∈ S, -τ ∈ S) (hκ_neg : ∀ τ ∈ S, κ (-τ) = κ τ)
    (γ : Fin n → ℂ) : ∑ τ ∈ S, κ τ * bilinPair τ γ = 0 := by
  have hneg : ∑ τ ∈ S, κ τ * bilinPair τ γ = -∑ τ ∈ S, κ τ * bilinPair τ γ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_nbij' Neg.neg Neg.neg (fun τ hτ ↦ hS_neg τ hτ)
      (fun τ hτ ↦ hS_neg τ hτ) (fun τ _ ↦ neg_neg τ) (fun τ _ ↦ neg_neg τ) fun τ hτ ↦ ?_
    rw [hκ_neg τ hτ, bilinPair_neg_left, mul_neg, neg_neg]
  linear_combination hneg / 2

private lemma ratFuncDeg_const_le {n : ℕ} (c : ℂ) :
    ratFuncDeg (algebraMap ℂ (RatFuncn n) c) ≤ (0 : WithBot ℤ) := by
  by_cases hc : c = 0
  · rw [hc, map_zero, ratFuncDeg_zero]; exact bot_le
  · rw [ratFuncDeg_algebraMap_C_of_ne_zero hc]

private lemma ratFuncDeg_algebraMap_le {n : ℕ} (P : MvPolynomial (Fin n) ℂ) {d : ℕ}
    (hP : P.totalDegree ≤ d) :
    ratFuncDeg (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) ≤ ((d : ℤ) : WithBot ℤ) := by
  by_cases hP0 : P = 0
  · rw [hP0, map_zero, ratFuncDeg_zero]; exact bot_le
  · rw [ratFuncDeg_algebraMap_of_ne_zero hP0, WithBot.coe_le_coe]; exact Int.ofNat_le.mpr hP

private lemma ratFuncDeg_mul_le {n : ℕ} {f g : RatFuncn n} {a b : WithBot ℤ}
    (hf : ratFuncDeg f ≤ a) (hg : ratFuncDeg g ≤ b) : ratFuncDeg (f * g) ≤ a + b := by
  rw [ratFuncDeg_mul]; exact add_le_add hf hg

private lemma totalDegree_lt_of_homogeneousComponent_eq_zero {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) {d : ℕ} (hd : 0 < d) (hle : P.totalDegree ≤ d)
    (h0 : P.homogeneousComponent d = 0) : P.totalDegree < d := by
  by_contra hge; have heq : P.totalDegree = d := by omega
  have hne := MvPolynomial.homogeneousComponent_totalDegree_ne_zero P
    (fun hp ↦ by rw [hp, MvPolynomial.totalDegree_zero] at heq; omega)
  rw [heq, h0] at hne; exact hne rfl

private lemma totalDegree_taylor_sub_le {n : ℕ} (τ : Fin n → ℂ) (P : MvPolynomial (Fin n) ℂ)
    {d : ℕ} (hP : P.totalDegree ≤ d) :
    ratFuncDeg (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n)
      (MvPolynomial.taylor τ P - P)) ≤ (((d : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hP), MvPolynomial.taylor_C,
      sub_self, map_zero, ratFuncDeg_zero]; exact bot_le
  · have hlt := totalDegree_lt_of_homogeneousComponent_eq_zero (MvPolynomial.taylor τ P - P) hd
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le (by rw [totalDegree_taylor_eq]; exact hP)
        hP)) (by rw [map_sub, homogeneousComponent_taylor_of_totalDegree_le τ hP, sub_self])
    have hcast : (((d - 1 : ℕ) : ℤ) : WithBot ℤ) = (((d : ℤ) - 1 : ℤ) : WithBot ℤ) := by
      congr 1; omega
    simpa only [hcast] using ratFuncDeg_algebraMap_le _ (by omega : _ ≤ d - 1)

private lemma g2PosRoots_ne_zero {ω : ℂ} (hω : ω ≠ 0) {γ : Fin 2 → ℂ} (hγ : γ ∈ g2PosRoots ω) :
    γ ≠ 0 := by
  rcases mem_g2PosRoots.mp hγ with hL | hS
  · obtain ⟨i, rfl⟩ := mem_g2LongPosRoots.mp hL; exact ag2Alpha_ne_zero hω i
  · obtain ⟨i, rfl⟩ := mem_g2ShortPosRoots.mp hS; exact ag2Beta_ne_zero hω i

private lemma taylor_dotLinearForm {n : ℕ} (τ γ : Fin n → ℂ) :
    MvPolynomial.taylor τ (MvPolynomial.dotLinearForm γ) =
      MvPolynomial.dotLinearForm γ + MvPolynomial.C (bilinPair τ γ) :=
  MvPolynomial.funext fun z ↦ by
    simp only [MvPolynomial.eval_taylor, map_add, MvPolynomial.eval_C,
      eval_dotLinearForm_eq_bilinPair, bilinPair_add_right, bilinPair_comm]

private lemma shiftRatFunc_prod_dotLinearForm_pow {ω : ℂ} (hω : ω ≠ 0)
    (n : (Fin 2 → ℂ) → ℕ) (τ : Fin 2 → ℂ) :
    ∃ R_sh : RatFuncn 2, ratFuncDeg R_sh ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      shiftRatFunc τ (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
        (∏ γ ∈ g2PosRoots ω, MvPolynomial.dotLinearForm γ ^ n γ)) =
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
          (∏ γ ∈ g2PosRoots ω, MvPolynomial.dotLinearForm γ ^ n γ) *
          (1 + (∑ γ ∈ g2PosRoots ω, invDotTerm γ ((n γ : ℂ) * bilinPair τ γ)) + R_sh) := by
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
  have hshift_fac : ∀ γ ∈ g2PosRoots ω,
      shiftRatFunc τ (φ (MvPolynomial.dotLinearForm γ ^ n γ)) =
        φ (MvPolynomial.dotLinearForm γ ^ n γ) * (1 + invDotTerm γ (bilinPair τ γ)) ^ n γ := by
    intro γ hγ
    have hL0 : φ (MvPolynomial.dotLinearForm γ) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (mt MvPolynomial.dotLinearForm_eq_zero_iff.mp (g2PosRoots_ne_zero hω hγ))
    rw [shiftRatFunc_algebraMap, map_pow, taylor_dotLinearForm, map_pow, map_add,
      show φ (MvPolynomial.dotLinearForm γ) + φ (MvPolynomial.C (bilinPair τ γ)) =
        φ (MvPolynomial.dotLinearForm γ) * (1 + invDotTerm γ (bilinPair τ γ)) from by
        dsimp only [φ]; rw [invDotTerm_def, mul_one_add, mul_div_cancel₀ _ hL0], mul_pow, ← map_pow]
  have hrem_deg : ∀ γ ∈ g2PosRoots ω,
      ratFuncDeg ((1 + invDotTerm γ (bilinPair τ γ)) ^ n γ -
        (1 + invDotTerm γ ((n γ : ℂ) * bilinPair τ γ))) ≤ ((-2 : ℤ) : WithBot ℤ) := by
    intro γ hγ
    obtain ⟨Rγ, hRγ, hpow⟩ := exists_prod_eq_one_add_sum_add_rem (Finset.range (n γ))
      (fun _ ↦ 1 + invDotTerm γ (bilinPair τ γ)) (fun _ ↦ invDotTerm γ (bilinPair τ γ))
      (fun _ _ ↦ ratFuncDeg_invDotTerm_le (g2PosRoots_ne_zero hω hγ) _) (fun _ _ ↦ by simp)
    rw [Finset.prod_const, Finset.card_range, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← map_natCast (algebraMap ℂ (RatFuncn 2)), algebraMap_C_mul_invDotTerm] at hpow
    rw [hpow, add_sub_cancel_left]; exact hRγ
  obtain ⟨R_sh, hR_sh, hprod⟩ := exists_prod_eq_one_add_sum_add_rem (g2PosRoots ω)
    (fun γ ↦ (1 + invDotTerm γ (bilinPair τ γ)) ^ n γ)
    (fun γ ↦ invDotTerm γ ((n γ : ℂ) * bilinPair τ γ))
    (fun γ hγ ↦ ratFuncDeg_invDotTerm_le (g2PosRoots_ne_zero hω hγ) _) hrem_deg
  refine ⟨R_sh, hR_sh, ?_⟩
  rw [shiftRatFunc_algebraMap, map_prod, map_prod, show (∏ x ∈ g2PosRoots ω,
      φ (MvPolynomial.taylor τ (MvPolynomial.dotLinearForm x ^ n x))) =
    ∏ x ∈ g2PosRoots ω, shiftRatFunc τ (φ (MvPolynomial.dotLinearForm x ^ n x)) from
      Finset.prod_congr rfl fun γ _ ↦ (shiftRatFunc_algebraMap _ _).symm,
    Finset.prod_congr rfl hshift_fac, Finset.prod_mul_distrib, ← map_prod, hprod]

/-- **Lemma 5.2**: one application of
`(D - μ(x))` to `A(z) exp⟨z, x⟩` where $A(z) = \prod_{\gamma \in G_{2,+}} \langle \gamma, z
\rangle^{n_\gamma}$. -/
theorem chalykh_one_step {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) {S : Finset (Fin 2 → ℂ)}
    {κ : (Fin 2 → ℂ) → ℂ} {a : (Fin 2 → ℂ) → RatFuncn 2}
    (hS_neg : ∀ τ ∈ S, -τ ∈ S) (hκ_neg : ∀ τ ∈ S, κ (-τ) = κ τ)
    (ha_exp : ∀ τ ∈ S, ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      a τ = algebraMap ℂ (RatFuncn 2) (κ τ) -
        algebraMap ℂ (RatFuncn 2) (κ τ) *
          ∑ γ ∈ g2PosRoots ω,
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.C (bilinPair τ γ *
                ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))) /
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.dotLinearForm γ) + R)
    (n : (Fin 2 → ℂ) → ℕ) (x : Fin 2 → ℂ) :
    ∃ R_rem : RatFuncn 2,
      ratFuncDeg R_rem ≤ ((((∑ γ ∈ g2PosRoots ω, n γ : ℕ) : ℤ) - 2 : ℤ) : WithBot ℤ) ∧
      applyRatExp (diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) x
          (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
            (∏ γ ∈ g2PosRoots ω, MvPolynomial.dotLinearForm γ ^ n γ)) =
        (∑ γ ∈ g2PosRoots ω,
          algebraMap ℂ (RatFuncn 2)
            (((n γ : ℂ) - ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ)) *
              chalykhFactor S κ γ x) *
          (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
            (∏ γ ∈ g2PosRoots ω, MvPolynomial.dotLinearForm γ ^ n γ) /
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.dotLinearForm γ))) +
          R_rem := by
  classical
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
  let A : MvPolynomial (Fin 2) ℂ := ∏ γ ∈ g2PosRoots ω, MvPolynomial.dotLinearForm γ ^ n γ
  let d : (Fin 2 → ℂ) → ℕ := fun γ ↦ ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)
  have hA_deg : A.totalDegree ≤ ∑ γ ∈ g2PosRoots ω, n γ :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun γ _ ↦
      (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _
        (MvPolynomial.isHomogeneous_dotLinearForm γ).totalDegree_le).trans_eq (mul_one _)))
  let sum_a : (Fin 2 → ℂ) → RatFuncn 2 := fun τ ↦
    ∑ γ ∈ g2PosRoots ω, invDotTerm γ (bilinPair τ γ * (d γ : ℂ))
  let sum_n : (Fin 2 → ℂ) → RatFuncn 2 := fun τ ↦
    ∑ γ ∈ g2PosRoots ω, invDotTerm γ ((n γ : ℂ) * bilinPair τ γ)
  have hsum_a : ∀ τ, ratFuncDeg (sum_a τ) ≤ ((-1 : ℤ) : WithBot ℤ) := fun τ ↦
    ratFuncDeg_finset_sum_le (g2PosRoots ω) _ _ fun γ hγ ↦
      ratFuncDeg_invDotTerm_le (g2PosRoots_ne_zero hω hγ) _
  have hsum_n : ∀ τ, ratFuncDeg (sum_n τ) ≤ ((-1 : ℤ) : WithBot ℤ) := fun τ ↦
    ratFuncDeg_finset_sum_le (g2PosRoots ω) _ _ fun γ hγ ↦
      ratFuncDeg_invDotTerm_le (g2PosRoots_ne_zero hω hγ) _
  have hterm : ∀ τ ∈ S, ∃ R_u : RatFuncn 2, ratFuncDeg R_u ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      a τ * (algebraMap ℂ (RatFuncn 2) (Complex.exp (bilinPair τ x)) * shiftRatFunc τ (φ A) - φ A) -
        algebraMap ℂ (RatFuncn 2) (κ τ * (Complex.exp (bilinPair x τ) - 1)) * φ A =
      φ A * (algebraMap ℂ (RatFuncn 2) (κ τ * Complex.exp (bilinPair τ x)) * (sum_n τ - sum_a τ)) +
        φ A * (algebraMap ℂ (RatFuncn 2) (κ τ) * sum_a τ) + φ A * R_u := by
    intro τ hτ
    obtain ⟨R_a, hRa_deg, ha_eq⟩ := ha_exp τ hτ
    obtain ⟨R_sh, hRsh_deg, hsh_eq⟩ := shiftRatFunc_prod_dotLinearForm_pow hω n τ
    let K := algebraMap ℂ (RatFuncn 2) (κ τ)
    let c := algebraMap ℂ (RatFuncn 2) (Complex.exp (bilinPair τ x))
    have hK := ratFuncDeg_const_le (n := 2) (κ τ)
    have hc := ratFuncDeg_const_le (n := 2) (Complex.exp (bilinPair τ x))
    have hKsa := (ratFuncDeg_mul_le hK (hsum_a τ)).trans_eq rfl
    have hcsn := (ratFuncDeg_mul_le hc (hsum_n τ)).trans_eq rfl
    have hcRsh := (ratFuncDeg_mul_le hc hRsh_deg).trans_eq rfl
    have hKK := (ratFuncDeg_sub_le _ _).trans (max_le hK (hKsa.trans (by decide)))
    have hmid : ratFuncDeg ((c - 1) + c * sum_n τ + c * R_sh) ≤ 0 :=
      (ratFuncDeg_add_le _ _).trans (max_le ((ratFuncDeg_add_le _ _).trans (max_le
        ((ratFuncDeg_sub_le _ _).trans (max_le hc (by simp))) (hcsn.trans (by decide))))
        (hcRsh.trans (by decide)))
    refine ⟨(K - K * sum_a τ) * (c * R_sh) - K * sum_a τ * (c * sum_n τ) +
      R_a * ((c - 1) + c * sum_n τ + c * R_sh),
      (ratFuncDeg_add_le _ _).trans (max_le ((ratFuncDeg_sub_le _ _).trans (max_le
        ((ratFuncDeg_mul_le hKK hcRsh).trans_eq rfl) ((ratFuncDeg_mul_le hKsa hcsn).trans_eq rfl)))
        ((ratFuncDeg_mul_le hRa_deg hmid).trans_eq rfl)), ?_⟩
    have ha_eq' : a τ = K - K * sum_a τ + R_a := by
      simpa only [sum_a, d, invDotTerm_def, K] using ha_eq
    have hsh' : shiftRatFunc τ (φ A) = φ A * (1 + sum_n τ + R_sh) := hsh_eq
    have hcx : algebraMap ℂ (RatFuncn 2) (κ τ * (Complex.exp (bilinPair x τ) - 1)) =
        K * (c - 1) := by dsimp only [K, c]; rw [bilinPair_comm x τ, map_mul, map_sub, map_one]
    rw [ha_eq', hsh', hcx, map_mul]; dsimp only [K, c]; ring
  choose R_u hRu_deg hRu_eq using hterm
  refine ⟨∑ τ ∈ S.attach, φ A * R_u τ.1 τ.2, ratFuncDeg_finset_sum_le S.attach _ _ (fun τ _ ↦ by
    have hm := ratFuncDeg_mul_le (ratFuncDeg_algebraMap_le A hA_deg) (hRu_deg τ.1 τ.2)
    rwa [show (((∑ γ ∈ g2PosRoots ω, n γ : ℕ) : ℤ) : WithBot ℤ) + ((-2 : ℤ) : WithBot ℤ) =
      ((((∑ γ ∈ g2PosRoots ω, n γ : ℕ) : ℤ) - 2 : ℤ) : WithBot ℤ) from by
      rw [← WithBot.coe_add, ← sub_eq_add_neg]] at hm), ?_⟩
  rw [applyRatExp_sub_op, applyRatExp_diffOp, applyRatExp_algebraMap_op, chalykhMu_apply,
    map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_attach S,
    Finset.sum_congr rfl fun τ _ ↦ hRu_eq τ.1 τ.2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_attach S (fun τ ↦ φ A *
      (algebraMap ℂ (RatFuncn 2) (κ τ * Complex.exp (bilinPair τ x)) * (sum_n τ - sum_a τ))),
    Finset.sum_attach S (fun τ ↦ φ A * (algebraMap ℂ (RatFuncn 2) (κ τ) * sum_a τ)),
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hzero_sum : ∑ τ ∈ S, algebraMap ℂ (RatFuncn 2) (κ τ) * sum_a τ = 0 := by
    dsimp only [sum_a]; simp only [Finset.mul_sum, algebraMap_C_mul_invDotTerm]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun γ _ ↦ ?_
    have hsum0 : ∑ τ ∈ S, κ τ * (bilinPair τ γ * (d γ : ℂ)) = 0 := by
      simp_rw [← mul_assoc, ← Finset.sum_mul, sum_mul_bilinPair_eq_zero_of_neg hS_neg hκ_neg γ,
        zero_mul]
    rw [sum_invDotTerm, hsum0, invDotTerm_zero]
  have hmain_sum : φ A * ∑ τ ∈ S,
      algebraMap ℂ (RatFuncn 2) (κ τ * Complex.exp (bilinPair τ x)) * (sum_n τ - sum_a τ) =
      ∑ γ ∈ g2PosRoots ω, algebraMap ℂ (RatFuncn 2) (((n γ : ℂ) - (d γ : ℂ)) *
        chalykhFactor S κ γ x) * (φ A / φ (MvPolynomial.dotLinearForm γ)) := by
    have hterm_simp : ∀ τ : Fin 2 → ℂ,
        algebraMap ℂ (RatFuncn 2) (κ τ * Complex.exp (bilinPair τ x)) * (sum_n τ - sum_a τ) =
          ∑ γ ∈ g2PosRoots ω, invDotTerm γ
            (((n γ : ℂ) - (d γ : ℂ)) * (κ τ * bilinPair τ γ * Complex.exp (bilinPair x τ))) :=
      fun τ ↦ by
        dsimp only [sum_n, sum_a]
        simp only [← Finset.sum_sub_distrib, invDotTerm_sub, Finset.mul_sum,
          algebraMap_C_mul_invDotTerm]
        exact Finset.sum_congr rfl fun γ _ ↦ by congr 1; rw [bilinPair_comm x τ]; ring
    simp_rw [hterm_simp]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [sum_invDotTerm, ← Finset.mul_sum, ← chalykhFactor_apply, ← algebraMap_C_mul_invDotTerm,
      invDotTerm_def, ← mul_div_assoc, ← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2), map_mul]; ring
  rw [hzero_sum, mul_zero, add_zero, hmain_sum]

/-- General degree-drop property of `(D - μ(x))` on arbitrary polynomials `B` of total degree `≤ d`.
-/
theorem ratFuncDeg_applyRatExp_chalykh_le {ω : ℂ} (hω : ω ≠ 0) (m : ℕ)
    {S : Finset (Fin 2 → ℂ)} {κ : (Fin 2 → ℂ) → ℂ} {a : (Fin 2 → ℂ) → RatFuncn 2}
    (ha_exp : ∀ τ ∈ S, ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      a τ = algebraMap ℂ (RatFuncn 2) (κ τ) -
        algebraMap ℂ (RatFuncn 2) (κ τ) *
          ∑ γ ∈ g2PosRoots ω,
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.C (bilinPair τ γ *
                ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))) /
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.dotLinearForm γ) + R)
    {B : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hB : B.totalDegree ≤ d) (x : Fin 2 → ℂ) :
    ratFuncDeg (applyRatExp (diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) x
      (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) B)) ≤
        (((d : ℤ) - 1 : ℤ) : WithBot ℤ) := by
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
  let ψC := algebraMap ℂ (RatFuncn 2)
  rw [applyRatExp_sub_op, applyRatExp_diffOp, applyRatExp_algebraMap_op, chalykhMu_apply,
    map_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine ratFuncDeg_finset_sum_le S _ _ fun τ hτ ↦ ?_
  obtain ⟨R_a, hRa_deg, ha_eq⟩ := ha_exp τ hτ
  let F_τ := a τ - ψC (κ τ)
  have hFτ_deg : ratFuncDeg F_τ ≤ ((-1 : ℤ) : WithBot ℤ) := by
    rw [show F_τ = -ψC (κ τ) * ∑ γ ∈ g2PosRoots ω, invDotTerm γ
        (bilinPair τ γ * ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ)) + R_a from by
      dsimp only [F_τ, ψC]; simp only [invDotTerm_def]; rw [ha_eq]; ring]
    refine (ratFuncDeg_add_le _ _).trans (max_le ?_ (hRa_deg.trans (by decide)))
    exact (ratFuncDeg_mul_le (by rw [ratFuncDeg_neg]; exact ratFuncDeg_const_le _)
      (ratFuncDeg_finset_sum_le (g2PosRoots ω) _ _ fun γ hγ ↦
        ratFuncDeg_invDotTerm_le (g2PosRoots_ne_zero hω hγ) _)).trans_eq (zero_add _)
  let c := ψC (Complex.exp (bilinPair τ x))
  have hc_deg := ratFuncDeg_const_le (n := 2) (Complex.exp (bilinPair τ x))
  have hB_deg := ratFuncDeg_algebraMap_le B hB
  have hBt_deg : ratFuncDeg (shiftRatFunc τ (φ B)) ≤ ((d : ℤ) : WithBot ℤ) := by
    rw [ratFuncDeg_shiftRatFunc]; exact hB_deg
  have hdiff_deg : ratFuncDeg (shiftRatFunc τ (φ B) - φ B) ≤ (((d : ℤ) - 1 : ℤ) : WithBot ℤ) := by
    rw [shiftRatFunc_algebraMap, ← map_sub]; exact totalDegree_taylor_sub_le τ B hB
  rw [show a τ * (c * shiftRatFunc τ (φ B) - φ B) -
      ψC (κ τ * (Complex.exp (bilinPair x τ) - 1)) * φ B =
      F_τ * (c * shiftRatFunc τ (φ B) - φ B) + ψC (κ τ) * c * (shiftRatFunc τ (φ B) - φ B) from by
    dsimp only [F_τ, c, ψC]; rw [bilinPair_comm x τ, map_mul, map_sub, map_one]; ring]
  refine (ratFuncDeg_add_le _ _).trans (max_le ?_ ((ratFuncDeg_mul_le ((ratFuncDeg_mul_le
    (ratFuncDeg_const_le _) hc_deg).trans_eq (zero_add _)) hdiff_deg).trans_eq (zero_add _)))
  have hmul := ratFuncDeg_mul_le hFτ_deg ((ratFuncDeg_sub_le _ _).trans
    (max_le ((ratFuncDeg_mul_le hc_deg hBt_deg).trans_eq (zero_add _)) hB_deg))
  rwa [show ((-1 : ℤ) : WithBot ℤ) + ((d : ℤ) : WithBot ℤ) = (((d : ℤ) - 1 : ℤ) : WithBot ℤ)
    from by rw [← WithBot.coe_add, add_comm, ← sub_eq_add_neg]] at hmul

/-- Degree and leading-component extraction from
`ratFuncDeg (algebraMap P' - algebraMap H) ≤ d - 1`. -/
theorem poly_totalDegree_and_homogeneousComponent_of_ratFuncDeg
    {P' H : MvPolynomial (Fin 2) ℂ} {d : ℕ} (hH : H.totalDegree ≤ d)
    (hdeg : ratFuncDeg (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P' -
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) H) ≤ (((d : ℤ) - 1 : ℤ) : WithBot ℤ)) :
    P'.totalDegree ≤ d ∧ P'.homogeneousComponent d = H.homogeneousComponent d := by
  by_cases h0 : P' - H = 0
  · rw [sub_eq_zero.mp h0]; exact ⟨hH, rfl⟩
  · have hlt : (P' - H).totalDegree < d := by
      rw [← map_sub, ratFuncDeg_algebraMap_of_ne_zero h0, WithBot.coe_le_coe] at hdeg; omega
    have hadd : P' = H + (P' - H) := by ring
    refine ⟨by rw [hadd]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le hH hlt.le), ?_⟩
    conv_lhs => rw [hadd]
    rw [map_add, MvPolynomial.homogeneousComponent_eq_zero d _ hlt, add_zero]

/-- Strict degree drop from `ratFuncDeg (algebraMap P') ≤ M - 1` when `1 ≤ M`. -/
theorem totalDegree_lt_of_ratFuncDeg_le {P' : MvPolynomial (Fin 2) ℂ} {M : ℕ} (hM : 1 ≤ M)
    (hdeg : ratFuncDeg (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P') ≤
      (((M : ℤ) - 1 : ℤ) : WithBot ℤ)) : P'.totalDegree < M := by
  by_cases h0 : P' = 0
  · subst h0; rw [MvPolynomial.totalDegree_zero]; omega
  · rw [ratFuncDeg_algebraMap_of_ne_zero h0, WithBot.coe_le_coe] at hdeg; omega

end Lemma52AndBridge

/-! ### 4. Generalized $k$-Step, $M$-Step, and $(M+1)$-Step Chalykh Iteration -/

section ChalykhIterationMain

/-- Multi-index set $\{ r : G_{2,+} \to \mathbb{N} \mid r(\gamma) \le m_\gamma + m_{2\gamma},\;
\sum_{\gamma \in G_{2,+}} r(\gamma) = k \}$ indexing the $k$-th Chalykh step. -/
noncomputable def chalykhMultiIndices (ω : ℂ) (m k : ℕ) : Finset (↥(g2PosRoots ω) → ℕ) := by
  classical
  exact (Fintype.piFinset (fun γ : ↥(g2PosRoots ω) ↦
    Finset.range (ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1) + 1))).filter
      (fun r ↦ ∑ γ : ↥(g2PosRoots ω), r γ = k)

theorem mem_chalykhMultiIndices {ω : ℂ} {m k : ℕ} {r : ↥(g2PosRoots ω) → ℕ} :
    r ∈ chalykhMultiIndices ω m k ↔
      (∀ γ : ↥(g2PosRoots ω), r γ ≤ ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1)) ∧
        ∑ γ : ↥(g2PosRoots ω), r γ = k := by
  classical
  simp only [chalykhMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    Nat.lt_succ_iff]

private lemma chalykhMultiIndices_zero (ω : ℂ) (m : ℕ) :
    chalykhMultiIndices ω m 0 = {fun _ ↦ 0} := by
  ext r; rw [mem_chalykhMultiIndices, Finset.mem_singleton]
  exact ⟨fun ⟨_, hs⟩ ↦ funext fun γ ↦ (Finset.sum_eq_zero_iff.mp hs) γ (Finset.mem_univ γ),
    fun h ↦ by subst h; simp⟩

private lemma chalykhMultiIndices_top {ω : ℂ} (hω : ω ≠ 0) (m : ℕ) :
    chalykhMultiIndices ω m (12 * m + 3) =
      {fun γ : ↥(g2PosRoots ω) ↦ ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1)} := by
  let d : ↥(g2PosRoots ω) → ℕ := fun γ ↦ ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1)
  have hsum_d : ∑ γ : ↥(g2PosRoots ω), d γ = 12 * m + 3 := by
    rw [Finset.sum_coe_sort (g2PosRoots ω) (fun γ ↦ ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ))]
    exact sum_g2PosRoots_mult_add_two_smul hω m
  ext r; rw [mem_chalykhMultiIndices, Finset.mem_singleton]
  refine ⟨fun ⟨hle, hs⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨fun _ ↦ le_rfl, hsum_d⟩⟩
  have h_le_d : ∑ γ : ↥(g2PosRoots ω), r γ = ∑ γ : ↥(g2PosRoots ω), d γ := hs.trans hsum_d.symm
  rw [Finset.sum_eq_sum_iff_of_le (fun γ _ ↦ hle γ)] at h_le_d
  exact funext fun γ ↦ h_le_d γ (Finset.mem_univ γ)

private lemma applyRatExp_C_mul {n : ℕ} (D : RationalShiftOp n) (x : Fin n → ℂ) (c : ℂ)
    (P : MvPolynomial (Fin n) ℂ) :
    applyRatExp D x (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) (MvPolynomial.C c * P)) =
      algebraMap ℂ (RatFuncn n) c *
        applyRatExp D x (algebraMap (MvPolynomial (Fin n) ℂ) (RatFuncn n) P) := by
  rw [applyRatExp_def, applyRatExp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [map_mul, map_mul, shiftRatFunc_algebraMap, MvPolynomial.taylor_C,
    IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin n) ℂ) (RatFuncn n) c,
    MvPolynomial.algebraMap_eq]; ring

private lemma applyRatExp_finset_sum_right {n : ℕ} {ι : Type*} (D : RationalShiftOp n)
    (x : Fin n → ℂ) (s : Finset ι) (f : ι → RatFuncn n) :
    applyRatExp D x (∑ i ∈ s, f i) = ∑ i ∈ s, applyRatExp D x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, applyRatExp_def]; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, applyRatExp_add_right, ih, Finset.sum_insert ha]

private lemma prod_g2PosRoots_attach_update {ω : ℂ} (hω : ω ≠ 0)
    (n : ↥(g2PosRoots ω) → ℕ) (δ : ↥(g2PosRoots ω)) (hδ : 1 ≤ n δ) :
    algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
        (∏ γ : ↥(g2PosRoots ω), MvPolynomial.dotLinearForm γ.1 ^ n γ) /
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.dotLinearForm δ.1) =
    algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (∏ γ : ↥(g2PosRoots ω),
      MvPolynomial.dotLinearForm γ.1 ^ Function.update n δ (n δ - 1) γ) := by
  have hδ0 : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.dotLinearForm δ.1) ≠
      0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (mt MvPolynomial.dotLinearForm_eq_zero_iff.mp (g2PosRoots_ne_zero hω δ.2))
  have hsplit := (Finset.mul_prod_erase Finset.univ
    (fun γ : ↥(g2PosRoots ω) ↦ MvPolynomial.dotLinearForm γ.1 ^ n γ) (Finset.mem_univ δ)).symm
  have hsplit' : (∏ γ : ↥(g2PosRoots ω),
        MvPolynomial.dotLinearForm γ.1 ^ Function.update n δ (n δ - 1) γ) =
      MvPolynomial.dotLinearForm δ.1 ^ (n δ - 1) *
        ∏ γ ∈ Finset.univ.erase δ, MvPolynomial.dotLinearForm γ.1 ^ n γ := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun γ ↦ MvPolynomial.dotLinearForm γ.1 ^ Function.update n δ (n δ - 1) γ)
      (Finset.mem_univ δ), Function.update_self]
    exact congrArg (_ * ·) (Finset.prod_congr rfl fun γ hγ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hγ)])
  have hpow : algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.dotLinearForm δ.1) ^
      n δ = algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.dotLinearForm δ.1) ^
        (n δ - 1) *
      algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (MvPolynomial.dotLinearForm δ.1) := by
    rw [← pow_succ, Nat.sub_add_cancel hδ]
  rw [hsplit, hsplit', map_mul, map_mul, map_pow, map_pow, hpow]; field_simp [hδ0]

private noncomputable def combTerm {ι : Type*} [Fintype ι] (d : ι → ℕ) (F : ι → ℂ)
    (L : ι → MvPolynomial (Fin 2) ℂ) (k : ℕ) (r : ι → ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (((k.factorial : ℕ) : ℂ) *
    (∏ γ : ι, (Nat.choose (d γ) (r γ) : ℂ)) * ∏ γ : ι, F γ ^ r γ) *
    ∏ γ : ι, L γ ^ (2 * d γ - r γ)

private noncomputable def combStepTerm {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ)
    (F : ι → ℂ) (L : ι → MvPolynomial (Fin 2) ℂ) (k : ℕ) (r : ι → ℕ) (δ : ι) :
    MvPolynomial (Fin 2) ℂ :=
  if r δ < d δ then
    MvPolynomial.C (((d δ - r δ : ℕ) : ℂ) * F δ * (((k.factorial : ℕ) : ℂ) *
      (∏ γ : ι, (Nat.choose (d γ) (r γ) : ℂ)) * ∏ γ : ι, F γ ^ r γ)) *
      ∏ γ : ι, L γ ^ (2 * d γ - Function.update r δ (r δ + 1) γ)
  else 0

private lemma comb_step_sum_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℕ) (F : ι → ℂ) (L : ι → MvPolynomial (Fin 2) ℂ) (k : ℕ)
    (Sk Sk1 : Finset (ι → ℕ))
    (hSk : ∀ {r}, r ∈ Sk ↔ (∀ γ, r γ ≤ d γ) ∧ ∑ γ, r γ = k)
    (hSk1 : ∀ {r}, r ∈ Sk1 ↔ (∀ γ, r γ ≤ d γ) ∧ ∑ γ, r γ = k + 1) :
    (∑ r ∈ Sk, ∑ δ : ι, combStepTerm d F L k r δ) = ∑ r' ∈ Sk1, combTerm d F L (k + 1) r' := by
  classical
  have hrhs_split : (∑ r' ∈ Sk1, combTerm d F L (k + 1) r') = ∑ δ : ι, ∑ r' ∈ Sk1,
      if 0 < r' δ then MvPolynomial.C (((r' δ : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ) *
        (∏ γ : ι, (Nat.choose (d γ) (r' γ) : ℂ)) * ∏ γ : ι, F γ ^ r' γ) *
        ∏ γ : ι, L γ ^ (2 * d γ - r' γ) else 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r' hr' ↦ ?_
    have hC_sum : (((k + 1).factorial : ℕ) : ℂ) =
        ∑ δ : ι, ((r' δ : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, (hSk1.mp hr').2, Nat.factorial_succ, Nat.cast_mul]
    simp only [combTerm, hC_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    by_cases hpos : 0 < r' δ
    · simp only [hpos, ↓reduceIte]
    · simp [show r' δ = 0 by omega]
  rw [Finset.sum_comm, hrhs_split]; refine Finset.sum_congr rfl fun δ _ ↦ ?_
  have hsum_upd : ∀ (f : ι → ℕ) (a : ℕ),
      (∑ γ, Function.update f δ a γ) + f δ = (∑ γ, f γ) + a := fun f a ↦ by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ δ),
      ← Finset.add_sum_erase Finset.univ (Function.update f δ a) (Finset.mem_univ δ),
      Function.update_self, Finset.sum_congr rfl fun γ hγ ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hγ) _ _]; ring
  simp only [combStepTerm, ← Finset.sum_filter (s := Sk) (p := fun r ↦ r δ < d δ),
    ← Finset.sum_filter (s := Sk1) (p := fun r' ↦ 0 < r' δ)]
  refine Finset.sum_nbij' (fun r ↦ Function.update r δ (r δ + 1))
    (fun r' ↦ Function.update r' δ (r' δ - 1)) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨⟨hle, hsum⟩, hlt⟩ := hSk.mp (Finset.mem_filter.mp hr).1, (Finset.mem_filter.mp hr).2
    rw [Finset.mem_filter, hSk1]
    have hsum' := hsum_upd r (r δ + 1)
    refine ⟨⟨fun γ ↦ ?_, by omega⟩, by simp⟩
    by_cases hγ : γ = δ
    · simp [hγ]; omega
    · simp [hγ, hle]
  · intro r' hr'
    obtain ⟨⟨hle, hsum⟩, hpos⟩ := hSk1.mp (Finset.mem_filter.mp hr').1, (Finset.mem_filter.mp hr').2
    rw [Finset.mem_filter, hSk]
    have hsum' := hsum_upd r' (r' δ - 1); have hleδ := hle δ
    refine ⟨⟨fun γ ↦ ?_, by omega⟩, by rw [Function.update_self]; omega⟩
    by_cases hγ : γ = δ
    · simp [hγ]; omega
    · simp [hγ, hle]
  · intro r _; ext γ; by_cases hγ : γ = δ <;> simp [hγ]
  · intro r' hr'; have hpos : 0 < r' δ := (Finset.mem_filter.mp hr').2
    ext γ; by_cases hγ : γ = δ <;> simp [hγ]; omega
  · intro r hr
    have hlt : r δ < d δ := (Finset.mem_filter.mp hr).2
    congr 2; let r' := Function.update r δ (r δ + 1)
    have hchoose : ((d δ - r δ : ℕ) : ℂ) * (Nat.choose (d δ) (r δ) : ℂ) =
        ((r' δ : ℕ) : ℂ) * (Nat.choose (d δ) (r' δ) : ℂ) := by
      have hnat : (d δ - r δ) * Nat.choose (d δ) (r δ) = (r δ + 1) * Nat.choose (d δ) (r δ + 1) :=
        by rw [mul_comm (r δ + 1), Nat.choose_succ_right_eq, mul_comm]
      dsimp only [r']; rw [Function.update_self]; exact_mod_cast hnat
    have hprod_choose : ((d δ - r δ : ℕ) : ℂ) * ∏ γ : ι, (Nat.choose (d γ) (r γ) : ℂ) =
        ((r' δ : ℕ) : ℂ) * ∏ γ : ι, (Nat.choose (d γ) (r' γ) : ℂ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun γ ↦ (Nat.choose (d γ) (r γ) : ℂ))
          (Finset.mem_univ δ), ← Finset.mul_prod_erase Finset.univ
          (fun γ ↦ (Nat.choose (d γ) (r' γ) : ℂ)) (Finset.mem_univ δ), ← mul_assoc, ← mul_assoc,
        hchoose]
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun γ hγ ↦ by
        rw [show r' γ = r γ from Function.update_of_ne (Finset.ne_of_mem_erase hγ) _ r])
    have hprod_fac : F δ * ∏ γ : ι, F γ ^ r γ = ∏ γ : ι, F γ ^ r' γ := by
      rw [← Finset.mul_prod_erase Finset.univ (fun γ ↦ F γ ^ r γ) (Finset.mem_univ δ),
        ← Finset.mul_prod_erase Finset.univ (fun γ ↦ F γ ^ r' γ) (Finset.mem_univ δ), ← mul_assoc]
      dsimp only [r']; rw [Function.update_self, pow_succ']
      exact congrArg (_ * ·) (Finset.prod_congr rfl fun γ hγ ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hγ) (r δ + 1) r])
    calc ((d δ - r δ : ℕ) : ℂ) * F δ *
          (((k.factorial : ℕ) : ℂ) * (∏ γ : ι, (Nat.choose (d γ) (r γ) : ℂ)) * ∏ γ : ι, F γ ^ r γ)
        = ((k.factorial : ℕ) : ℂ) * (((d δ - r δ : ℕ) : ℂ) *
            ∏ γ : ι, (Nat.choose (d γ) (r γ) : ℂ)) * (F δ * ∏ γ : ι, F γ ^ r γ) := by ring
      _ = ((k.factorial : ℕ) : ℂ) * (((r' δ : ℕ) : ℂ) * ∏ γ : ι, (Nat.choose (d γ) (r' γ) : ℂ)) *
            ∏ γ : ι, F γ ^ r' γ := by rw [hprod_choose, hprod_fac]
      _ = ((r' δ : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ) *
            (∏ γ : ι, (Nat.choose (d γ) (r' γ) : ℂ)) * ∏ γ : ι, F γ ^ r' γ := by ring

private lemma pres_Dmu {ω : ℂ} (m : ℕ) {S : Finset (Fin 2 → ℂ)} {κ : (Fin 2 → ℂ) → ℂ}
    {a : (Fin 2 → ℂ) → RatFuncn 2} (hD_lin : HasLinearFactorDenominators (diffOp S a))
    (hpres : ∀ f ∈ ag2QuasiInvariantSubring ω m, HasEntireApplication (diffOp S a) f ∧
      applyEntire (diffOp S a) f ∈ ag2QuasiInvariantSubring ω m) (x : Fin 2 → ℂ) :
    let Dμ := diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)
    HasLinearFactorDenominators Dμ ∧
      ∀ f ∈ (ag2QuasiInvariantSubring ω m : Set ((Fin 2 → ℂ) → ℂ)), HasEntireApplication Dμ f ∧
        applyEntire Dμ f ∈ (ag2QuasiInvariantSubring ω m : Set ((Fin 2 → ℂ) → ℂ)) := by
  intro Dμ
  have hconst_mem : (fun _ : Fin 2 → ℂ ↦ chalykhMu S κ x) ∈ ag2QuasiInvariantSubring ω m :=
    mem_ag2QuasiInvariantSubring.mpr
      ⟨fun _ _ ↦ analyticAt_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
  refine ⟨hD_lin.sub (hasLinearFactorDenominators_algebraMap (chalykhMu S κ x)), fun f hf ↦ ?_⟩
  have hf_anal := (mem_ag2QuasiInvariantSubring.mp hf).1
  have hf_cont := continuous_iff_continuousAt.mpr fun z ↦ (hf_anal z (mem_univ z)).continuousAt
  obtain ⟨hD_app, hD_mem⟩ := hpres f hf
  have hμ_app := hasEntireApplication_algebraMap (chalykhMu S κ x) hf_anal
  refine ⟨HasEntireApplication.sub hf_cont hD_app hμ_app, ?_⟩
  rw [applyEntire_sub hf_cont hD_app hμ_app, applyEntire_algebraMap (chalykhMu S κ x) hf_anal]
  exact sub_mem hD_mem (mul_mem hconst_mem hf)

/-- **Generalized $k$-step Chalykh iteration**: for any `k ≤ 12 * m + 3`, applying
`(diffOp S a - chalykhMu S κ x) ^ k` to `ag2SeedPoly ω m * exp⟨·, x⟩` produces
`P^(k)(z, x) exp⟨z, x⟩ ∈ ag2QuasiInvariantSubring ω m` with
`P^(k).totalDegree ≤ 2 * (12 * m + 3) - k` and the exact combinatorial top-homogeneous component. -/
theorem chalykh_iterate_step {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (_hm : 1 ≤ m)
    {S : Finset (Fin 2 → ℂ)} {κ : (Fin 2 → ℂ) → ℂ} {a : (Fin 2 → ℂ) → RatFuncn 2}
    (hS_neg : ∀ τ ∈ S, -τ ∈ S) (hκ_neg : ∀ τ ∈ S, κ (-τ) = κ τ)
    (ha_exp : ∀ τ ∈ S, ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      a τ = algebraMap ℂ (RatFuncn 2) (κ τ) -
        algebraMap ℂ (RatFuncn 2) (κ τ) *
          ∑ γ ∈ g2PosRoots ω,
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.C (bilinPair τ γ *
                ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))) /
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.dotLinearForm γ) + R)
    (hD_lin : HasLinearFactorDenominators (diffOp S a))
    (hpres : ∀ f ∈ ag2QuasiInvariantSubring ω m,
      HasEntireApplication (diffOp S a) f ∧
      applyEntire (diffOp S a) f ∈ ag2QuasiInvariantSubring ω m)
    (x : Fin 2 → ℂ) :
    ∀ k : ℕ, k ≤ 12 * m + 3 →
      ∃ P : MvPolynomial (Fin 2) ℂ,
        HasEntireApplication
          ((diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ k)
          (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) ∧
        applyRatExp
          ((diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ k) x
          (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (ag2SeedPoly ω m)) =
          algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P ∧
        applyEntire
          ((diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ k)
          (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) =
          (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∧
        (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∈
          ag2QuasiInvariantSubring ω m ∧
        P.totalDegree ≤ 2 * (12 * m + 3) - k ∧
        P.homogeneousComponent (2 * (12 * m + 3) - k) =
          ∑ r ∈ chalykhMultiIndices ω m k,
            MvPolynomial.C (((k.factorial : ℕ) : ℂ) *
              (∏ γ : ↥(g2PosRoots ω),
                (Nat.choose (ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1)) (r γ) : ℂ)) *
              ∏ γ : ↥(g2PosRoots ω), chalykhFactor S κ γ.1 x ^ r γ) *
            ∏ γ : ↥(g2PosRoots ω),
              MvPolynomial.dotLinearForm γ.1 ^
                (2 * (ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1)) - r γ) := by
  classical
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
  let Dμ := diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)
  let q₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
    MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)
  have hq₀_mem := eval_ag2SeedPoly_mul_exp_mem ω m x
  have hR_entire : ∀ f ∈ (ag2QuasiInvariantSubring ω m : Set ((Fin 2 → ℂ) → ℂ)),
      AnalyticOnNhd ℂ f Set.univ := fun _ hf ↦ (mem_ag2QuasiInvariantSubring.mp hf).1
  obtain ⟨hDμ_lin, hpres_Dμ⟩ := pres_Dmu m hD_lin hpres x
  let M := 12 * m + 3
  let d : ↥(g2PosRoots ω) → ℕ := fun γ ↦ ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1)
  let F : ↥(g2PosRoots ω) → ℂ := fun γ ↦ chalykhFactor S κ γ.1 x
  let L_lin : ↥(g2PosRoots ω) → MvPolynomial (Fin 2) ℂ := fun γ ↦ MvPolynomial.dotLinearForm γ.1
  have hsum_d : ∑ γ : ↥(g2PosRoots ω), d γ = M := by
    rw [Finset.sum_coe_sort (g2PosRoots ω) (fun γ ↦ ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ))]
    exact sum_g2PosRoots_mult_add_two_smul hω m
  have hsum_rem : ∀ (r : ↥(g2PosRoots ω) → ℕ) (s : ℕ), (∀ γ, r γ ≤ d γ) →
      ∑ γ, r γ = s → ∑ γ : ↥(g2PosRoots ω), (2 * d γ - r γ) = 2 * M - s := by
    intro r s hle hs; refine eq_tsub_of_add_eq ?_
    rw [← hs, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun γ _ ↦
      Nat.sub_add_cancel ((hle γ).trans (by omega)), ← Finset.mul_sum, hsum_d]
  intro k hk; induction k with
  | zero =>
    refine ⟨ag2SeedPoly ω m, (applyEntire_pow_of_preserves hR_entire hpres_Dμ 0 hq₀_mem).1,
      by simp, ?_, hq₀_mem, by simpa using totalDegree_ag2SeedPoly_le hω m, ?_⟩
    · rw [(applyEntire_pow_of_preserves hR_entire hpres_Dμ 0 hq₀_mem).2.1]; rfl
    · rw [Nat.sub_zero, homogeneousComponent_ag2SeedPoly hω m, chalykhMultiIndices_zero]
      simp only [Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, Nat.choose_zero_right,
        Finset.prod_const_one, pow_zero, mul_one, map_one, one_mul, Nat.sub_zero]
      exact (Finset.prod_coe_sort (g2PosRoots ω) fun γ ↦
        MvPolynomial.dotLinearForm γ ^ (2 * (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)))).symm
  | succ k ih =>
    obtain ⟨P, _, hP_rat, _, hP_mem, hP_deg, hP_hot⟩ := ih (by omega)
    have hpow := applyEntire_pow_of_preserves hR_entire hpres_Dμ (k + 1) hq₀_mem
    obtain ⟨P', hP'_rat, hP'_ent⟩ :=
      exists_mvPolynomial_of_entire_ratExp (hDμ_lin.pow (k + 1)) (ag2SeedPoly ω m) x hpow.1
    have hP'_mem : (fun z ↦ MvPolynomial.eval z P' * Complex.exp (bilinPair z x)) ∈
        ag2QuasiInvariantSubring ω m := by
      have hmem := hpow.2.2; rw [← hpow.2.1] at hmem
      rwa [← (funext hP'_ent : _ = fun z ↦ MvPolynomial.eval z P' * Complex.exp (bilinPair z x))]
    let H := P.homogeneousComponent (2 * M - k)
    let L := P - H
    have hH_deg : H.totalDegree ≤ 2 * M - k :=
      (MvPolynomial.homogeneousComponent_isHomogeneous _ _).totalDegree_le
    have hL_deg : L.totalDegree ≤ 2 * M - (k + 1) := by
      have hL_lt := totalDegree_lt_of_homogeneousComponent_eq_zero L (by omega)
        ((MvPolynomial.totalDegree_sub _ _).trans (max_le hP_deg hH_deg)) (by
          dsimp only [L, H]
          rw [map_sub, MvPolynomial.homogeneousComponent_eq_self
            (MvPolynomial.homogeneousComponent_isHomogeneous _ _), sub_self])
      omega
    let H_next := ∑ r' ∈ chalykhMultiIndices ω m (k + 1), combTerm d F L_lin (k + 1) r'
    have hH_next_hom : H_next.IsHomogeneous (2 * M - (k + 1)) := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r' hr' ↦ MvPolynomial.IsHomogeneous.C_mul ?_ _
      have hprod_hom := MvPolynomial.IsHomogeneous.prod Finset.univ
        (fun γ : ↥(g2PosRoots ω) ↦ L_lin γ ^ (2 * d γ - r' γ)) (fun γ ↦ 2 * d γ - r' γ)
        fun γ _ ↦ by simpa [L_lin] using (MvPolynomial.isHomogeneous_dotLinearForm γ.1).pow _
      have hr'_mem := mem_chalykhMultiIndices.mp hr'
      rwa [hsum_rem r' (k + 1) hr'_mem.1 hr'_mem.2] at hprod_hom
    have hsingle : ∀ r ∈ chalykhMultiIndices ω m k, ∃ R_r : RatFuncn 2,
        ratFuncDeg R_r ≤ (((2 * M - (k + 1) : ℕ) : ℤ) - 1 : ℤ) ∧
        applyRatExp Dμ x (φ (combTerm d F L_lin k r)) =
          φ (∑ δ : ↥(g2PosRoots ω), combStepTerm d F L_lin k r δ) + R_r := by
      intro r hr; obtain ⟨hr_le, hr_sum⟩ := mem_chalykhMultiIndices.mp hr
      let n_r : (Fin 2 → ℂ) → ℕ := fun γ ↦
        if hγ : γ ∈ g2PosRoots ω then 2 * d ⟨γ, hγ⟩ - r ⟨γ, hγ⟩ else 0
      have hprod_nr : (∏ γ ∈ g2PosRoots ω, MvPolynomial.dotLinearForm γ ^ n_r γ) =
          ∏ γ : ↥(g2PosRoots ω), L_lin γ ^ (2 * d γ - r γ) := by
        rw [← Finset.prod_coe_sort (g2PosRoots ω) (fun γ ↦ MvPolynomial.dotLinearForm γ ^ n_r γ)]
        exact Finset.prod_congr rfl fun γ _ ↦ by simp only [n_r, L_lin, dite_eq_left γ.2]
      have hsum_nr : ∑ γ ∈ g2PosRoots ω, n_r γ = 2 * M - k := by
        rw [← Finset.sum_coe_sort (g2PosRoots ω) n_r, Finset.sum_congr rfl fun γ _ ↦
          (dite_eq_left γ.2 : n_r γ.1 = 2 * d γ - r γ)]
        exact hsum_rem r k hr_le hr_sum
      obtain ⟨R_nr, hR_nr, hstep⟩ := chalykh_one_step hω m hS_neg hκ_neg ha_exp n_r x
      rw [hprod_nr] at hstep; rw [hsum_nr] at hR_nr
      let c_r := ((k.factorial : ℕ) : ℂ) *
        (∏ γ : ↥(g2PosRoots ω), (Nat.choose (d γ) (r γ) : ℂ)) * ∏ γ : ↥(g2PosRoots ω), F γ ^ r γ
      refine ⟨algebraMap ℂ (RatFuncn 2) c_r * R_nr, ?_, ?_⟩
      · have hcast : ((((2 * M - k : ℕ) : ℤ) - 2 : ℤ) : WithBot ℤ) =
            ((((2 * M - (k + 1) : ℕ) : ℤ) - 1 : ℤ) : WithBot ℤ) := by congr 1; omega
        rw [← hcast]; exact (ratFuncDeg_mul_le (ratFuncDeg_const_le _) hR_nr).trans_eq (zero_add _)
      · rw [combTerm, applyRatExp_C_mul, hstep, mul_add, map_sum]; congr 1
        rw [Finset.mul_sum, ← Finset.sum_coe_sort (g2PosRoots ω)]
        refine Finset.sum_congr rfl fun δ _ ↦ ?_
        rw [show n_r δ.1 = 2 * d δ - r δ from dite_eq_left δ.2,
          show ag2Mult ω m δ.1 + ag2Mult ω m ((2 : ℂ) • δ.1) = d δ from rfl]
        have hr_d : r δ ≤ d δ := hr_le δ
        by_cases hlt : r δ < d δ
        · have hupd_eq : Function.update (fun γ : ↥(g2PosRoots ω) ↦ 2 * d γ - r γ) δ
              (2 * d δ - r δ - 1) =
              fun γ : ↥(g2PosRoots ω) ↦ 2 * d γ - Function.update r δ (r δ + 1) γ := by
            ext γ; by_cases hγ : γ = δ <;> simp [hγ]; omega
          have hdiv := prod_g2PosRoots_attach_update hω (fun γ ↦ 2 * d γ - r γ) δ (by omega)
          rw [hupd_eq] at hdiv
          have hsub_cast : ((2 * d δ - r δ : ℕ) : ℂ) - (d δ : ℂ) = ((d δ - r δ : ℕ) : ℂ) := by
            rw [Nat.cast_sub (hr_d.trans (by omega)), Nat.cast_sub hr_d]; push_cast; ring
          rw [hdiv, hsub_cast, ← mul_assoc, ← map_mul,
            IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) (RatFuncn 2),
            MvPolynomial.algebraMap_eq, ← map_mul, combStepTerm,
            ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          refine congrArg φ (congr_arg₂ (· * ·) (congrArg MvPolynomial.C ?_) rfl)
          dsimp only [c_r, F]; ring
        · rw [show r δ = d δ by omega, show 2 * d δ - d δ = d δ by omega, sub_self, zero_mul,
            map_zero, zero_mul, mul_zero, combStepTerm, ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
            map_zero]
    choose R_r hRr_deg hRr_eq using hsingle
    have hH_eq : applyRatExp Dμ x (φ H) =
        φ H_next + ∑ r ∈ (chalykhMultiIndices ω m k).attach, R_r r.1 r.2 := by
      have hH_app : applyRatExp Dμ x (φ H) = ∑ r ∈ (chalykhMultiIndices ω m k).attach,
          (φ (∑ δ : ↥(g2PosRoots ω), combStepTerm d F L_lin k r.1 δ) + R_r r.1 r.2) := by
        dsimp only [H]; rw [hP_hot, map_sum, applyRatExp_finset_sum_right,
          ← Finset.sum_attach (chalykhMultiIndices ω m k)]
        exact Finset.sum_congr rfl fun r _ ↦ hRr_eq r.1 r.2
      rw [hH_app, Finset.sum_add_distrib, Finset.sum_attach (chalykhMultiIndices ω m k)
          (fun r ↦ φ (∑ δ : ↥(g2PosRoots ω), combStepTerm d F L_lin k r δ)), ← map_sum,
        comb_step_sum_gen d F L_lin k _ _ mem_chalykhMultiIndices mem_chalykhMultiIndices]
    have hdiff_deg : ratFuncDeg (φ P' - φ H_next) ≤
        ((((2 * M - (k + 1) : ℕ) : ℤ) - 1 : ℤ) : WithBot ℤ) := by
      rw [show φ P' = applyRatExp Dμ x (φ P) from by rw [← hP'_rat, pow_succ', applyRatExp_mul_op,
          hP_rat], show P = H + L from by dsimp only [L]; ring, map_add, applyRatExp_add_right,
        hH_eq, add_assoc, add_sub_cancel_left]
      exact (ratFuncDeg_add_le _ _).trans (max_le
        (ratFuncDeg_finset_sum_le _ _ _ fun r _ ↦ hRr_deg r.1 r.2)
        (ratFuncDeg_applyRatExp_chalykh_le hω m ha_exp hL_deg x))
    obtain ⟨hP'_deg, hP'_hot⟩ :=
      poly_totalDegree_and_homogeneousComponent_of_ratFuncDeg hH_next_hom.totalDegree_le hdiff_deg
    rw [MvPolynomial.homogeneousComponent_eq_self hH_next_hom] at hP'_hot
    exact ⟨P', hpow.1, hP'_rat, funext hP'_ent, hP'_mem, hP'_deg, hP'_hot⟩

/-- **Generalized $M$-step Chalykh theorem** (`M = 12 * m + 3`):
`(diffOp S a - chalykhMu S κ x) ^ (12 * m + 3) [Q(z) exp⟨z, x⟩] = P_M(z, x) exp⟨z, x⟩`
lies in `ag2QuasiInvariantSubring ω m`, has `totalDegree ≤ 12 * m + 3`, and has exact leading
homogeneous component `chalykhC ω m S κ x • (ag2Config ω hω m hm).topHomogeneous`. -/
theorem chalykh_M_step {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin 2 → ℂ)} {κ : (Fin 2 → ℂ) → ℂ} {a : (Fin 2 → ℂ) → RatFuncn 2}
    (hS_neg : ∀ τ ∈ S, -τ ∈ S) (hκ_neg : ∀ τ ∈ S, κ (-τ) = κ τ)
    (ha_exp : ∀ τ ∈ S, ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      a τ = algebraMap ℂ (RatFuncn 2) (κ τ) -
        algebraMap ℂ (RatFuncn 2) (κ τ) *
          ∑ γ ∈ g2PosRoots ω,
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.C (bilinPair τ γ *
                ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))) /
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.dotLinearForm γ) + R)
    (hD_lin : HasLinearFactorDenominators (diffOp S a))
    (hpres : ∀ f ∈ ag2QuasiInvariantSubring ω m,
      HasEntireApplication (diffOp S a) f ∧
      applyEntire (diffOp S a) f ∈ ag2QuasiInvariantSubring ω m)
    (x : Fin 2 → ℂ) :
    ∃ P : MvPolynomial (Fin 2) ℂ,
      HasEntireApplication
        ((diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ (12 * m + 3))
        (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) ∧
      applyRatExp
        ((diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ (12 * m + 3)) x
        (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (ag2SeedPoly ω m)) =
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P ∧
      applyEntire
        ((diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)) ^ (12 * m + 3))
        (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) =
        (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∧
      (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∈
        ag2QuasiInvariantSubring ω m ∧
      P.totalDegree ≤ 12 * m + 3 ∧
      P.homogeneousComponent (12 * m + 3) =
        MvPolynomial.C (chalykhC ω m S κ x) * (ag2Config ω hω m hm).topHomogeneous := by
  classical
  obtain ⟨P, happ, hrat, hent, hmem, hdeg, hhot⟩ :=
    chalykh_iterate_step hω hm hS_neg hκ_neg ha_exp hD_lin hpres x (12 * m + 3) le_rfl
  refine ⟨P, happ, hrat, hent, hmem, hdeg.trans (by omega), ?_⟩
  rw [show 2 * (12 * m + 3) - (12 * m + 3) = 12 * m + 3 by omega,
    chalykhMultiIndices_top hω m, Finset.sum_singleton] at hhot
  have hpow : (∏ γ : ↥(g2PosRoots ω), MvPolynomial.dotLinearForm γ.1 ^
      (2 * (ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1)) -
        (ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1)))) =
      MvPolynomial.C (1 / 8 : ℂ) * (ag2Config ω hω m hm).topHomogeneous := by
    rw [← prod_g2PosRoots_eq_one_eighth_topHomogeneous hω m hm,
      ← Finset.prod_coe_sort (g2PosRoots ω)
        (fun γ ↦ MvPolynomial.dotLinearForm γ ^ (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)))]
    exact Finset.prod_congr rfl fun γ _ ↦ congrArg _ (by omega)
  rw [hhot, (by simp : ∏ γ : ↥(g2PosRoots ω), (Nat.choose (ag2Mult ω m γ.1 + ag2Mult ω m
    ((2 : ℂ) • γ.1)) (ag2Mult ω m γ.1 + ag2Mult ω m ((2 : ℂ) • γ.1)) : ℂ) = 1),
    mul_one, hpow, ← mul_assoc, ← map_mul]; congr 2
  rw [chalykhC_apply, ← Finset.prod_coe_sort (g2PosRoots ω)
    (fun γ ↦ chalykhFactor S κ γ x ^ (ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ)))]; ring

/-- **Generalized $(M+1)$-step vanishing and eigenfunction theorem** (`M = 12 * m + 3`):
on `(ag2Config ω hω m hm).regularLocus`,
`(diffOp S a - chalykhMu S κ x) ^ (M + 1) [Q e^{⟨·, x⟩}] = 0`
and hence `diffOp S a` acts on the $M$-th iterate by multiplication by `chalykhMu S κ x`. -/
theorem chalykh_eigenfunction {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {S : Finset (Fin 2 → ℂ)} {κ : (Fin 2 → ℂ) → ℂ} {a : (Fin 2 → ℂ) → RatFuncn 2}
    (hS_neg : ∀ τ ∈ S, -τ ∈ S) (hκ_neg : ∀ τ ∈ S, κ (-τ) = κ τ)
    (ha_exp : ∀ τ ∈ S, ∃ R : RatFuncn 2, ratFuncDeg R ≤ ((-2 : ℤ) : WithBot ℤ) ∧
      a τ = algebraMap ℂ (RatFuncn 2) (κ τ) -
        algebraMap ℂ (RatFuncn 2) (κ τ) *
          ∑ γ ∈ g2PosRoots ω,
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.C (bilinPair τ γ *
                ((ag2Mult ω m γ + ag2Mult ω m ((2 : ℂ) • γ) : ℕ) : ℂ))) /
            algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2)
              (MvPolynomial.dotLinearForm γ) + R)
    (hD_lin : HasLinearFactorDenominators (diffOp S a))
    (hpres : ∀ f ∈ ag2QuasiInvariantSubring ω m,
      HasEntireApplication (diffOp S a) f ∧
      applyEntire (diffOp S a) f ∈ ag2QuasiInvariantSubring ω m)
    {x : Fin 2 → ℂ} (hx : x ∈ (ag2Config ω hω m hm).regularLocus) :
    let Dμ := diffOp S a - algebraMap ℂ (RationalShiftOp 2) (chalykhMu S κ x)
    let q₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
      MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)
    let qM := applyEntire (Dμ ^ (12 * m + 3)) q₀
    HasEntireApplication (diffOp S a) qM ∧
      applyEntire (Dμ ^ (12 * m + 4)) q₀ = 0 ∧
      ∀ z : Fin 2 → ℂ, applyEntire (diffOp S a) qM z = chalykhMu S κ x * qM z := by
  intro Dμ q₀ qM
  obtain ⟨P_M, hM_app, hM_rat, hM_ent, _, hM_deg, _⟩ :=
    chalykh_M_step hω hm hS_neg hκ_neg ha_exp hD_lin hpres x
  have hM_mem_qM : qM ∈ ag2QuasiInvariantSubring ω m := by dsimp only [qM, Dμ, q₀]; rwa [hM_ent]
  have hR_entire : ∀ f ∈ (ag2QuasiInvariantSubring ω m : Set ((Fin 2 → ℂ) → ℂ)),
      AnalyticOnNhd ℂ f Set.univ := fun _ hf ↦ (mem_ag2QuasiInvariantSubring.mp hf).1
  obtain ⟨hDμ_lin, hpres_Dμ⟩ := pres_Dmu m hD_lin hpres x
  have hM1_pow := applyEntire_pow_of_preserves hR_entire hpres_Dμ (12 * m + 4)
    (eval_ag2SeedPoly_mul_exp_mem ω m x)
  obtain ⟨P', hP'_rat, hP'_ent⟩ :=
    exists_mvPolynomial_of_entire_ratExp (hDμ_lin.pow (12 * m + 4)) (ag2SeedPoly ω m) x hM1_pow.1
  have hP'_lt : P'.totalDegree < (ag2Config ω hω m hm).degSum := by
    rw [ag2Config_degSum]; refine totalDegree_lt_of_ratFuncDeg_le (by omega) ?_
    rw [show algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P' =
      applyRatExp Dμ x (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P_M) from by
        rw [← hP'_rat, show 12 * m + 4 = (12 * m + 3) + 1 by omega, pow_succ',
          applyRatExp_mul_op, hM_rat]]
    exact ratFuncDeg_applyRatExp_chalykh_le hω m ha_exp hM_deg x
  have hP'_mem : (fun z ↦ MvPolynomial.eval z P' * Complex.exp (bilinPair z x)) ∈
      ag2QuasiInvariantSubring ω m := by
    have hmem := hM1_pow.2.2; rw [← hM1_pow.2.1] at hmem
    rwa [← (funext hP'_ent : _ = fun z ↦ MvPolynomial.eval z P' * Complex.exp (bilinPair z x))]
  have hP'_zero : P' = 0 := eq_zero_of_isQuasiInvariant_of_totalDegree_lt (ag2Config ω hω m hm) hx
    hP'_lt (mem_quasiInvariantAnalyticSubring.mp (ag2QuasiInvariantSubring_eq ω hω m hm ▸
      hP'_mem)).2
  have hM1_zero : applyEntire (Dμ ^ (12 * m + 4)) q₀ = 0 := by
    ext z; rw [hP'_ent z, hP'_zero, map_zero, zero_mul, Pi.zero_apply]
  obtain ⟨hD_app, _⟩ := hpres qM hM_mem_qM
  refine ⟨hD_app, hM1_zero, fun z ↦ ?_⟩
  have hqM_anal := (mem_ag2QuasiInvariantSubring.mp hM_mem_qM).1
  have hqM_cont := continuous_iff_continuousAt.mpr fun w ↦ (hqM_anal w (mem_univ w)).continuousAt
  have hμ_app := hasEntireApplication_algebraMap (chalykhMu S κ x) hqM_anal
  have hmul_eq := applyEntire_mul (analyticOnNhd_eval_mul_exp (ag2SeedPoly ω m) x) hM_app
    (HasEntireApplication.sub hqM_cont hD_app hμ_app)
  rw [← pow_succ', show (12 * m + 3) + 1 = 12 * m + 4 by omega, hM1_zero,
    applyEntire_sub hqM_cont hD_app hμ_app,
    applyEntire_algebraMap (chalykhMu S κ x) hqM_anal] at hmul_eq
  have hz := congrFun hmul_eq z; simp only [Pi.zero_apply, Pi.sub_apply] at hz
  exact sub_eq_zero.mp hz.symm

end ChalykhIterationMain

/-! ### 5. Specializations to `ag2FirstDualOp` and `ag2SecondDualOp` -/

section DualOperatorSpecializations

private lemma neg_mem_twoG2Shifts {ω : ℂ} {τ : Fin 2 → ℂ} (hτ : τ ∈ twoG2Shifts ω) :
    -τ ∈ twoG2Shifts ω := by
  obtain ⟨u, hu, rfl⟩ := mem_twoG2Shifts.mp hτ
  refine mem_twoG2Shifts.mpr ⟨-u, ?_, smul_neg _ _⟩
  rcases mem_g2Roots.mp hu with hL | hS
  · exact mem_g2Roots.mpr (Or.inl (neg_mem_g2LongRoots_iff.mpr hL))
  · exact mem_g2Roots.mpr (Or.inr (neg_mem_g2ShortRoots_iff.mpr hS))

private lemma neg_mem_twoAG2Shifts {ω : ℂ} {τ : Fin 2 → ℂ} (hτ : τ ∈ twoAG2Shifts ω) :
    -τ ∈ twoAG2Shifts ω := by
  obtain ⟨u, hu, rfl⟩ := mem_twoAG2Shifts.mp hτ
  refine mem_twoAG2Shifts.mpr ⟨-u, ?_, smul_neg _ _⟩; rw [mem_ag2Roots] at hu ⊢
  rcases hu with hp | ⟨v, hv, rfl⟩ <;> [exact Or.inr ⟨u, hp, rfl⟩; exact Or.inl (by rwa [neg_neg])]

/-- Theorem 5.3 $M$-step iteration specialized to `ag2FirstDualOp ω m`. -/
theorem chalykh_M_step_firstDualOp {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (x : Fin 2 → ℂ) :
    ∃ P : MvPolynomial (Fin 2) ℂ,
      HasEntireApplication
        ((ag2FirstDualOp ω m -
          algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x)) ^
          (12 * m + 3))
        (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) ∧
      applyRatExp
        ((ag2FirstDualOp ω m -
          algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x)) ^
          (12 * m + 3)) x
        (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (ag2SeedPoly ω m)) =
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P ∧
      applyEntire
        ((ag2FirstDualOp ω m -
          algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x)) ^
          (12 * m + 3))
        (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) =
        (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∧
      (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∈
        ag2QuasiInvariantSubring ω m ∧
      P.totalDegree ≤ 12 * m + 3 ∧
      P.homogeneousComponent (12 * m + 3) =
        MvPolynomial.C (chalykhC ω m (twoG2Shifts ω) (ag2FirstKappa ω) x) *
          (ag2Config ω hω m hm).topHomogeneous := by
  rw [ag2FirstDualOp_def]
  exact chalykh_M_step hω hm (fun _ hτ ↦ neg_mem_twoG2Shifts hτ)
    (fun τ _ ↦ ag2FirstKappa_neg ω τ) (fun _ hτ ↦ exists_ag2FirstCoeff_expanded hω m hτ)
    (ag2FirstDualOp_def ω m ▸ hasLinearFactorDenominators_ag2FirstDualOp hω m hm)
    (fun _ hf ↦ ⟨ag2FirstDualOp_def ω m ▸ hasEntireApplication_ag2FirstDualOp hω m hm hf,
      ag2FirstDualOp_def ω m ▸ applyEntire_ag2FirstDualOp_mem_ag2QuasiInvariantSubring hω m hm hf⟩)
    x

/-- Theorem 5.3 eigenfunction property specialized to `ag2FirstDualOp ω m` on
`(ag2Config ω hω m hm).regularLocus`. -/
theorem chalykh_eigenfunction_firstDualOp {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 2 → ℂ} (hx : x ∈ (ag2Config ω hω m hm).regularLocus) :
    let μ := chalykhMu (twoG2Shifts ω) (ag2FirstKappa ω) x
    let Dμ := ag2FirstDualOp ω m - algebraMap ℂ (RationalShiftOp 2) μ
    let q₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
      MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)
    let qM := applyEntire (Dμ ^ (12 * m + 3)) q₀
    HasEntireApplication (ag2FirstDualOp ω m) qM ∧
      applyEntire (Dμ ^ (12 * m + 4)) q₀ = 0 ∧
      ∀ z : Fin 2 → ℂ, applyEntire (ag2FirstDualOp ω m) qM z = μ * qM z := by
  rw [ag2FirstDualOp_def]
  exact chalykh_eigenfunction hω hm (fun _ hτ ↦ neg_mem_twoG2Shifts hτ)
    (fun τ _ ↦ ag2FirstKappa_neg ω τ) (fun _ hτ ↦ exists_ag2FirstCoeff_expanded hω m hτ)
    (ag2FirstDualOp_def ω m ▸ hasLinearFactorDenominators_ag2FirstDualOp hω m hm)
    (fun _ hf ↦ ⟨ag2FirstDualOp_def ω m ▸ hasEntireApplication_ag2FirstDualOp hω m hm hf,
      ag2FirstDualOp_def ω m ▸ applyEntire_ag2FirstDualOp_mem_ag2QuasiInvariantSubring hω m hm hf⟩)
    hx

/-- Theorem 6.3 $M$-step iteration specialized to `ag2SecondDualOp ω m`. -/
theorem chalykh_M_step_secondDualOp {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (x : Fin 2 → ℂ) :
    ∃ P : MvPolynomial (Fin 2) ℂ,
      HasEntireApplication
        ((ag2SecondDualOp ω m -
          algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x)) ^
          (12 * m + 3))
        (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) ∧
      applyRatExp
        ((ag2SecondDualOp ω m -
          algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x)) ^
          (12 * m + 3)) x
        (algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) (ag2SeedPoly ω m)) =
        algebraMap (MvPolynomial (Fin 2) ℂ) (RatFuncn 2) P ∧
      applyEntire
        ((ag2SecondDualOp ω m -
          algebraMap ℂ (RationalShiftOp 2) (chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x)) ^
          (12 * m + 3))
        (fun z ↦ MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)) =
        (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∧
      (fun z ↦ MvPolynomial.eval z P * Complex.exp (bilinPair z x)) ∈
        ag2QuasiInvariantSubring ω m ∧
      P.totalDegree ≤ 12 * m + 3 ∧
      P.homogeneousComponent (12 * m + 3) =
        MvPolynomial.C (chalykhC ω m (twoAG2Shifts ω) (ag2SecondLambda ω m) x) *
          (ag2Config ω hω m hm).topHomogeneous := by
  rw [ag2SecondDualOp_def]
  exact chalykh_M_step hω hm (fun _ hτ ↦ neg_mem_twoAG2Shifts hτ)
    (fun τ _ ↦ ag2SecondLambda_neg ω m τ) (fun _ hτ ↦ exists_ag2SecondCoeff_expanded hω m hτ)
    (ag2SecondDualOp_def ω m ▸ hasLinearFactorDenominators_ag2SecondDualOp hω m hm)
    (fun _ hf ↦ ⟨ag2SecondDualOp_def ω m ▸ hasEntireApplication_ag2SecondDualOp hω m hm hf,
      ag2SecondDualOp_def ω m ▸
        applyEntire_ag2SecondDualOp_mem_ag2QuasiInvariantSubring hω m hm hf⟩)
    x

/-- Theorem 6.3 eigenfunction property specialized to `ag2SecondDualOp ω m` on
`(ag2Config ω hω m hm).regularLocus`. -/
theorem chalykh_eigenfunction_secondDualOp {ω : ℂ} (hω : ω ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    {x : Fin 2 → ℂ} (hx : x ∈ (ag2Config ω hω m hm).regularLocus) :
    let μ := chalykhMu (twoAG2Shifts ω) (ag2SecondLambda ω m) x
    let Dμ := ag2SecondDualOp ω m - algebraMap ℂ (RationalShiftOp 2) μ
    let q₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
      MvPolynomial.eval z (ag2SeedPoly ω m) * Complex.exp (bilinPair z x)
    let qM := applyEntire (Dμ ^ (12 * m + 3)) q₀
    HasEntireApplication (ag2SecondDualOp ω m) qM ∧
      applyEntire (Dμ ^ (12 * m + 4)) q₀ = 0 ∧
      ∀ z : Fin 2 → ℂ, applyEntire (ag2SecondDualOp ω m) qM z = μ * qM z := by
  rw [ag2SecondDualOp_def]
  exact chalykh_eigenfunction hω hm (fun _ hτ ↦ neg_mem_twoAG2Shifts hτ)
    (fun τ _ ↦ ag2SecondLambda_neg ω m τ) (fun _ hτ ↦ exists_ag2SecondCoeff_expanded hω m hτ)
    (ag2SecondDualOp_def ω m ▸ hasLinearFactorDenominators_ag2SecondDualOp hω m hm)
    (fun _ hf ↦ ⟨ag2SecondDualOp_def ω m ▸ hasEntireApplication_ag2SecondDualOp hω m hm hf,
      ag2SecondDualOp_def ω m ▸
        applyEntire_ag2SecondDualOp_mem_ag2QuasiInvariantSubring hω m hm hf⟩)
    hx

end DualOperatorSpecializations

end Papers.arxiv_2204_03677
