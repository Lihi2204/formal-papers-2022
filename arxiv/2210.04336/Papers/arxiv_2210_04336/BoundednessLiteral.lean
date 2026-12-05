module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04336.Boundedness

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Exact Literal Form of Theorem 2.5 (`j ∈ Q = {0, 1, 2, m, m + 1, m + 2}`)

This module proves the exact literal statement of Theorem 2.5 (`\label{th10}`, `main.tex:211-223`),
in which condition `(ii)` quantifies over $j \in \mathfrak{Q} = \{0, 1, 2, m, m + 1, m + 2\}$ for
both the test functions $f_{j,a}$ and the coefficients $I_j(z)$ (complementing `theorem_2_5_Icc`
in `Boundedness.lean`, which uses $j \in \{1, \dots, 6\}$).

The invertibility of the non-contiguous Pochhammer matrix $[(j)_k]_{j, k \in \mathfrak{Q}
\setminus \{0\}}$ is established unconditionally via strict positive definiteness of the factorial
moment matrix $[(j + k - 1)!] = \left[\int_0^\infty e^{-x} x^{j+k-1}\,dx\right]$.
-/

public section

namespace Papers.arxiv_2210_04336

open Complex Metric Set Filter Topology
open scoped Matrix

noncomputable section

private lemma integrableOn_exp_neg_mul_pow (n : ℕ) :
    MeasureTheory.IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ n) (Ioi (0 : ℝ)) := by
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast]

private lemma setIntegral_exp_neg_mul_pow (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ n = (n.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial n] at h
  rw [h]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  rw [add_sub_cancel_right, Real.rpow_natCast]

private lemma factorial_mul_ascPochhammer {j : ℕ} (hj : 0 < j) (k : ℕ) :
    ((j - 1).factorial : ℂ) * ascPochhammer j k = ((j + k - 1).factorial : ℂ) := by
  induction k with
  | zero =>
    simp [ascPochhammer_zero]
  | succ n ih =>
    rw [ascPochhammer_succ, ← mul_assoc, ih]
    have hsub : j + (n + 1) - 1 = (j + n - 1) + 1 := by omega
    rw [hsub, Nat.factorial_succ]
    have hadd : (j + n - 1) + 1 = j + n := by omega
    rw [hadd]
    push_cast
    ring

private lemma exists_interp_on_pos_finset (S' : Finset ℕ) (hS' : ∀ j ∈ S', 0 < j) (i : ℕ) :
    ∃ c : ℕ → ℂ, ∀ k ∈ S',
      ∑ j ∈ S', c j * ascPochhammer j k = if i = k then (1 : ℂ) else 0 := by
  classical
  let M : Matrix S' S' ℝ := fun j k ↦ ((j.1 + k.1 - 1).factorial : ℝ)
  have hM_inj : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hMv : M.mulVec v = 0 := hv
    have hquad : ∑ j : S', ∑ k : S', v j * (M j k * v k) = 0 := by
      have h0 : ∑ j : S', v j * M.mulVec v j = 0 := by simp [hMv]
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    let f : ℝ → ℝ := fun x ↦
      Real.exp (-x) * x * (∑ j : S', v j * x ^ (j.1 - 1)) ^ 2
    have hf_eq : ∀ x : ℝ,
        f x = ∑ j : S', ∑ k : S', (v j * v k) * (Real.exp (-x) * x ^ (j.1 + k.1 - 1)) := by
      intro x
      dsimp only [f]
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hj : 0 < j.1 := hS' j.1 j.2
      have hk : 0 < k.1 := hS' k.1 k.2
      have hexp : (j.1 - 1) + (k.1 - 1) + 1 = j.1 + k.1 - 1 := by omega
      have hxpow : x * (x ^ (j.1 - 1) * x ^ (k.1 - 1)) = x ^ (j.1 + k.1 - 1) := by
        rw [← pow_add, ← pow_succ', hexp]
      calc
        Real.exp (-x) * x * (v j * x ^ (j.1 - 1) * (v k * x ^ (k.1 - 1)))
            = (v j * v k) * (Real.exp (-x) * (x * (x ^ (j.1 - 1) * x ^ (k.1 - 1)))) := by ring
        _ = (v j * v k) * (Real.exp (-x) * x ^ (j.1 + k.1 - 1)) := by rw [hxpow]
    have hsum_intOn : ∀ (u : Finset S') (F : S' → ℝ → ℝ),
        (∀ a ∈ u, MeasureTheory.IntegrableOn (F a) (Ioi (0 : ℝ))) →
        MeasureTheory.IntegrableOn (fun x ↦ ∑ a ∈ u, F a x) (Ioi (0 : ℝ)) := by
      intro u F hF
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        exact (hF a (Finset.mem_insert_self a t)).add
          (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))
    have hsum_int : ∀ (u : Finset S') (F : S' → ℝ → ℝ),
        (∀ a ∈ u, MeasureTheory.IntegrableOn (F a) (Ioi (0 : ℝ))) →
        ∫ x in Ioi (0 : ℝ), ∑ a ∈ u, F a x = ∑ a ∈ u, ∫ x in Ioi (0 : ℝ), F a x := by
      intro u F hF
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a t hat ih =>
        simp_rw [Finset.sum_insert hat]
        have hFt := hsum_intOn t F fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)
        rw [MeasureTheory.integral_add (hF a (Finset.mem_insert_self a t)) hFt,
          ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)]
    have hint_term : ∀ j k : S', MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ (v j * v k) * (Real.exp (-x) * x ^ (j.1 + k.1 - 1))) (Ioi (0 : ℝ)) :=
      fun j k ↦ (integrableOn_exp_neg_mul_pow (j.1 + k.1 - 1)).const_mul (v j * v k)
    have hint_inner : ∀ j : S', MeasureTheory.IntegrableOn
        (fun x : ℝ ↦ ∑ k : S', (v j * v k) * (Real.exp (-x) * x ^ (j.1 + k.1 - 1)))
        (Ioi (0 : ℝ)) := fun j ↦ hsum_intOn Finset.univ _ fun k _ ↦ hint_term j k
    have hf_int : MeasureTheory.IntegrableOn f (Ioi (0 : ℝ)) :=
      (hsum_intOn Finset.univ _ fun j _ ↦ hint_inner j).congr_fun
        (fun x _ ↦ (hf_eq x).symm) measurableSet_Ioi
    have hf_integral : ∫ x in Ioi (0 : ℝ), f x = 0 := by
      calc
        ∫ x in Ioi (0 : ℝ), f x
            = ∫ x in Ioi (0 : ℝ), ∑ j : S', ∑ k : S',
                (v j * v k) * (Real.exp (-x) * x ^ (j.1 + k.1 - 1)) :=
              MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ hf_eq x
        _ = ∑ j : S', ∫ x in Ioi (0 : ℝ), ∑ k : S',
              (v j * v k) * (Real.exp (-x) * x ^ (j.1 + k.1 - 1)) :=
            hsum_int Finset.univ _ fun j _ ↦ hint_inner j
        _ = ∑ j : S', ∑ k : S',
              ∫ x in Ioi (0 : ℝ), (v j * v k) * (Real.exp (-x) * x ^ (j.1 + k.1 - 1)) :=
            Finset.sum_congr rfl fun j _ ↦ hsum_int Finset.univ _ fun k _ ↦ hint_term j k
        _ = ∑ j : S', ∑ k : S', v j * (M j k * v k) := by
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [MeasureTheory.integral_const_mul, setIntegral_exp_neg_mul_pow]
            dsimp only [M]; ring
        _ = 0 := hquad
    have hf_cont : ContinuousOn f (Ioi (0 : ℝ)) := by
      refine ((Real.continuous_exp.comp continuous_neg).mul continuous_id).continuousOn.mul ?_
      have hpoly_cont : Continuous fun x : ℝ ↦ ∑ j : S', v j * x ^ (j.1 - 1) := by
        induction (Finset.univ : Finset S') using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert j t hjt ih =>
          simp_rw [Finset.sum_insert hjt]
          exact (continuous_const.mul (continuous_pow (j.1 - 1))).add ih
      exact hpoly_cont.continuousOn.pow 2
    have hf_nonneg : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ f x := fun x hx ↦
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (le_of_lt hx)) (sq_nonneg _)
    have hf_zero : ∀ x ∈ Ioi (0 : ℝ), f x = 0 := by
      have hae : f =ᵐ[MeasureTheory.volume.restrict (Ioi (0 : ℝ))] 0 :=
        (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
          (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioi hf_nonneg) hf_int).mp
          hf_integral
      intro x hx
      by_contra hne
      have hpos : 0 < f x := lt_of_le_of_ne (hf_nonneg x hx) (Ne.symm hne)
      have hopen : IsOpen {y : ℝ | y ∈ Ioi (0 : ℝ) ∧ 0 < f y} :=
        hf_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
      have hvol_pos : 0 < MeasureTheory.volume {y : ℝ | y ∈ Ioi (0 : ℝ) ∧ 0 < f y} :=
        hopen.measure_pos MeasureTheory.volume ⟨x, ⟨hx, hpos⟩⟩
      have hsub : {y : ℝ | y ∈ Ioi (0 : ℝ) ∧ 0 < f y} ⊆
          {y : ℝ | y ∈ Ioi (0 : ℝ) ∧ f y ≠ 0} := fun y hy ↦ ⟨hy.1, hy.2.ne'⟩
      have hvol_zero : MeasureTheory.volume {y : ℝ | y ∈ Ioi (0 : ℝ) ∧ f y ≠ 0} = 0 := by
        have h1 : MeasureTheory.volume.restrict (Ioi (0 : ℝ)) {y : ℝ | f y ≠ 0} = 0 := by
          rw [Filter.EventuallyEq, MeasureTheory.ae_iff] at hae
          exact hae
        have heq_set : {y : ℝ | y ∈ Ioi (0 : ℝ) ∧ f y ≠ 0} =
            {y : ℝ | f y ≠ 0} ∩ Ioi (0 : ℝ) := by
          ext y; simp [and_comm]
        rw [heq_set, ← MeasureTheory.Measure.restrict_apply₀' measurableSet_Ioi.nullMeasurableSet]
        exact h1
      have hle := MeasureTheory.measure_mono (μ := MeasureTheory.volume) hsub
      rw [hvol_zero, nonpos_iff_eq_zero] at hle
      exact hvol_pos.ne' hle
    let P : Polynomial ℝ := ∑ j : S', Polynomial.C (v j) * Polynomial.X ^ (j.1 - 1)
    have hP_eval : ∀ x : ℝ, 0 < x → P.eval x = 0 := fun x hx ↦ by
      have hfx := hf_zero x hx
      dsimp only [f] at hfx
      have hpos : Real.exp (-x) * x ≠ 0 := mul_ne_zero (Real.exp_pos _).ne' hx.ne'
      have hsq : (∑ j : S', v j * x ^ (j.1 - 1)) ^ 2 = 0 := (mul_eq_zero.mp hfx).resolve_left hpos
      have hsum : ∑ j : S', v j * x ^ (j.1 - 1) = 0 := sq_eq_zero_iff.mp hsq
      have heval : P.eval x = ∑ j : S', v j * x ^ (j.1 - 1) := by
        have hm := map_sum (Polynomial.evalRingHom x)
          (fun j : S' ↦ Polynomial.C (v j) * Polynomial.X ^ (j.1 - 1)) Finset.univ
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X] at hm
        exact hm
      rw [heval, hsum]
    have hP_zero : P = 0 := by
      by_contra hne
      have hinf : (Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
      have hsub : Ioi (0 : ℝ) ⊆ (P.roots.toFinset : Set ℝ) := fun x hx ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne]
        exact hP_eval x hx
      exact hinf ((P.roots.toFinset.finite_toSet).subset hsub)
    funext j
    have hcoeff : P.coeff (j.1 - 1) = v j := by
      have hsum_c : P.coeff (j.1 - 1) =
          ∑ k : S', (Polynomial.C (v k) * Polynomial.X ^ (k.1 - 1)).coeff (j.1 - 1) := by
        simpa only [P, Polynomial.lcoeff_apply] using
          map_sum (Polynomial.lcoeff ℝ (j.1 - 1))
            (fun k : S' ↦ Polynomial.C (v k) * Polynomial.X ^ (k.1 - 1)) Finset.univ
      rw [hsum_c, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : j.1 - 1 ≠ k.1 - 1 := by
          intro h
          have hj : 0 < j.1 := hS' j.1 j.2
          have hk : 0 < k.1 := hS' k.1 k.2
          exact hkj (Subtype.ext (by omega))
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right hne, mul_zero]
      · intro hj; exact (hj (Finset.mem_univ j)).elim
    rw [← hcoeff, hP_zero, Polynomial.coeff_zero]
    rfl
  have hM_det : M.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : M.mulVec v = M.mulVec 0 := by rw [hv0, Matrix.mulVec_zero]
    exact hv_ne (hM_inj h1)
  let A : Matrix S' S' ℂ := fun j k ↦ ascPochhammer j.1 k.1
  let D : Matrix S' S' ℂ := Matrix.diagonal fun j : S' ↦ ((j.1 - 1).factorial : ℂ)
  have hDA : D * A = M.map (algebraMap ℝ ℂ) := by
    ext j k
    rw [Matrix.diagonal_mul, Matrix.map_apply]
    change ((j.1 - 1).factorial : ℂ) * ascPochhammer j.1 k.1 =
      (((j.1 + k.1 - 1).factorial : ℝ) : ℂ)
    rw [factorial_mul_ascPochhammer (hS' j.1 j.2) k.1]
    simp
  have hA_det : A.det ≠ 0 := by
    have hdet : (D * A).det = (M.map (algebraMap ℝ ℂ)).det := congrArg Matrix.det hDA
    rw [Matrix.det_mul] at hdet
    have hmap : (M.map (algebraMap ℝ ℂ)).det = (M.det : ℂ) := by
      simpa using (RingHom.map_det (algebraMap ℝ ℂ) M).symm
    rw [hmap] at hdet
    intro hA0
    rw [hA0, mul_zero] at hdet
    exact (Complex.ofReal_ne_zero.mpr hM_det) hdet.symm
  let w : S' → ℂ := fun k ↦ if i = k.1 then (1 : ℂ) else 0
  let u : S' → ℂ := (Aᵀ)⁻¹.mulVec w
  have hu_eq : Aᵀ.mulVec u = w := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv]
    · simp
    · rw [Matrix.det_transpose]
      exact isUnit_iff_ne_zero.mpr hA_det
  refine ⟨fun j ↦ if hj : j ∈ S' then u ⟨j, hj⟩ else 0, fun k hk ↦ ?_⟩
  have hk_eq := congrFun hu_eq ⟨k, hk⟩
  dsimp only [w, A, Matrix.mulVec, dotProduct] at hk_eq
  rw [← hk_eq, ← Finset.sum_coe_sort S']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [j.2, ↓reduceDIte]
  exact mul_comm _ _

private lemma iteratedDeriv_sum_smul_testFun (S : Finset ℕ) (d : ℕ → ℂ) (k : ℕ) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k ((∑ j ∈ S, d j • testFun j a : MinimalMoebiusSpace) : ℂ → ℂ) a =
      ∑ j ∈ S, d j * iteratedDeriv k (testFun j a) a := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change iteratedDeriv k (0 : ℂ → ℂ) a = 0
    exact iteratedDeriv_const_zero
  | @insert j t hjt ih =>
    rw [Finset.sum_insert hjt, Finset.sum_insert hjt]
    have h1 : ContDiffAt ℂ k ((d j • testFun j a : MinimalMoebiusSpace) : ℂ → ℂ) a :=
      ((d j • testFun j a : MinimalMoebiusSpace).analyticOnNhd a ha).contDiffAt
    have h2 : ContDiffAt ℂ k ((∑ r ∈ t, d r • testFun r a : MinimalMoebiusSpace) : ℂ → ℂ) a :=
      ((∑ r ∈ t, d r • testFun r a : MinimalMoebiusSpace).analyticOnNhd a ha).contDiffAt
    have hadd : iteratedDeriv k
        ((d j • testFun j a + ∑ r ∈ t, d r • testFun r a : MinimalMoebiusSpace) : ℂ → ℂ) a =
        iteratedDeriv k ((d j • testFun j a : MinimalMoebiusSpace) : ℂ → ℂ) a +
          iteratedDeriv k ((∑ r ∈ t, d r • testFun r a : MinimalMoebiusSpace) : ℂ → ℂ) a :=
      iteratedDeriv_add h1 h2
    have hsmul : iteratedDeriv k ((d j • testFun j a : MinimalMoebiusSpace) : ℂ → ℂ) a =
        d j * iteratedDeriv k (testFun j a) a := by
      change iteratedDeriv k (fun w : ℂ ↦ d j • (testFun j a : ℂ → ℂ) w) a = _
      exact iteratedDeriv_const_smul (((testFun j a).analyticOnNhd a ha).contDiffAt) (d j)
    rw [hadd, hsmul, ih]

/-- **Theorem 2.5 (Exact Literal Form, `j ∈ Q`)** (`\label{th10}`, `main.tex:211-223`):
Let $\alpha \in \mathbb{R}$ (in particular $\alpha > 0$), $u, v, \varphi \in H(\mathbb{D})$,
$\varphi : \mathbb{D} \to \mathbb{D}$, and $m > 2$. The following conditions are equivalent:
- `(i)` $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ is bounded;
- `(ii)` for each $j \in \mathfrak{Q} = \{0, 1, 2, m, m + 1, m + 2\}$,
  $\sup_{a \in \mathbb{D}} \|T^m_{u,v,\varphi} f_{j,a}\|_{\mathcal{Z}_\alpha} < \infty$
  and $\sup_{z \in \mathbb{D}} (1 - |z|^2)^\alpha |I_j(z)| < \infty$;
- `(iii)` for each $k \in \mathfrak{Q} = \{0, 1, 2, m, m + 1, m + 2\}$,
  $\sup_{z \in \mathbb{D}} \frac{(1 - |z|^2)^\alpha |I_k(z)|}{(1 - |\varphi(z)|^2)^k} < \infty$. -/
theorem theorem_2_5 {α : ℝ} {m : ℕ} (hm : 2 < m) {u v φ : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    (IsBoundedGenStevicSharma α m u v φ ↔
      (∀ j ∈ indexSetQ m,
        ((∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun m u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a)) ≤ B) ∧
        (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ j z‖ ≤ M))) ∧
    ((∀ j ∈ indexSetQ m,
        ((∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun m u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a)) ≤ B) ∧
        (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ j z‖ ≤ M)) ↔
      (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M)) := by
  classical
  have hderiv2 : ∀ (f : MinimalMoebiusSpace) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
        ∑ k ∈ indexSetQ m, coeffI m u v φ k z * iteratedDeriv k f (φ z) :=
    fun f {_} hz ↦
      iteratedDeriv_two_genStevicSharmaFun_eq_sum_indexSetQ hm hu hv hφ hφ_maps
        f.differentiableOn hz
  have hi_imp_ii : IsBoundedGenStevicSharma α m u v φ →
      ∀ j ∈ indexSetQ m,
        ((∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun m u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a)) ≤ B) ∧
        (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ j z‖ ≤ M) := by
    intro hT j hj
    exact ⟨⟨fun a _ ↦ satisfiesZygmundBound_genStevicSharmaFun hT (testFun j a),
        bddAbove_zygmundNorm_testFun_of_isBoundedGenStevicSharma m hT j⟩,
      coeff_unweighted_bound_of_isBoundedGenStevicSharma m hφ_maps
        (indexSetQ m) (coeffI m u v φ) hderiv2 hT j hj⟩
  have hii_imp_iii :
      (∀ j ∈ indexSetQ m,
        ((∀ a ∈ ball (0 : ℂ) 1,
            SatisfiesZygmundBound α (genStevicSharmaFun m u v φ (testFun j a))) ∧
          ∃ B : ℝ, ∀ a ∈ ball (0 : ℂ) 1,
            zygmundNorm α (genStevicSharmaFun m u v φ (testFun j a)) ≤ B) ∧
        (∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ j z‖ ≤ M)) →
      (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) := by
    intro hii i hi
    rcases (hii i hi).2 with ⟨A, hA⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · refine ⟨A, fun z hz ↦ ?_⟩
      simpa using hA z hz
    · let S' : Finset ℕ := (indexSetQ m).erase 0
      have hS'_pos : ∀ j ∈ S', 0 < j := fun j hj ↦
        Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hj)
      obtain ⟨c, hc⟩ := exists_interp_on_pos_finset S' hS'_pos i
      let d : ℕ → ℂ := fun j ↦ if j = 0 then - ∑ r ∈ S', c r else c j
      let g : ℂ → MinimalMoebiusSpace := fun a ↦ ∑ j ∈ indexSetQ m, d j • testFun j a
      have hg_deriv : ∀ {a : ℂ}, a ∈ ball (0 : ℂ) 1 → ∀ k ∈ indexSetQ m,
          iteratedDeriv k (g a) a =
            (if i = k then (1 : ℂ) else 0) * star a ^ k / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k := by
        intro a ha k hk
        rw [iteratedDeriv_sum_smul_testFun (indexSetQ m) d k ha]
        have h0mem : (0 : ℕ) ∈ indexSetQ m := by simp
        rw [← Finset.add_sum_erase _ _ h0mem]
        change d 0 * iteratedDeriv k (testFun 0 a) a +
          ∑ j ∈ S', d j * iteratedDeriv k (testFun j a) a = _
        have hd_S' : ∑ j ∈ S', d j * iteratedDeriv k (testFun j a) a =
            ∑ j ∈ S', c j * iteratedDeriv k (testFun j a) a := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
          simp [d, hj0]
        rw [hd_S']
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [ite_eq_right hi0]
          simp only [iteratedDeriv_zero, testFun_apply_of_mem _ ha ha, zero_mul, zero_div]
          have hself : ∀ j : ℕ, (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 - star a * a)) ^ j = 1 := by
            intro j
            have h1 : 1 - star a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_sub, Complex.ofReal_one,
                Complex.ofReal_pow]
            have hne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
              rw [Complex.ofReal_ne_zero]
              nlinarith [mem_ball_zero_iff.mp ha, norm_nonneg a]
            rw [h1, div_self hne, one_pow]
          simp_rw [hself, mul_one]
          simp [d]
        · have ht0_eq : (testFun 0 a : ℂ → ℂ) =ᶠ[𝓝 a] fun _ : ℂ ↦ (1 : ℂ) := by
            filter_upwards [isOpen_ball.mem_nhds ha] with w hw
            rw [testFun_apply_of_mem 0 ha hw, pow_zero]
          have ht0_d : iteratedDeriv k (testFun 0 a) a = 0 := by
            rw [ht0_eq.iteratedDeriv_eq k]
            cases k with
            | zero => exact (hk0 rfl).elim
            | succ n =>
              rw [iteratedDeriv_succ']
              simp [deriv_const']
          rw [ht0_d, mul_zero, zero_add]
          have hsum_eq : ∑ j ∈ S', c j * iteratedDeriv k (testFun j a) a =
              (∑ j ∈ S', c j * ascPochhammer j k) * star a ^ k /
                ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ k := by
            simp_rw [iteratedDeriv_testFun_self _ k ha, Finset.sum_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hsum_eq, hc k (Finset.mem_erase.mpr ⟨hk0, hk⟩)]
      have hB_all : ∀ j : ℕ, ∃ B : ℝ, j ∈ indexSetQ m →
          ∀ a ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
            (1 - ‖z‖ ^ 2) ^ α *
              ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun j a)) z‖ ≤ B := fun j ↦
        if hj : j ∈ indexSetQ m then
          let ⟨B, hB⟩ := (hii j hj).1.2
          ⟨B, fun _ a ha z hz ↦
            weighted_iteratedDeriv_two_le_of_zygmundNorm_le ((hii j hj).1.1 a ha) (hB a ha) hz⟩
        else ⟨0, fun h ↦ (hj h).elim⟩
      choose B hB using hB_all
      let Bsum : ℝ := ∑ j ∈ indexSetQ m, ‖d j‖ * max (B j) 0
      let Klarge : ℝ := (3 : ℝ) ^ i * Bsum
      let Ksmall : ℝ := (9 / 8 : ℝ) ^ i * max A 0
      refine ⟨max Klarge Ksmall, fun z hz ↦ ?_⟩
      have h1z_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
      have h1φ_pos : 0 < 1 - ‖φ z‖ ^ 2 := by
        nlinarith [mem_ball_zero_iff.mp hφz, norm_nonneg (φ z)]
      by_cases hφ_gt : (1 / 3 : ℝ) < ‖φ z‖
      · refine le_trans ?_ (le_max_left Klarge Ksmall)
        have hderiv_g : iteratedDeriv 2 (genStevicSharmaFun m u v φ (g (φ z))) z =
            coeffI m u v φ i z * (star (φ z) ^ i / ((1 - ‖φ z‖ ^ 2 : ℝ) : ℂ) ^ i) := by
          rw [hderiv2 (g (φ z)) hz, Finset.sum_eq_single i]
          · rw [hg_deriv hφz i hi, ite_eq_left rfl, one_mul]
          · intro k hk hki
            rw [hg_deriv hφz k hk, ite_eq_right (Ne.symm hki), zero_mul, zero_div, mul_zero]
          · intro hni; exact (hni hi).elim
        have hnorm_lhs : (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ * ‖φ z‖ ^ i /
            (1 - ‖φ z‖ ^ 2) ^ i =
            (1 - ‖z‖ ^ 2) ^ α *
              ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ (g (φ z))) z‖ := by
          rw [hderiv_g, norm_mul, norm_div, norm_pow, norm_star, norm_pow,
            Complex.norm_of_nonneg h1φ_pos.le]
          ring
        have hupper : (1 - ‖z‖ ^ 2) ^ α *
            ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ (g (φ z))) z‖ ≤ Bsum := by
          dsimp only [g]
          rw [iteratedDeriv_two_genStevicSharmaFun_sum m hu hv hφ hφ_maps (indexSetQ m) d
            (fun j ↦ testFun j (φ z)) hz]
          calc
            (1 - ‖z‖ ^ 2) ^ α *
                ‖∑ j ∈ indexSetQ m,
                  d j * iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun j (φ z))) z‖
                ≤ (1 - ‖z‖ ^ 2) ^ α *
                    ∑ j ∈ indexSetQ m,
                      ‖d j * iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun j (φ z))) z‖ :=
                  mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg h1z_pos.le α)
            _ = ∑ j ∈ indexSetQ m, ‖d j‖ *
                  ((1 - ‖z‖ ^ 2) ^ α *
                    ‖iteratedDeriv 2 (genStevicSharmaFun m u v φ (testFun j (φ z))) z‖) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [norm_mul]; ring
            _ ≤ Bsum := Finset.sum_le_sum fun j hj ↦
                  mul_le_mul_of_nonneg_left
                    ((hB j hj (φ z) hφz z hz).trans (le_max_left (B j) 0)) (norm_nonneg (d j))
        have hpow_ge : (1 / 3 : ℝ) ^ i ≤ ‖φ z‖ ^ i :=
          pow_le_pow_left₀ (by positivity) hφ_gt.le i
        have hquot_nonneg : 0 ≤ (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ / (1 - ‖φ z‖ ^ 2) ^ i :=
          div_nonneg (mul_nonneg (Real.rpow_nonneg h1z_pos.le α) (norm_nonneg _))
            (pow_nonneg h1φ_pos.le i)
        have hstep : (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ / (1 - ‖φ z‖ ^ 2) ^ i *
            (1 / 3 : ℝ) ^ i ≤ Bsum := by
          calc
            (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * (1 / 3 : ℝ) ^ i
                ≤ (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * ‖φ z‖ ^ i :=
                  mul_le_mul_of_nonneg_left hpow_ge hquot_nonneg
            _ = (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ * ‖φ z‖ ^ i / (1 - ‖φ z‖ ^ 2) ^ i := by
                  ring
            _ ≤ Bsum := hnorm_lhs ▸ hupper
        have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ i)
        have h3inv : (3 : ℝ) ^ i * (1 / 3 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
        have hcancel : (3 : ℝ) ^ i *
            ((1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ / (1 - ‖φ z‖ ^ 2) ^ i * (1 / 3 : ℝ) ^ i) =
            (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ / (1 - ‖φ z‖ ^ 2) ^ i := by
          calc
            (3 : ℝ) ^ i *
                ((1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ / (1 - ‖φ z‖ ^ 2) ^ i *
                  (1 / 3 : ℝ) ^ i)
                = ((1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ / (1 - ‖φ z‖ ^ 2) ^ i) *
                    ((3 : ℝ) ^ i * (1 / 3 : ℝ) ^ i) := by ring
            _ = (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ / (1 - ‖φ z‖ ^ 2) ^ i := by
                  rw [h3inv, mul_one]
        rwa [hcancel] at hmul
      · refine le_trans ?_ (le_max_right Klarge Ksmall)
        have hφ_le : ‖φ z‖ ≤ 1 / 3 := not_lt.mp hφ_gt
        have h1φ_ge : (8 / 9 : ℝ) ≤ 1 - ‖φ z‖ ^ 2 := by nlinarith [norm_nonneg (φ z), hφ_le]
        have hpow_ge : (8 / 9 : ℝ) ^ i ≤ (1 - ‖φ z‖ ^ 2) ^ i :=
          pow_le_pow_left₀ (by positivity) h1φ_ge i
        have hinv_le : ((1 - ‖φ z‖ ^ 2) ^ i)⁻¹ ≤ (9 / 8 : ℝ) ^ i := by
          have h89 : ((8 / 9 : ℝ) ^ i)⁻¹ = (9 / 8 : ℝ) ^ i := by rw [← inv_pow]; norm_num
          rw [← h89]
          exact inv_anti₀ (by positivity) hpow_ge
        rw [div_eq_mul_inv]
        calc
          (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ i z‖ * ((1 - ‖φ z‖ ^ 2) ^ i)⁻¹
              ≤ max A 0 * (9 / 8 : ℝ) ^ i :=
                mul_le_mul ((hA z hz).trans (le_max_left A 0)) hinv_le (by positivity)
                  (le_max_right A 0)
          _ = Ksmall := by dsimp only [Ksmall]; ring
  have hiii_imp_i :
      (∀ k ∈ indexSetQ m, ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1,
        (1 - ‖z‖ ^ 2) ^ α * ‖coeffI m u v φ k z‖ / (1 - ‖φ z‖ ^ 2) ^ k ≤ M) →
      IsBoundedGenStevicSharma α m u v φ :=
    isBoundedGenStevicSharma_of_coeff_bound m hu hv hφ hφ_maps
      (indexSetQ m) (coeffI m u v φ) hderiv2
  exact ⟨⟨hi_imp_ii, fun h ↦ hiii_imp_i (hii_imp_iii h)⟩,
    ⟨hii_imp_iii, fun h ↦ hi_imp_ii (hiii_imp_i h)⟩⟩

end

end Papers.arxiv_2210_04336
