module

/- Source paper attribution (adapted work):
   Adapted from: Pelin G. Geredeli, Carson Givens, and Ahmed Zytoon, "Numerical Approximations
   for the Null Controllers of Structurally Damped Plate Dynamics", arXiv:2209.08486 (v1),
   https://arxiv.org/abs/2209.08486.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2209_08486.DampedPlateMatrix

import PaperLib.Optimization.Control.Controllability.ContinuousGramian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Continuous Structurally Damped Plate Semigroup and Spectral Domain

This module formalizes Section 1 (`lines 163–246`) and Section 7 (`lines 1687–1845`) of
`main.tex` (`arXiv:2209.08486v1`) for the homogeneous structurally
damped elastic plate semigroup on `WithLp 2 (H × H)` in a real separable Hilbert space `H`
equipped with a `HilbertBasis ℕ ℝ H` and positive eigenvalue sequence `0 < λ₀ ≤ λₖ`:

1. **Modal structurally damped plate semigroup on `WithLp 2 (H × H)`**: `plateSemigroup`, its
   exact Fourier coordinate actions `plateSemigroup_repr_fst` and `plateSemigroup_repr_snd`, the
   semigroup identities `plateSemigroup_zero` and `plateSemigroup_add`, forward contraction
   `norm_plateSemigroup_le_one`, uniform exponential decay `norm_plateSemigroup_le_exp_decay`, and
   strong continuity `continuous_plateSemigroup_apply`.
2. **Section 7 series expansions and overdamped (`ρ > 2`) closed form**:
   `hasSum_plateSemigroup_fst`, `hasSum_plateSemigroup_snd`,
   `plateSemigroup_overdamped_repr_fst`, and `plateSemigroup_overdamped_repr_snd`.
3. **Spectral domain `D(A)` and first-order / second-order ODE equivalence**: `spectralDomain`,
   `mem_spectralDomain_iff`, `spectralLaplacian`, `spectralLaplacian_def`,
   `repr_spectralLaplacian`, `spectralLaplacianInv`, `repr_spectralLaplacianInv`,
   `spectralLaplacianInv_mem_spectralDomain`, `spectralLaplacian_spectralLaplacianInv`,
   `spectralLaplacianInv_spectralLaplacian`, `norm_spectralLaplacianInv_le`,
   `firstOrder_secondOrder_mode_equiv`, and `plateSemigroup_secondOrder_mode_ode`.

## Main declarations

- `Papers.arxiv_2209_08486.plateSemigroup`, `plateSemigroup_repr_fst`,
  `plateSemigroup_repr_snd`, `plateSemigroup_zero`, `plateSemigroup_add`,
  `norm_plateSemigroup_le_one`, `norm_plateSemigroup_le_exp_decay`,
  `continuous_plateSemigroup_apply`.
- `Papers.arxiv_2209_08486.hasSum_plateSemigroup_fst`, `hasSum_plateSemigroup_snd`,
  `plateSemigroup_overdamped_repr_fst`, `plateSemigroup_overdamped_repr_snd`.
- `Papers.arxiv_2209_08486.spectralDomain`, `mem_spectralDomain_iff`, `spectralLaplacian`,
  `spectralLaplacian_def`, `repr_spectralLaplacian`, `spectralLaplacianInv`,
  `repr_spectralLaplacianInv`, `spectralLaplacianInv_mem_spectralDomain`,
  `spectralLaplacian_spectralLaplacianInv`, `spectralLaplacianInv_spectralLaplacian`,
  `norm_spectralLaplacianInv_le`, `firstOrder_secondOrder_mode_equiv`,
  `plateSemigroup_secondOrder_mode_ode`.

## Formalization Notes

- Section 1 (`line 177`) writes `\rho > 0~ (\rho \ne 2)` in the problem setup; all abstract
  semigroup and exponential decay results hold uniformly for every `\rho > 0` (including
  `\rho = 2`), while `\rho > 2` is only needed for the overdamped diagonalization in Section 7
  (`\eqref{A6SOLREP}`–`\eqref{A8SOLREP}`).
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_08486

/-! ### 1. Hilbert-Space and Modal Continuity Helpers -/

section SemigroupHelpers

/-- Euclidean `L²` bound `(M *ᵥ v) 0 ^ 2 + (M *ᵥ v) 1 ^ 2 ≤ ‖M‖ ^ 2 * (v 0 ^ 2 + v 1 ^ 2)` for a
`2 × 2` real matrix `M` in the induced `ℓ²` operator norm. -/
theorem mulVec_finTwo_norm_sq_le (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    (M *ᵥ v) 0 ^ 2 + (M *ᵥ v) 1 ^ 2 ≤ ‖M‖ ^ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (M.l2_opNorm_mulVec (WithLp.toLp 2 v)) 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two] at h1
  simpa using h1

private lemma summable_sq_lp (c : lp (fun _ : ℕ ↦ ℝ) 2) : Summable fun k : ℕ ↦ c k ^ 2 := by
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp c).summable (by norm_num)

private lemma norm_sq_lp_eq_tsum (c : lp (fun _ : ℕ ↦ ℝ) 2) : ‖c‖ ^ 2 = ∑' k : ℕ, c k ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]; exact tsum_congr fun k ↦ by simp [sq]

/-- Parseval squared-norm expansion on `WithLp 2 (H × H)` relative to a `HilbertBasis ℕ ℝ H`. -/
theorem norm_sq_prodLp_eq_tsum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) (x : WithLp 2 (H × H)) :
    ‖x‖ ^ 2 = ∑' k : ℕ, (basis.repr x.fst k ^ 2 + basis.repr x.snd k ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, ← basis.repr.norm_map, ← basis.repr.norm_map,
    norm_sq_lp_eq_tsum, norm_sq_lp_eq_tsum,
    ← (summable_sq_lp (basis.repr x.fst)).tsum_add (summable_sq_lp (basis.repr x.snd))]

private lemma prodLp_ext {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (basis : HilbertBasis ℕ ℝ H) {x y : WithLp 2 (H × H)}
    (h1 : ∀ k, basis.repr x.fst k = basis.repr y.fst k)
    (h2 : ∀ k, basis.repr x.snd k = basis.repr y.snd k) : x = y :=
  WithLp.ofLp_injective 2 <| Prod.ext
    (basis.repr.injective (lp.ext (funext h1))) (basis.repr.injective (lp.ext (funext h2)))

private lemma continuous_exp_smul_modal (M : Matrix (Fin 2) (Fin 2) ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • M) := by
  have han : AnalyticOnNhd ℝ (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ NormedSpace.exp A) Set.univ :=
    fun A _ ↦ NormedSpace.exp_analytic A
  exact (han.contDiff.comp (contDiff_id.smul contDiff_const :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ t • M))).continuous

/-- Continuity of the guarded modal exponential `t ↦ if 0 ≤ lam k ∧ 0 ≤ rho then exp (t • M_k)
else 0` on `ℝ`. -/
theorem continuous_guarded_exp_modal (lam : ℕ → ℝ) (rho : ℝ) (k : ℕ) :
    Continuous fun t : ℝ ↦
      if 0 ≤ lam k ∧ 0 ≤ rho then NormedSpace.exp (t • modalPlateMatrix (lam k) rho) else 0 := by
  by_cases hkr : 0 ≤ lam k ∧ 0 ≤ rho <;> simp [hkr, continuous_exp_smul_modal, continuous_const]

/-- Weierstrass M-test for `HilbertBasis` series `t ↦ ∑' k, c k t • basis k` on a set `s ⊆ ℝ`. -/
theorem continuousOn_hilbertBasis_tsum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) {c : ℕ → ℝ → ℝ} {s : Set ℝ}
    (hc : ∀ k, ContinuousOn (c k) s) {a : ℕ → ℝ} (ha : Summable a) (M : ℝ)
    (hbound : ∀ k, ∀ t ∈ s, c k t ^ 2 ≤ M * a k) :
    ContinuousOn (fun t ↦ ∑' k : ℕ, c k t • basis k) s := by
  by_cases hs : s.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]; exact continuousOn_empty _
  obtain ⟨t_w, ht_w⟩ := hs
  have hsum_c : ∀ t ∈ s, Summable fun k : ℕ ↦ c k t ^ 2 := fun t ht ↦
    (ha.mul_left M).of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ hbound k t ht)
  have hb_sum : Summable fun k : ℕ ↦ M * a k := ha.mul_left M
  have hb_nn : ∀ k : ℕ, 0 ≤ M * a k := fun k ↦ (sq_nonneg _).trans (hbound k t_w ht_w)
  have htend : Filter.Tendsto
      (fun n : ℕ ↦ (∑' k : ℕ, M * a k) - ∑ k ∈ Finset.range n, M * a k) Filter.atTop (nhds 0) := by
    simpa [sub_self] using hb_sum.hasSum.tendsto_sum_nat.const_sub (∑' k : ℕ, M * a k)
  rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ((ε / 3) ^ 2) (by positivity)
  have hN_bound : (∑' k : ℕ, M * a k) - ∑ k ∈ Finset.range N, M * a k < (ε / 3) ^ 2 := by
    have h0 := hN N le_rfl
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr (hb_sum.sum_le_tsum _ fun k _ ↦ hb_nn k))] at h0
  let S_N : ℝ → H := fun t ↦ ∑ k ∈ Finset.range N, c k t • basis k
  have hSN_cont : ContinuousOn S_N s :=
    continuousOn_finsetSum (Finset.range N) fun k _ ↦ (hc k).smul continuousOn_const
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousOn_iff.mp hSN_cont t₀ ht₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  have htail_err : ∀ r ∈ s, ‖(∑' k : ℕ, c k r • basis k) - S_N r‖ ≤ ε / 3 := fun r hr ↦ by
    let f : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ c k r, memℓp_gen (by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hsum_c r hr)⟩
    let f_tail : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun k ↦ if k < N then 0 else c k r, memℓp_gen (by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        Summable.of_nonneg_of_le (g := fun k : ℕ ↦ (if k < N then 0 else c k r) ^ 2)
          (fun _ ↦ sq_nonneg _) (fun k ↦ by split_ifs <;> simp [sq_nonneg]) (hsum_c r hr))⟩
    have hf_sub : basis.repr.symm f - basis.repr.symm f_tail = S_N r := by
      have hfin : HasSum (fun k : ℕ ↦ (f - f_tail) k • basis k)
          (∑ k ∈ Finset.range N, (f k - f_tail k) • basis k) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          change (f k - (if k < N then 0 else c k r)) • basis k = 0
          simp [Finset.mem_range.not.mp hk, f]
      rw [← map_sub, (basis.hasSum_repr_symm (f - f_tail)).unique hfin]
      exact Finset.sum_congr rfl fun k hk ↦ by
        change (c k r - if k < N then 0 else c k r) • basis k = c k r • basis k
        simp [Finset.mem_range.mp hk]
    rw [show (∑' k : ℕ, c k r • basis k) - S_N r = basis.repr.symm f_tail from by
      rw [((basis.hasSum_repr_symm f).congr_fun fun _ ↦ rfl).tsum_eq, ← hf_sub]; abel]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [basis.repr.symm.norm_map, norm_sq_lp_eq_tsum]
    have htail_sum : Summable fun k : ℕ ↦ if k < N then 0 else M * a k :=
      Summable.of_nonneg_of_le (g := fun k : ℕ ↦ if k < N then 0 else M * a k)
        (fun k ↦ by split_ifs <;> simp [hb_nn k])
        (fun k ↦ by split_ifs <;> simp [hb_nn k]) hb_sum
    have htail_sq := Summable.tsum_le_tsum (fun k ↦ by
      change (if k < N then 0 else c k r) ^ 2 ≤ if k < N then 0 else M * a k
      split_ifs <;> simp [hbound k r hr]) (summable_sq_lp f_tail) htail_sum
    have hhead : HasSum (fun k : ℕ ↦ if k < N then M * a k else 0)
        (∑ k ∈ Finset.range N, M * a k) := by
      have h0 : HasSum (fun k : ℕ ↦ if k < N then M * a k else 0)
          (∑ k ∈ Finset.range N, if k < N then M * a k else 0) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by simp [Finset.mem_range.not.mp hk]
      rwa [Finset.sum_congr (g := fun k ↦ M * a k) rfl
        fun k hk ↦ by simp [Finset.mem_range.mp hk]] at h0
    have hsplit : (∑ k ∈ Finset.range N, M * a k) + (∑' k : ℕ, if k < N then 0 else M * a k) =
        ∑' k : ℕ, M * a k := by
      rw [← hhead.tsum_eq, ← hhead.summable.tsum_add htail_sum]
      exact tsum_congr fun k ↦ by split_ifs <;> ring
    linarith
  have h1 := htail_err t ht; have h2 := hδ_spec t ht hdist; have h3 := htail_err t₀ ht₀
  rw [dist_eq_norm] at h2 ⊢
  calc ‖(∑' k : ℕ, c k t • basis k) - ∑' k : ℕ, c k t₀ • basis k‖
      ≤ ‖(∑' k : ℕ, c k t • basis k) - S_N t‖ + ‖S_N t - S_N t₀‖ +
          ‖(∑' k : ℕ, c k t₀ • basis k) - S_N t₀‖ := by
        rw [show (∑' k : ℕ, c k t • basis k) - ∑' k : ℕ, c k t₀ • basis k =
          ((∑' k : ℕ, c k t • basis k) - S_N t) + (S_N t - S_N t₀) -
            ((∑' k : ℕ, c k t₀ • basis k) - S_N t₀) by abel]
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε := by linarith

end SemigroupHelpers

/-! ### 2. Modal Structurally Damped Plate Semigroup on `WithLp 2 (H × H)` -/

section SemigroupAPI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Modal structurally damped elastic plate contraction semigroup `S(t)` on
`WithLp 2 (H × H)` acting on the `k`-th Fourier pair via
`NormedSpace.exp (t • modalPlateMatrix (lam k) rho)` for `0 ≤ t`, `0 ≤ lam k`, `0 ≤ rho`
(totalized to `0` outside this domain). -/
def plateSemigroup (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho t : ℝ) :
    WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H) :=
  let hsumm_lp : ∀ c : lp (fun _ : ℕ ↦ ℝ) 2, Summable fun k : ℕ ↦ c k ^ 2 := fun c ↦ by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp c).summable (by norm_num)
  let hext : ∀ {x y : WithLp 2 (H × H)},
      (∀ k, basis.repr x.fst k = basis.repr y.fst k) →
      (∀ k, basis.repr x.snd k = basis.repr y.snd k) → x = y := fun h1 h2 ↦
    WithLp.ofLp_injective 2 <| Prod.ext
      (basis.repr.injective (lp.ext (funext h1))) (basis.repr.injective (lp.ext (funext h2)))
  let M : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    if 0 ≤ t ∧ 0 ≤ lam k ∧ 0 ≤ rho then NormedSpace.exp (t • modalPlateMatrix (lam k) rho) else 0
  have hM : ∀ k : ℕ, ‖M k‖ ≤ 1 := fun k ↦ by
    dsimp only [M]; split_ifs with h
    · exact Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp
        (isDissipative_modalPlateMatrix h.2.1 h.2.2) t h.1
    · simp
  let toCoord : Fin 2 → WithLp 2 (H × H) → ℕ → ℝ := fun i x k ↦
    (M k *ᵥ ![basis.repr x.fst k, basis.repr x.snd k]) i
  have hDom : ∀ x : WithLp 2 (H × H), ∀ k : ℕ, toCoord 0 x k ^ 2 + toCoord 1 x k ^ 2 ≤
      basis.repr x.fst k ^ 2 + basis.repr x.snd k ^ 2 := fun x k ↦
    (mulVec_finTwo_norm_sq_le (M k) _).trans <| mul_le_of_le_one_left
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (by simpa [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (hM k) 2)
  have hS : ∀ (i : Fin 2) (x : WithLp 2 (H × H)), Summable fun k : ℕ ↦ toCoord i x k ^ 2 :=
    fun i x ↦ ((hsumm_lp (basis.repr x.fst)).add
      (hsumm_lp (basis.repr x.snd))).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ by
        fin_cases i
        · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (hDom x k)
        · exact (le_add_of_nonneg_left (sq_nonneg _)).trans (hDom x k)
  have hmem : ∀ (i : Fin 2) (x : WithLp 2 (H × H)), Memℓp (toCoord i x) 2 := fun i x ↦
    memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hS i x)
  let applyFun : WithLp 2 (H × H) → WithLp 2 (H × H) := fun x ↦ WithLp.toLp 2
    (basis.repr.symm ⟨toCoord 0 x, hmem 0 x⟩, basis.repr.symm ⟨toCoord 1 x, hmem 1 x⟩)
  have hcoord : ∀ i x k, (if i = (0 : Fin 2) then basis.repr (applyFun x).fst k
      else basis.repr (applyFun x).snd k) = toCoord i x k := fun i x k ↦ by
    fin_cases i <;>
      exact congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z k) (basis.repr.apply_symm_apply _)
  have hfst : ∀ x k, basis.repr (applyFun x).fst k = toCoord 0 x k := fun x k ↦ by
    simpa using hcoord 0 x k
  have hsnd : ∀ x k, basis.repr (applyFun x).snd k = toCoord 1 x k := fun x k ↦ by
    simpa using hcoord 1 x k
  LinearMap.mkContinuous
    { toFun := applyFun
      map_add' := fun x y ↦ hext
        (fun k ↦ by
          change basis.repr (applyFun (x + y)).fst k =
            basis.repr ((applyFun x).fst + (applyFun y).fst) k
          rw [hfst, map_add, lp.coeFn_add, Pi.add_apply, hfst, hfst]
          simp [toCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
        (fun k ↦ by
          change basis.repr (applyFun (x + y)).snd k =
            basis.repr ((applyFun x).snd + (applyFun y).snd) k
          rw [hsnd, map_add, lp.coeFn_add, Pi.add_apply, hsnd, hsnd]
          simp [toCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
      map_smul' := fun r x ↦ hext
        (fun k ↦ by
          change basis.repr (applyFun (r • x)).fst k = basis.repr (r • (applyFun x).fst) k
          rw [hfst, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hfst]
          simp [toCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)
        (fun k ↦ by
          change basis.repr (applyFun (r • x)).snd k = basis.repr (r • (applyFun x).snd) k
          rw [hsnd, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hsnd]
          simp [toCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring) }
    1 fun x ↦ by
      change ‖applyFun x‖ ≤ 1 * ‖x‖
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg x))).mp ?_
      rw [one_mul, norm_sq_prodLp_eq_tsum basis x, norm_sq_prodLp_eq_tsum basis (applyFun x)]
      exact Summable.tsum_le_tsum (fun k ↦ by rw [hfst, hsnd]; exact hDom x k)
        ((hsumm_lp _).add (hsumm_lp _)) ((hsumm_lp _).add (hsumm_lp _))

/-- Unconditional first-component Fourier coordinate action of `plateSemigroup` (including
outside the `0 ≤ t, 0 ≤ lam k, 0 ≤ rho` domain). -/
theorem plateSemigroup_repr_fst_raw (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    (rho t : ℝ) (x : WithLp 2 (H × H)) (k : ℕ) :
    basis.repr (plateSemigroup basis lam rho t x).fst k =
      ((if 0 ≤ t ∧ 0 ≤ lam k ∧ 0 ≤ rho then
          NormedSpace.exp (t • modalPlateMatrix (lam k) rho) else 0) *ᵥ
        ![basis.repr x.fst k, basis.repr x.snd k]) 0 := by
  dsimp only [plateSemigroup]
  exact congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z k) (basis.repr.apply_symm_apply _)

/-- Unconditional second-component Fourier coordinate action of `plateSemigroup` (including
outside the `0 ≤ t, 0 ≤ lam k, 0 ≤ rho` domain). -/
theorem plateSemigroup_repr_snd_raw (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    (rho t : ℝ) (x : WithLp 2 (H × H)) (k : ℕ) :
    basis.repr (plateSemigroup basis lam rho t x).snd k =
      ((if 0 ≤ t ∧ 0 ≤ lam k ∧ 0 ≤ rho then
          NormedSpace.exp (t • modalPlateMatrix (lam k) rho) else 0) *ᵥ
        ![basis.repr x.fst k, basis.repr x.snd k]) 1 := by
  dsimp only [plateSemigroup]
  exact congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z k) (basis.repr.apply_symm_apply _)

/-- Exact first-component Fourier coordinate action of `plateSemigroup`. -/
@[simp]
theorem plateSemigroup_repr_fst (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} {rho t : ℝ}
    {k : ℕ} (hlam : 0 ≤ lam k) (hrho : 0 ≤ rho) (ht : 0 ≤ t) (x : WithLp 2 (H × H)) :
    basis.repr (plateSemigroup basis lam rho t x).fst k =
      (NormedSpace.exp (t • modalPlateMatrix (lam k) rho) *ᵥ
        ![basis.repr x.fst k, basis.repr x.snd k]) 0 := by
  rw [plateSemigroup_repr_fst_raw]; simp [hlam, hrho, ht]

/-- Exact second-component Fourier coordinate action of `plateSemigroup`. -/
@[simp]
theorem plateSemigroup_repr_snd (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ} {rho t : ℝ}
    {k : ℕ} (hlam : 0 ≤ lam k) (hrho : 0 ≤ rho) (ht : 0 ≤ t) (x : WithLp 2 (H × H)) :
    basis.repr (plateSemigroup basis lam rho t x).snd k =
      (NormedSpace.exp (t • modalPlateMatrix (lam k) rho) *ᵥ
        ![basis.repr x.fst k, basis.repr x.snd k]) 1 := by
  rw [plateSemigroup_repr_snd_raw]; simp [hlam, hrho, ht]

/-- Identity law at `t = 0`: `plateSemigroup basis lam rho 0 = 1`. -/
theorem plateSemigroup_zero (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {rho : ℝ} (hrho : 0 ≤ rho) :
    plateSemigroup basis lam rho 0 = 1 := by
  ext x; refine prodLp_ext basis (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [plateSemigroup_repr_fst basis (hlam k) hrho le_rfl]; simp
  · rw [plateSemigroup_repr_snd basis (hlam k) hrho le_rfl]; simp

/-- Semigroup composition law `S(s + t) = S(s) ∘ S(t)` for `0 ≤ s` and `0 ≤ t`. -/
theorem plateSemigroup_add (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {rho s t : ℝ} (hrho : 0 ≤ rho) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    plateSemigroup basis lam rho (s + t) =
      (plateSemigroup basis lam rho s).comp (plateSemigroup basis lam rho t) := by
  ext x; have hst := add_nonneg hs ht
  have hmat : ∀ k, NormedSpace.exp ((s + t) • modalPlateMatrix (lam k) rho) =
      NormedSpace.exp (s • modalPlateMatrix (lam k) rho) *
        NormedSpace.exp (t • modalPlateMatrix (lam k) rho) := fun k ↦ by
    rw [add_smul]; exact Matrix.exp_add_of_commute _ _
      (((Commute.refl (modalPlateMatrix (lam k) rho)).smul_left s).smul_right t)
  refine prodLp_ext basis (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [plateSemigroup_repr_fst basis (hlam k) hrho hst, ContinuousLinearMap.comp_apply,
      plateSemigroup_repr_fst basis (hlam k) hrho hs,
      plateSemigroup_repr_fst basis (hlam k) hrho ht,
      plateSemigroup_repr_snd basis (hlam k) hrho ht, hmat k, ← Matrix.mulVec_mulVec]
    congr 2; ext i; fin_cases i <;> rfl
  · rw [plateSemigroup_repr_snd basis (hlam k) hrho hst, ContinuousLinearMap.comp_apply,
      plateSemigroup_repr_snd basis (hlam k) hrho hs,
      plateSemigroup_repr_fst basis (hlam k) hrho ht,
      plateSemigroup_repr_snd basis (hlam k) hrho ht, hmat k, ← Matrix.mulVec_mulVec]
    congr 2; ext i; fin_cases i <;> rfl

/-- Contraction bound `‖plateSemigroup basis lam rho t‖ ≤ 1`. -/
theorem norm_plateSemigroup_le_one (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (rho t : ℝ) :
    ‖plateSemigroup basis lam rho t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg x))).mp ?_
  rw [one_mul, norm_sq_prodLp_eq_tsum basis x, norm_sq_prodLp_eq_tsum basis _]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_sq_lp _).add (summable_sq_lp _))
    ((summable_sq_lp _).add (summable_sq_lp _))
  rw [plateSemigroup_repr_fst_raw, plateSemigroup_repr_snd_raw]
  let M := if 0 ≤ t ∧ 0 ≤ lam k ∧ 0 ≤ rho then
    NormedSpace.exp (t • modalPlateMatrix (lam k) rho) else 0
  have hM : ‖M‖ ≤ 1 := by
    dsimp only [M]; split_ifs with h
    · exact Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp
        (isDissipative_modalPlateMatrix h.2.1 h.2.2) t h.1
    · simp
  exact (mulVec_finTwo_norm_sq_le M _).trans <| mul_le_of_le_one_left
    (add_nonneg (sq_nonneg _) (sq_nonneg _))
    (by simpa [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hM 2)

/-- Uniform exponential decay bound for `plateSemigroup` from a spectral lower bound `lam₀`. -/
theorem norm_plateSemigroup_le_exp_decay (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    {rho lam₀ t : ℝ} (hlam₀ : 0 ≤ lam₀) (hlow : ∀ k, lam₀ ≤ lam k) (hrho : 0 < rho)
    (ht : 0 ≤ t) :
    ‖plateSemigroup basis lam rho t‖ ≤
      modalDecayConst rho * Real.exp (-modalDecayRate rho * lam₀ * t) := by
  let C := modalDecayConst rho * Real.exp (-modalDecayRate rho * lam₀ * t)
  have hC : 0 ≤ C := mul_nonneg (modalDecayConst_pos hrho).le (Real.exp_pos _).le
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg x))).mp ?_
  rw [mul_pow, norm_sq_prodLp_eq_tsum basis x, norm_sq_prodLp_eq_tsum basis _, ← tsum_mul_left]
  have hmode : ∀ k : ℕ, ‖NormedSpace.exp (t • modalPlateMatrix (lam k) rho)‖ ≤ C := fun k ↦
    (l2_opNorm_exp_modalPlateMatrix_le (hlam₀.trans (hlow k)) hrho ht).trans <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
        have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hlow k)
          (modalDecayRate_pos hrho).le) ht
        linarith) (modalDecayConst_pos hrho).le
  refine Summable.tsum_le_tsum (fun k ↦ ?_) ((summable_sq_lp _).add (summable_sq_lp _))
    (((summable_sq_lp _).add (summable_sq_lp _)).mul_left (C ^ 2))
  rw [plateSemigroup_repr_fst basis (hlam₀.trans (hlow k)) hrho.le ht,
    plateSemigroup_repr_snd basis (hlam₀.trans (hlow k)) hrho.le ht]
  exact (mulVec_finTwo_norm_sq_le _ _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hmode k) 2) (add_nonneg (sq_nonneg _) (sq_nonneg _)))

/-- Strong continuity `t ↦ plateSemigroup basis lam rho t x` on `[0, ∞)`. -/
theorem continuous_plateSemigroup_apply (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    (rho : ℝ) (x : WithLp 2 (H × H)) :
    ContinuousOn (fun t ↦ plateSemigroup basis lam rho t x) (Set.Ici 0) := by
  have ha := (summable_sq_lp (basis.repr x.fst)).add (summable_sq_lp (basis.repr x.snd))
  let cCoord : Fin 2 → ℕ → ℝ → ℝ := fun i k t ↦
    ((if 0 ≤ t ∧ 0 ≤ lam k ∧ 0 ≤ rho then
        NormedSpace.exp (t • modalPlateMatrix (lam k) rho) else 0) *ᵥ
      ![basis.repr x.fst k, basis.repr x.snd k]) i
  have hmat_entry : ∀ (k : ℕ) (i j : Fin 2), Continuous fun t : ℝ ↦
      (if 0 ≤ lam k ∧ 0 ≤ rho then NormedSpace.exp (t • modalPlateMatrix (lam k) rho) else 0) i j :=
    fun k i j ↦ (continuous_apply j).comp
      ((continuous_apply i).comp (continuous_guarded_exp_modal lam rho k))
  have hcCoord : ∀ i k, ContinuousOn (cCoord i k) (Set.Ici 0) := fun i k ↦
    (((hmat_entry k i 0).mul (continuous_const : Continuous fun _ : ℝ ↦ basis.repr x.fst k)).add
      ((hmat_entry k i 1).mul
        (continuous_const : Continuous fun _ : ℝ ↦ basis.repr x.snd k))).continuousOn.congr
      fun t ht ↦ by simp [cCoord, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Set.mem_Ici.mp ht]
  have hbCoord : ∀ i k, ∀ t ∈ Set.Ici (0 : ℝ),
      cCoord i k t ^ 2 ≤ 1 * (basis.repr x.fst k ^ 2 + basis.repr x.snd k ^ 2) := fun i k t _ ↦ by
    rw [one_mul]
    let Mat := if 0 ≤ t ∧ 0 ≤ lam k ∧ 0 ≤ rho then
      NormedSpace.exp (t • modalPlateMatrix (lam k) rho) else 0
    have hMat : ‖Mat‖ ≤ 1 := by
      dsimp only [Mat]; split_ifs with h
      · exact Matrix.isDissipative_iff_forall_nonneg_l2_opNorm_exp_le_one.mp
          (isDissipative_modalPlateMatrix h.2.1 h.2.2) t h.1
      · simp
    have hcomp : cCoord i k t ^ 2 ≤ cCoord 0 k t ^ 2 + cCoord 1 k t ^ 2 := by
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    exact hcomp.trans ((mulVec_finTwo_norm_sq_le Mat _).trans (mul_le_of_le_one_left
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (by simpa [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hMat 2)))
  have hcf : ContinuousOn (fun t ↦ (plateSemigroup basis lam rho t x).fst) (Set.Ici 0) :=
    (continuousOn_hilbertBasis_tsum basis (hcCoord 0) ha 1 (hbCoord 0)).congr fun t _ ↦
      (basis.hasSum_repr _).tsum_eq.symm.trans
        (tsum_congr fun k ↦ congrArg (· • basis k)
          (plateSemigroup_repr_fst_raw basis lam rho t x k))
  have hcs : ContinuousOn (fun t ↦ (plateSemigroup basis lam rho t x).snd) (Set.Ici 0) :=
    (continuousOn_hilbertBasis_tsum basis (hcCoord 1) ha 1 (hbCoord 1)).congr fun t _ ↦
      (basis.hasSum_repr _).tsum_eq.symm.trans
        (tsum_congr fun k ↦ congrArg (· • basis k)
          (plateSemigroup_repr_snd_raw basis lam rho t x k))
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp_continuousOn
    (hcf.prodMk hcs)

/-! ### 3. Section 7 Spectral Expansions and Overdamped (`ρ > 2`) Closed Form -/

/-- Unconditional first-component spectral series expansion for `plateSemigroup`. -/
theorem hasSum_plateSemigroup_fst (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {rho t : ℝ} (hrho : 0 ≤ rho) (ht : 0 ≤ t)
    (x : WithLp 2 (H × H)) :
    HasSum (fun k : ℕ ↦
      (NormedSpace.exp (t • modalPlateMatrix (lam k) rho) *ᵥ
        ![basis.repr x.fst k, basis.repr x.snd k]) 0 • basis k)
      (plateSemigroup basis lam rho t x).fst :=
  (basis.hasSum_repr (plateSemigroup basis lam rho t x).fst).congr_fun fun k ↦ by
    rw [plateSemigroup_repr_fst basis (hlam k) hrho ht]

/-- Unconditional second-component spectral series expansion for `plateSemigroup`. -/
theorem hasSum_plateSemigroup_snd (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {rho t : ℝ} (hrho : 0 ≤ rho) (ht : 0 ≤ t)
    (x : WithLp 2 (H × H)) :
    HasSum (fun k : ℕ ↦
      (NormedSpace.exp (t • modalPlateMatrix (lam k) rho) *ᵥ
        ![basis.repr x.fst k, basis.repr x.snd k]) 1 • basis k)
      (plateSemigroup basis lam rho t x).snd :=
  (basis.hasSum_repr (plateSemigroup basis lam rho t x).snd).congr_fun fun k ↦ by
    rw [plateSemigroup_repr_snd basis (hlam k) hrho ht]

/-- Overdamped (`2 < rho`) first-component Fourier representation matching the diagonalized
matrix-exponential formula. -/
theorem plateSemigroup_overdamped_repr_fst (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    {rho t : ℝ} {k : ℕ} (hlam : 0 ≤ lam k) (hrho : 2 < rho) (ht : 0 ≤ t)
    (x : WithLp 2 (H × H)) :
    basis.repr (plateSemigroup basis lam rho t x).fst k =
      ((modalSimilarityMatrix rho *
        Matrix.diagonal ![Real.exp (modalEigenvalue₁ (lam k) rho * t),
          Real.exp (modalEigenvalue₂ (lam k) rho * t)] *
        modalSimilarityMatrixInv rho) *ᵥ
        ![basis.repr x.fst k, basis.repr x.snd k]) 0 := by
  rw [plateSemigroup_repr_fst basis hlam (by linarith) ht,
    exp_smul_modalPlateMatrix_eq hrho (lam k) t]

/-- Overdamped (`2 < rho`) second-component Fourier representation matching the diagonalized
matrix-exponential formula. -/
theorem plateSemigroup_overdamped_repr_snd (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    {rho t : ℝ} {k : ℕ} (hlam : 0 ≤ lam k) (hrho : 2 < rho) (ht : 0 ≤ t)
    (x : WithLp 2 (H × H)) :
    basis.repr (plateSemigroup basis lam rho t x).snd k =
      ((modalSimilarityMatrix rho *
        Matrix.diagonal ![Real.exp (modalEigenvalue₁ (lam k) rho * t),
          Real.exp (modalEigenvalue₂ (lam k) rho * t)] *
        modalSimilarityMatrixInv rho) *ᵥ
        ![basis.repr x.fst k, basis.repr x.snd k]) 1 := by
  rw [plateSemigroup_repr_snd basis hlam (by linarith) ht,
    exp_smul_modalPlateMatrix_eq hrho (lam k) t]

/-! ### 4. Spectral Domain `D(A)` and First-Order / Second-Order ODE Equivalence -/

/-- Spectral domain `D(A) = { ω : H | Summable (fun k ↦ (lam k * basis.repr ω k) ^ 2) }`. -/
def spectralDomain (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) : Submodule ℝ H where
  carrier := { ω : H | Summable fun k : ℕ ↦ (lam k * basis.repr ω k) ^ 2 }
  zero_mem' := by simp [summable_zero]
  add_mem' {ω₁ ω₂} h₁ h₂ := by
    refine ((h₁.add h₂).mul_left 2).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    rw [map_add, lp.coeFn_add, Pi.add_apply, mul_add]
    nlinarith [sq_nonneg (lam k * basis.repr ω₁ k - lam k * basis.repr ω₂ k)]
  smul_mem' c {ω} hω := by
    refine (hω.mul_left (c ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact (by ring : (lam k * (c * basis.repr ω k)) ^ 2 =
      c ^ 2 * (lam k * basis.repr ω k) ^ 2).le

/-- Membership characterization for `spectralDomain`. -/
@[simp, grind =]
theorem mem_spectralDomain_iff (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (ω : H) :
    ω ∈ spectralDomain basis lam ↔ Summable fun k : ℕ ↦ (lam k * basis.repr ω k) ^ 2 := Iff.rfl

/-- Spectral operator `A ω = ∑' k, (lam k * basis.repr ω k) • basis k`. -/
def spectralLaplacian (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (ω : H) : H :=
  ∑' k : ℕ, (lam k * basis.repr ω k) • basis k

/-- Defining series formula for `spectralLaplacian`. -/
theorem spectralLaplacian_def (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (ω : H) :
    spectralLaplacian basis lam ω = ∑' k : ℕ, (lam k * basis.repr ω k) • basis k := rfl

/-- Fourier coefficient formula for `spectralLaplacian` on `spectralDomain`. -/
@[simp]
theorem repr_spectralLaplacian (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) {ω : H}
    (hω : ω ∈ spectralDomain basis lam) (k : ℕ) :
    basis.repr (spectralLaplacian basis lam ω) k = lam k * basis.repr ω k := by
  let c : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun j ↦ lam j * basis.repr ω j,
    memℓp_gen (hω.congr fun j ↦ by
      rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs])⟩
  have hhas : HasSum (fun j : ℕ ↦ (lam j * basis.repr ω j) • basis j) (basis.repr.symm c) :=
    (basis.hasSum_repr_symm c).congr_fun fun _ ↦ rfl
  rw [spectralLaplacian_def, hhas.tsum_eq, basis.repr.apply_symm_apply]

/-- Bounded spectral inverse `A⁻¹ : H →L[ℝ] H` under a positive spectral lower bound `lam₀`. -/
def spectralLaplacianInv (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) {lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) : H →L[ℝ] H :=
  let hsumm_lp : ∀ c : lp (fun _ : ℕ ↦ ℝ) 2, Summable fun k : ℕ ↦ c k ^ 2 := fun c ↦ by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp c).summable (by norm_num)
  let invSeq : H → ℕ → ℝ := fun v k ↦ (lam k)⁻¹ * basis.repr v k
  have hDom : ∀ v : H, ∀ k : ℕ, invSeq v k ^ 2 ≤ (lam₀⁻¹) ^ 2 * basis.repr v k ^ 2 := fun v k ↦ by
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (hlam₀.le.trans (hlow k)))
      (inv_anti₀ hlam₀ (hlow k)) 2
    rw [show invSeq v k ^ 2 = ((lam k)⁻¹) ^ 2 * basis.repr v k ^ 2 by dsimp [invSeq]; ring]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hSumm : ∀ v : H, Summable fun k : ℕ ↦ invSeq v k ^ 2 := fun v ↦
    ((hsumm_lp (basis.repr v)).mul_left ((lam₀⁻¹) ^ 2)).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) (hDom v)
  let mkVec : H → lp (fun _ : ℕ ↦ ℝ) 2 := fun v ↦
    ⟨invSeq v, memℓp_gen (by simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hSumm v)⟩
  have hmk : ∀ v k, basis.repr (basis.repr.symm (mkVec v)) k = invSeq v k := fun v k ↦
    congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z k) (basis.repr.apply_symm_apply (mkVec v))
  LinearMap.mkContinuous
    { toFun := fun v ↦ basis.repr.symm (mkVec v)
      map_add' := fun v₁ v₂ ↦ basis.repr.injective <| lp.ext <| funext fun k ↦ by
        rw [map_add, lp.coeFn_add, Pi.add_apply, hmk, hmk, hmk]
        dsimp only [invSeq]; rw [map_add, lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun r v ↦ basis.repr.injective <| lp.ext <| funext fun k ↦ by
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hmk, hmk]
        dsimp only [invSeq]; rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
    (lam₀⁻¹) fun v ↦ by
      change ‖basis.repr.symm (mkVec v)‖ ≤ lam₀⁻¹ * ‖v‖
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hlam₀.le) (norm_nonneg v))).mp
        ?_
      rw [mul_pow, ← basis.repr.norm_map, basis.repr.apply_symm_apply, norm_sq_lp_eq_tsum,
        ← basis.repr.norm_map, norm_sq_lp_eq_tsum, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (hDom v) (hSumm v)
        ((hsumm_lp (basis.repr v)).mul_left ((lam₀⁻¹) ^ 2))

private lemma repr_spectralLaplacianInv_aux (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) (v : H) (k : ℕ) :
    basis.repr (spectralLaplacianInv basis lam hlam₀ hlow v) k = (lam k)⁻¹ * basis.repr v k := by
  dsimp only [spectralLaplacianInv]
  exact congrArg (fun z : lp (fun _ : ℕ ↦ ℝ) 2 ↦ z k) (basis.repr.apply_symm_apply _)

/-- Fourier coefficient action of `spectralLaplacianInv`. -/
@[simp]
theorem repr_spectralLaplacianInv (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) {lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) (v : H) (k : ℕ) :
    basis.repr (spectralLaplacianInv basis lam hlam₀ hlow v) k = (lam k)⁻¹ * basis.repr v k :=
  repr_spectralLaplacianInv_aux basis lam hlam₀ hlow v k

/-- Every image of `spectralLaplacianInv` lies in `spectralDomain`. -/
theorem spectralLaplacianInv_mem_spectralDomain (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) (v : H) :
    spectralLaplacianInv basis lam hlam₀ hlow v ∈ spectralDomain basis lam := by
  rw [mem_spectralDomain_iff]
  refine (summable_sq_lp (basis.repr v)).congr fun k ↦ ?_
  rw [repr_spectralLaplacianInv, mul_inv_cancel_left₀ (lt_of_lt_of_le hlam₀ (hlow k)).ne']

/-- Right inverse identity `spectralLaplacian (spectralLaplacianInv v) = v`. -/
@[simp]
theorem spectralLaplacian_spectralLaplacianInv (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) (v : H) :
    spectralLaplacian basis lam (spectralLaplacianInv basis lam hlam₀ hlow v) = v := by
  apply basis.repr.injective; ext k
  rw [repr_spectralLaplacian basis lam
    (spectralLaplacianInv_mem_spectralDomain basis lam hlam₀ hlow v),
    repr_spectralLaplacianInv, mul_inv_cancel_left₀ (lt_of_lt_of_le hlam₀ (hlow k)).ne']

/-- Left inverse identity `spectralLaplacianInv (spectralLaplacian ω) = ω` on
`spectralDomain`. -/
@[simp]
theorem spectralLaplacianInv_spectralLaplacian (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) {ω : H}
    (hω : ω ∈ spectralDomain basis lam) :
    spectralLaplacianInv basis lam hlam₀ hlow (spectralLaplacian basis lam ω) = ω := by
  apply basis.repr.injective; ext k
  rw [repr_spectralLaplacianInv, repr_spectralLaplacian basis lam hω,
    inv_mul_cancel_left₀ (lt_of_lt_of_le hlam₀ (hlow k)).ne']

/-- Operator-norm bound `‖spectralLaplacianInv‖ ≤ lam₀⁻¹`. -/
theorem norm_spectralLaplacianInv_le (basis : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) {lam₀ : ℝ}
    (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k) :
    ‖spectralLaplacianInv basis lam hlam₀ hlow‖ ≤ lam₀⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hlam₀.le) fun v ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr hlam₀.le) (norm_nonneg v))).mp ?_
  rw [mul_pow, ← basis.repr.norm_map, norm_sq_lp_eq_tsum, ← basis.repr.norm_map,
    norm_sq_lp_eq_tsum, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k ↦ ?_) (summable_sq_lp _)
    ((summable_sq_lp (basis.repr v)).mul_left ((lam₀⁻¹) ^ 2))
  rw [repr_spectralLaplacianInv]
  have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (hlam₀.le.trans (hlow k)))
    (inv_anti₀ hlam₀ (hlow k)) 2
  rw [show ((lam k)⁻¹ * basis.repr v k) ^ 2 = ((lam k)⁻¹) ^ 2 * basis.repr v k ^ 2 by ring]
  exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Mode-by-mode equivalence between the first-order system `(v_k, w_k)' = M(λ_k, ρ)(v_k, w_k) +
(0, u_k)` and the second-order structurally damped plate ODE `ω_k'' + λ_k^2 ω_k + ρ λ_k ω_k' = u_k`
under `v_k = λ_k ω_k`, `w_k = ω_k'`. -/
theorem firstOrder_secondOrder_mode_equiv {lam rho : ℝ} (hlam : 0 < lam)
    (ωk wk uk : ℝ → ℝ) (s : ℝ) :
    (HasDerivAt (fun t ↦ lam * ωk t) (lam * wk s) s ∧
      HasDerivAt wk (-lam * (lam * ωk s) - rho * lam * wk s + uk s) s) ↔
    (HasDerivAt ωk (wk s) s ∧
      HasDerivAt wk (-(lam ^ 2) * ωk s - rho * lam * wk s + uk s) s) := by
  rw [show -lam * (lam * ωk s) - rho * lam * wk s + uk s =
      -(lam ^ 2) * ωk s - rho * lam * wk s + uk s by ring]
  refine and_congr ⟨fun h ↦ ?_, fun h ↦ h.const_mul lam⟩ Iff.rfl
  rw [show ωk = fun t ↦ lam⁻¹ * (lam * ωk t) from funext fun t ↦ by
    rw [inv_mul_cancel_left₀ hlam.ne']]
  simpa only [inv_mul_cancel_left₀ hlam.ne'] using h.const_mul lam⁻¹

/-- On initial data `x₀ = (A ω₀, ω₁)` with `ω₀ ∈ spectralDomain`, the homogeneous semigroup
trajectory `(v(t), w(t)) = plateSemigroup basis lam rho t x₀` satisfies `ω(t) = A⁻¹ v(t) ∈
spectralDomain`, `ω(0) = ω₀`, and mode-by-mode `ω_k'(t) = w_k(t)` and
`ω_k''(t) = -λ_k^2 ω_k(t) - ρ λ_k w_k(t)` for all `t > 0`. -/
theorem plateSemigroup_secondOrder_mode_ode (basis : HilbertBasis ℕ ℝ H) {lam : ℕ → ℝ}
    {rho lam₀ : ℝ} (hrho : 0 < rho) (hlam₀ : 0 < lam₀) (hlow : ∀ k, lam₀ ≤ lam k)
    {ω₀ : H} (hω₀ : ω₀ ∈ spectralDomain basis lam) (ω₁ : H) :
    let x₀ : WithLp 2 (H × H) := WithLp.toLp 2 (spectralLaplacian basis lam ω₀, ω₁)
    let ω : ℝ → H := fun t ↦
      spectralLaplacianInv basis lam hlam₀ hlow (plateSemigroup basis lam rho t x₀).fst
    let w : ℝ → H := fun t ↦ (plateSemigroup basis lam rho t x₀).snd
    ω 0 = ω₀ ∧ (∀ t ≥ 0, ω t ∈ spectralDomain basis lam) ∧
    (∀ k : ℕ, ∀ t > 0,
      HasDerivAt (fun s ↦ basis.repr (ω s) k) (basis.repr (w t) k) t ∧
      HasDerivAt (fun s ↦ basis.repr (w s) k)
        (-(lam k ^ 2) * basis.repr (ω t) k - rho * lam k * basis.repr (w t) k) t) := by
  intro x₀ ω w
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ lt_of_lt_of_le hlam₀ (hlow k)
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦ (hlam_pos k).le
  refine ⟨?_, fun t _ ↦ spectralLaplacianInv_mem_spectralDomain basis lam hlam₀ hlow _, ?_⟩
  · dsimp only [ω]
    rw [plateSemigroup_zero basis hlam_nn hrho.le, one_apply_eq_self]
    exact spectralLaplacianInv_spectralLaplacian basis lam hlam₀ hlow hω₀
  · intro k t ht
    let y₀ : Fin 2 → ℝ := ![basis.repr x₀.fst k, basis.repr x₀.snd k]
    let M := modalPlateMatrix (lam k) rho
    have hd := (hasDerivAt_pi.mp (Matrix.hasDerivAt_exp_smul_mulVec M y₀ t))
    have hev0 : (fun s ↦ basis.repr (plateSemigroup basis lam rho s x₀).fst k) =ᶠ[nhds t]
        (fun s ↦ (NormedSpace.exp (s • M) *ᵥ y₀) 0) := Filter.mem_of_superset
      (isOpen_Ioi.mem_nhds ht) fun s hs ↦ plateSemigroup_repr_fst basis (hlam_nn k) hrho.le hs.le x₀
    have hev1 : (fun s ↦ basis.repr (w s) k) =ᶠ[nhds t]
        (fun s ↦ (NormedSpace.exp (s • M) *ᵥ y₀) 1) := Filter.mem_of_superset
      (isOpen_Ioi.mem_nhds ht) fun s hs ↦ plateSemigroup_repr_snd basis (hlam_nn k) hrho.le hs.le x₀
    have hv_deriv : HasDerivAt (fun s ↦ lam k * basis.repr (ω s) k)
        (lam k * basis.repr (w t) k) t := by
      rw [show (fun s ↦ lam k * basis.repr (ω s) k) =
          fun s ↦ basis.repr (plateSemigroup basis lam rho s x₀).fst k from funext fun s ↦ by
        simp only [ω, repr_spectralLaplacianInv]; rw [mul_inv_cancel_left₀ (hlam_pos k).ne']]
      refine ((hd 0).congr_of_eventuallyEq hev0).congr_deriv ?_
      rw [plateSemigroup_repr_snd basis (hlam_nn k) hrho.le ht.le]
      simp [y₀, M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hw_deriv : HasDerivAt (fun s ↦ basis.repr (w s) k)
        (-lam k * (lam k * basis.repr (ω t) k) - rho * lam k * basis.repr (w t) k + 0) t := by
      refine ((hd 1).congr_of_eventuallyEq hev1).congr_deriv ?_
      have hωt : lam k * basis.repr (ω t) k = (NormedSpace.exp (t • M) *ᵥ y₀) 0 := by
        simp only [ω, repr_spectralLaplacianInv]
        rw [mul_inv_cancel_left₀ (hlam_pos k).ne',
          plateSemigroup_repr_fst basis (hlam_nn k) hrho.le ht.le]
      rw [hωt, plateSemigroup_repr_snd basis (hlam_nn k) hrho.le ht.le]
      simp [y₀, M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    simpa only [Pi.zero_apply, add_zero] using (firstOrder_secondOrder_mode_equiv (hlam_pos k)
      (fun s ↦ basis.repr (ω s) k) (fun s ↦ basis.repr (w s) k) 0 t).mp ⟨hv_deriv, hw_deriv⟩

end SemigroupAPI

end Papers.arxiv_2209_08486
