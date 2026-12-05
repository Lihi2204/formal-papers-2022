module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00910.RadialWalk
public import PaperLib.Analysis.Normed.Lp.TreeHaagerup

import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Hölder Duality for the `ℓ^p`-Spectrum of the Laplacian

Formalizes the weighted reversibility pairing `wPair` and proves Hölder spectral duality
`spectrum ℂ (laplacianCLM h p) = spectrum ℂ (laplacianCLM h q)` for all conjugate exponents
`[ENNReal.HolderConjugate p q]` (`1 ≤ p, q ≤ ∞`, including endpoints `p = 1, ∞`) from Casadio
Tarabusi and Picardello (`arXiv:2208.00910v1`, Remark `rem:reversible` and Section 9
`theo:the_spectrum_of_M1`) under standard Lean axioms.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`: Remark
`rem:reversible` and Theorem `theo:the_spectrum_of_M1` (`S_p = S_{p'}`).
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph
open scoped ENNReal NNReal

section HolderDuality

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ}

private lemma reversibilityWeight_le_max (h : G.IsSemiHomogeneousTree o qPlus qMinus) (v : V) :
    reversibilityWeight h v ≤ Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ) := by
  rw [reversibilityWeight_def]
  refine Real.sqrt_le_sqrt ((div_le_self (by positivity)
    (by exact_mod_cast Nat.succ_pos (h.oppDegAt v))).trans ?_)
  rw [h.degAt_def]
  split_ifs <;> [exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1;
    exact_mod_cast Nat.add_le_add_right (le_max_right _ _) 1]

private lemma reversibilityWeight_inv_le_max (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (v : V) :
    (reversibilityWeight h v)⁻¹ ≤ Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ) := by
  have hinv : (reversibilityWeight h v)⁻¹ =
      Real.sqrt (((h.oppDegAt v + 1 : ℕ) : ℝ) / ((h.degAt v + 1 : ℕ) : ℝ)) := by
    rw [reversibilityWeight_def, ← Real.sqrt_inv, inv_div]
  rw [hinv]
  refine Real.sqrt_le_sqrt ((div_le_self (by positivity)
    (by exact_mod_cast Nat.succ_pos (h.degAt v))).trans ?_)
  rw [h.oppDegAt_def]
  split_ifs <;> [exact_mod_cast Nat.add_le_add_right (le_max_right _ _) 1;
    exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1]

private lemma reversibilityWeight_mul_inv_degree (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (v : V) :
    reversibilityWeight h v * ((G.degree v : ℝ))⁻¹ =
      (Real.sqrt (((qPlus + 1 : ℕ) : ℝ) * ((qMinus + 1 : ℕ) : ℝ)))⁻¹ := by
  have hprod : ((h.degAt v + 1 : ℕ) : ℝ) * ((h.oppDegAt v + 1 : ℕ) : ℝ) =
      ((qPlus + 1 : ℕ) : ℝ) * ((qMinus + 1 : ℕ) : ℝ) := by
    rw [h.degAt_def, h.oppDegAt_def]; split_ifs <;> push_cast <;> ring
  rw [reversibilityWeight_def, h.degree_eq_degAt_add_one v, ← hprod]
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (h.degAt v)),
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (h.oppDegAt v))]

/-- Bilinear weighted pairing `⟨f, g⟩_m = ∑' v, m(v) f(v) g(v)` with respect to
`reversibilityWeight`. -/
noncomputable def wPair (h : G.IsSemiHomogeneousTree o qPlus qMinus) (f g : V → ℂ) : ℂ :=
  ∑' v : V, (reversibilityWeight h v : ℂ) * f v * g v

/-- Definitional unfolding of `wPair`. -/
theorem wPair_def (h : G.IsSemiHomogeneousTree o qPlus qMinus) (f g : V → ℂ) :
    wPair h f g = ∑' v : V, (reversibilityWeight h v : ℂ) * f v * g v := by rfl

/-- Summability of `v ↦ m(v) * f(v) * g(v)` for Hölder-conjugate `f ∈ ℓ^p` and `g ∈ ℓ^q`. -/
theorem summable_wPair (h : G.IsSemiHomogeneousTree o qPlus qMinus) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] {f g : V → ℂ} (hf : Memℓp f p) (hg : Memℓp g q) :
    Summable fun v : V ↦ (reversibilityWeight h v : ℂ) * f v * g v := by
  let W := Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  refine Summable.of_norm ((SimpleGraph.summable_norm_mul_of_holderConjugate hf hg).mul_left W
    |>.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun v ↦ ?_)
  rw [mul_assoc, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (reversibilityWeight_pos h v).le]
  exact mul_le_mul_of_nonneg_right (reversibilityWeight_le_max h v) (norm_nonneg _)

/-- Norm bound `‖wPair h f g‖ ≤ √(max q_+ q_- + 1) * ‖f‖ * ‖g‖` for `f ∈ ℓ^p`, `g ∈ ℓ^q`. -/
theorem norm_wPair_le (h : G.IsSemiHomogeneousTree o qPlus qMinus) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : lp (fun _ : V ↦ ℂ) p) (g : lp (fun _ : V ↦ ℂ) q) :
    ‖wPair h f g‖ ≤ Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ) * ‖f‖ * ‖g‖ := by
  let W := Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hsumm := summable_wPair h (lp.memℓp f) (lp.memℓp g)
  have hbase := SimpleGraph.summable_norm_mul_of_holderConjugate (lp.memℓp f) (lp.memℓp g)
  calc ‖wPair h f g‖
      ≤ ∑' v : V, ‖(reversibilityWeight h v : ℂ) * f v * g v‖ :=
          norm_tsum_le_tsum_norm hsumm.norm
    _ ≤ ∑' v : V, W * ‖f v * g v‖ := hsumm.norm.tsum_le_tsum (fun v ↦ by
          rw [mul_assoc, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (reversibilityWeight_pos h v).le]
          exact mul_le_mul_of_nonneg_right (reversibilityWeight_le_max h v) (norm_nonneg _))
        (hbase.mul_left W)
    _ = W * ∑' v : V, ‖f v * g v‖ := tsum_mul_left
    _ ≤ W * (‖f‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left (SimpleGraph.tsum_norm_mul_le_mul_norm f g) hW
    _ = W * ‖f‖ * ‖g‖ := by ring

private lemma wPair_add_right (h : G.IsSemiHomogeneousTree o qPlus qMinus) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] {f : V → ℂ} (hf : Memℓp f p) {g₁ g₂ : V → ℂ}
    (hg₁ : Memℓp g₁ q) (hg₂ : Memℓp g₂ q) :
    wPair h f (g₁ + g₂) = wPair h f g₁ + wPair h f g₂ := by
  simp only [wPair_def, Pi.add_apply, mul_add]
  exact (summable_wPair h hf hg₁).tsum_add (summable_wPair h hf hg₂)

private lemma wPair_smul_right (h : G.IsSemiHomogeneousTree o qPlus qMinus) (f g : V → ℂ)
    (c : ℂ) : wPair h f (c • g) = c * wPair h f g := by
  simp only [wPair_def, Pi.smul_apply, smul_eq_mul,
    show ∀ v, (reversibilityWeight h v : ℂ) * f v * (c * g v) =
      c * ((reversibilityWeight h v : ℂ) * f v * g v) by intro v; ring]
  exact tsum_mul_left

private lemma wPair_sum_right {ι : Type*} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (f : lp (fun _ : V ↦ ℂ) p) (s : Finset ι)
    (g : ι → lp (fun _ : V ↦ ℂ) q) :
    wPair h (f : V → ℂ) ((∑ i ∈ s, g i : lp (fun _ : V ↦ ℂ) q) : V → ℂ) =
      ∑ i ∈ s, wPair h (f : V → ℂ) (g i : V → ℂ) := by
  classical
  induction s using Finset.induction with
  | empty =>
      rw [Finset.sum_empty, lp.coeFn_zero, Finset.sum_empty, wPair_def]
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, lp.coeFn_add, Finset.sum_insert ha,
        wPair_add_right h (lp.memℓp f) (lp.memℓp (g a)) (lp.memℓp (∑ i ∈ s, g i)), ih]

private lemma wPair_single_right [DecidableEq V] (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (f : V → ℂ) (q : ℝ≥0∞) (u : V) (c : ℂ) :
    wPair h f (lp.single q u c) = (reversibilityWeight h u : ℂ) * f u * c := by
  rw [wPair_def, tsum_eq_single u]
  · simp [lp.single_apply]
  · intro v hv; simp [lp.single_apply, hv]

/-- Weighted transpose identity `wPair h (laplacianCLM h p f) g = wPair h f (laplacianCLM h q g)`
for all conjugate exponents `p, q ∈ [1, ∞]`. -/
theorem wPair_laplacianCLM (h : G.IsSemiHomogeneousTree o qPlus qMinus) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (f : lp (fun _ : V ↦ ℂ) p) (g : lp (fun _ : V ↦ ℂ) q) :
    wPair h (laplacianCLM h p f) g = wPair h f (laplacianCLM h q g) := by
  classical
  let c : ℝ := (Real.sqrt (((qPlus + 1 : ℕ) : ℝ) * ((qMinus + 1 : ℕ) : ℝ)))⁻¹
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hrow_eq : ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)] (x : lp (fun _ : V ↦ ℂ) r) (u : V),
      laplacianCLM h r x u * (reversibilityWeight h u : ℂ) =
        ∑ w ∈ G.neighborFinset u, (c : ℂ) * x w := fun {r} _ x u ↦ by
    rw [laplacianCLM_apply, laplacianAvg_def, mul_right_comm, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_comm ((G.degree u : ℝ)⁻¹),
      reversibilityWeight_mul_inv_degree h u, Finset.mul_sum]
  let φ : V × V → ℂ := fun pr ↦ if G.Adj pr.1 pr.2 then (c : ℂ) * f pr.2 * g pr.1 else 0
  have hrow : ∀ u : V, HasSum (fun w ↦ φ (u, w))
      ((reversibilityWeight h u : ℂ) * laplacianCLM h p f u * g u) := fun u ↦ by
    have heq : (∑ w ∈ G.neighborFinset u, φ (u, w)) =
        (reversibilityWeight h u : ℂ) * laplacianCLM h p f u * g u := by
      rw [show (reversibilityWeight h u : ℂ) * laplacianCLM h p f u * g u =
          (laplacianCLM h p f u * (reversibilityWeight h u : ℂ)) * g u by ring,
        hrow_eq f u, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      dsimp [φ]; rw [ite_eq_left ((mem_neighborFinset G u w).mp hw)]
    exact heq ▸ hasSum_sum_of_ne_finset_zero fun w hw ↦ by
      dsimp [φ]; exact ite_eq_right fun ha ↦ hw ((mem_neighborFinset G u w).mpr ha)
  let absf : lp (fun _ : V ↦ ℂ) p := ⟨fun w ↦ ((‖f w‖ : ℝ) : ℂ),
    Memℓp.mono (Memℓp.norm (lp.memℓp f)) fun _ ↦ by simp⟩
  have hholder := SimpleGraph.summable_norm_mul_of_holderConjugate (lp.memℓp g)
    (lp.memℓp (laplacianCLM h p absf))
  have hprod : Summable φ := by
    refine Summable.of_norm ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr
      ⟨fun u ↦ (hrow u).summable.norm,
        (hholder.mul_left (Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ))).of_nonneg_of_le
          (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun u ↦ ?_⟩)
    have hsn : (∑' w, ‖φ (u, w)‖) = ‖g u‖ * (c * ∑ w ∈ G.neighborFinset u, ‖f w‖) := by
      rw [tsum_eq_sum (s := G.neighborFinset u) fun w hw ↦ by
        dsimp [φ]; rw [ite_eq_right fun ha ↦ hw ((mem_neighborFinset G u w).mpr ha), norm_zero],
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      dsimp [φ]; rw [ite_eq_left ((mem_neighborFinset G u w).mp hw), norm_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg hc_nn]; ring
    have han : c * (∑ w ∈ G.neighborFinset u, ‖f w‖) =
        reversibilityWeight h u * ‖laplacianCLM h p absf u‖ := by
      have hn := congrArg norm (hrow_eq absf u)
      have hrhs : (∑ w ∈ G.neighborFinset u, (c : ℂ) * absf w) =
          ((c * ∑ w ∈ G.neighborFinset u, ‖f w‖ : ℝ) : ℂ) := by
        change (∑ w ∈ G.neighborFinset u, (c : ℂ) * ((‖f w‖ : ℝ) : ℂ)) = _
        push_cast; rw [Finset.mul_sum]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (reversibilityWeight_pos h u).le, hrhs,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc_nn
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))] at hn
      linarith
    rw [hsn, han, norm_mul, ← mul_assoc, mul_comm ‖g u‖, mul_assoc]
    exact mul_le_mul_of_nonneg_right (reversibilityWeight_le_max h u) (by positivity)
  have hcol : ∀ w : V, HasSum (fun u ↦ φ (u, w))
      ((reversibilityWeight h w : ℂ) * f w * laplacianCLM h q g w) := fun w ↦ by
    have heq : (∑ u ∈ G.neighborFinset w, φ (u, w)) =
        (reversibilityWeight h w : ℂ) * f w * laplacianCLM h q g w := by
      rw [show (reversibilityWeight h w : ℂ) * f w * laplacianCLM h q g w =
          f w * (laplacianCLM h q g w * (reversibilityWeight h w : ℂ)) by ring,
        hrow_eq g w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      dsimp [φ]; rw [ite_eq_left ((mem_neighborFinset G w u).mp hu).symm]; ring
    exact heq ▸ hasSum_sum_of_ne_finset_zero fun u hu ↦ by
      dsimp [φ]; exact ite_eq_right fun ha ↦ hu ((mem_neighborFinset G w u).mpr ha.symm)
  calc wPair h (laplacianCLM h p f) g
      = ∑' u : V, ∑' w : V, φ (u, w) := tsum_congr fun u ↦ (hrow u).tsum_eq.symm
    _ = ∑' z : V × V, φ z := (hprod.tsum_prod' fun u ↦ (hrow u).summable).symm
    _ = ∑' z : V × V, φ (Equiv.prodComm V V z) := ((Equiv.prodComm V V).tsum_eq φ).symm
    _ = ∑' w : V, ∑' u : V, φ (u, w) :=
        ((Equiv.prodComm V V).summable_iff.mpr hprod).tsum_prod' fun w ↦ (hcol w).summable
    _ = wPair h f (laplacianCLM h q g) := tsum_congr fun w ↦ (hcol w).tsum_eq

private lemma wPair_resolvent_eq (h : G.IsSemiHomogeneousTree o qPlus qMinus) {p q : ℝ≥0∞}
    [ENNReal.HolderConjugate p q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] (γ : ℂ)
    (f : lp (fun _ : V ↦ ℂ) p) (g : lp (fun _ : V ↦ ℂ) q) :
    wPair h ((algebraMap ℂ (lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p) γ -
        laplacianCLM h p) f) g =
      wPair h f ((algebraMap ℂ (lp (fun _ : V ↦ ℂ) q →L[ℂ] lp (fun _ : V ↦ ℂ) q) γ -
        laplacianCLM h q) g) := by
  have hl : wPair h ((algebraMap ℂ (lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p) γ -
        laplacianCLM h p) f) g = γ * wPair h f g - wPair h (laplacianCLM h p f) g := by
    have hsub : ∀ v : V, ((algebraMap ℂ (lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p) γ -
        laplacianCLM h p) f) v = γ * f v - laplacianCLM h p f v := fun _ ↦ rfl
    have ha : Summable fun v : V ↦ γ * ((reversibilityWeight h v : ℂ) * f v * g v) :=
      (summable_wPair h (lp.memℓp f) (lp.memℓp g)).mul_left γ
    have hb : Summable fun v : V ↦ (reversibilityWeight h v : ℂ) * laplacianCLM h p f v * g v :=
      summable_wPair h (lp.memℓp (laplacianCLM h p f)) (lp.memℓp g)
    calc wPair h ((algebraMap ℂ _ γ - laplacianCLM h p) f) g
        = ∑' v : V, (γ * ((reversibilityWeight h v : ℂ) * f v * g v) -
            (reversibilityWeight h v : ℂ) * laplacianCLM h p f v * g v) :=
            tsum_congr fun v ↦ by rw [hsub v]; ring
      _ = (∑' v : V, γ * ((reversibilityWeight h v : ℂ) * f v * g v)) -
            ∑' v : V, (reversibilityWeight h v : ℂ) * laplacianCLM h p f v * g v :=
            ha.tsum_sub hb
      _ = γ * wPair h f g - wPair h (laplacianCLM h p f) g := by rw [tsum_mul_left]; rfl
  have hr : wPair h f ((algebraMap ℂ (lp (fun _ : V ↦ ℂ) q →L[ℂ] lp (fun _ : V ↦ ℂ) q) γ -
        laplacianCLM h q) g) = γ * wPair h f g - wPair h f (laplacianCLM h q g) := by
    have hsub : ∀ v : V, ((algebraMap ℂ (lp (fun _ : V ↦ ℂ) q →L[ℂ] lp (fun _ : V ↦ ℂ) q) γ -
        laplacianCLM h q) g) v = γ * g v - laplacianCLM h q g v := fun _ ↦ rfl
    have ha : Summable fun v : V ↦ γ * ((reversibilityWeight h v : ℂ) * f v * g v) :=
      (summable_wPair h (lp.memℓp f) (lp.memℓp g)).mul_left γ
    have hb : Summable fun v : V ↦ (reversibilityWeight h v : ℂ) * f v * laplacianCLM h q g v :=
      summable_wPair h (lp.memℓp f) (lp.memℓp (laplacianCLM h q g))
    calc wPair h f ((algebraMap ℂ _ γ - laplacianCLM h q) g)
        = ∑' v : V, (γ * ((reversibilityWeight h v : ℂ) * f v * g v) -
            (reversibilityWeight h v : ℂ) * f v * laplacianCLM h q g v) :=
            tsum_congr fun v ↦ by rw [hsub v]; ring
      _ = (∑' v : V, γ * ((reversibilityWeight h v : ℂ) * f v * g v)) -
            ∑' v : V, (reversibilityWeight h v : ℂ) * f v * laplacianCLM h q g v :=
            ha.tsum_sub hb
      _ = γ * wPair h f g - wPair h f (laplacianCLM h q g) := by rw [tsum_mul_left]; rfl
  rw [hl, hr, wPair_laplacianCLM h f g]

private noncomputable def lpFinset [DecidableEq V] (q : ℝ≥0∞) (s : Finset V)
    (k : V → ℂ) : lp (fun _ : V ↦ ℂ) q :=
  ∑ v ∈ s, k v • lp.single q v 1

private lemma lpFinset_apply [DecidableEq V] (q : ℝ≥0∞) (s : Finset V)
    (k : V → ℂ) (w : V) :
    lpFinset q s k w = if w ∈ s then k w else 0 := by
  dsimp [lpFinset]; rw [lp.coeFn_sum]
  simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
    Pi.single_apply]
  by_cases hw : w ∈ s
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h,
      Finset.sum_eq_single w (fun v _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hw h)]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw, Finset.sum_eq_zero]
    intro v hv; have hne : w ≠ v := fun heq ↦ hw (heq ▸ hv); simp [hne]

private lemma norm_lpFinset_weighted_le [DecidableEq V]
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) (q : ℝ≥0∞) [Fact (1 ≤ q)] (s : Finset V)
    (k : V → ℂ) :
    ‖lpFinset q s (fun v ↦ (reversibilityWeight h v : ℂ)⁻¹ * k v)‖ ≤
      Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ) * ‖lpFinset q s k‖ := by
  let W := Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  let k_q := lpFinset q s (fun v ↦ (reversibilityWeight h v : ℂ)⁻¹ * k v)
  let k_lp := lpFinset q s k
  have hpt : ∀ w : V, ‖k_q w‖ ≤ W * ‖k_lp w‖ := fun w ↦ by
    dsimp [k_q, k_lp]; rw [lpFinset_apply, lpFinset_apply]
    by_cases hw : w ∈ s
    · rw [ite_eq_left_iff.mpr fun h0 ↦ absurd hw h0,
        ite_eq_left_iff.mpr fun h0 ↦ absurd hw h0, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (reversibilityWeight_pos h w).le]
      exact mul_le_mul_of_nonneg_right (reversibilityWeight_inv_le_max h w) (norm_nonneg (k w))
    · rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hw,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hw, norm_zero]
      exact mul_nonneg hW le_rfl
  rcases eq_or_ne q ∞ with rfl | hqtop
  · refine lp.norm_le_of_forall_le (mul_nonneg hW (norm_nonneg _)) fun w ↦ ?_
    exact (hpt w).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero k_lp w) hW)
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hqtop
    have hk_le : ∑' w : V, ‖k_q w‖ ^ q.toReal ≤ (W * ‖k_lp‖) ^ q.toReal := by
      have hsumm1 : Summable fun w : V ↦ ‖k_q w‖ ^ q.toReal :=
        (memℓp_gen_iff hq0).mp (lp.memℓp k_q)
      have hsumm2 : Summable fun w : V ↦ W ^ q.toReal * ‖k_lp w‖ ^ q.toReal :=
        ((memℓp_gen_iff hq0).mp (lp.memℓp k_lp)).mul_left _
      calc ∑' w : V, ‖k_q w‖ ^ q.toReal
          ≤ ∑' w : V, W ^ q.toReal * ‖k_lp w‖ ^ q.toReal :=
              hsumm1.tsum_le_tsum (fun w ↦ by
                rw [← Real.mul_rpow hW (norm_nonneg _)]
                exact Real.rpow_le_rpow (norm_nonneg _) (hpt w) hq0.le) hsumm2
        _ = W ^ q.toReal * ∑' w : V, ‖k_lp w‖ ^ q.toReal := tsum_mul_left
        _ = W ^ q.toReal * ‖k_lp‖ ^ q.toReal := by rw [lp.norm_rpow_eq_tsum hq0]
        _ = (W * ‖k_lp‖) ^ q.toReal := (Real.mul_rpow hW (norm_nonneg _)).symm
    exact lp.norm_le_of_tsum_le hq0 (mul_nonneg hW (norm_nonneg _)) hk_le

private lemma norm_lpFinset_eq_rpow [DecidableEq V] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hqtop : q ≠ ∞)
    (s : Finset V) (k : V → ℂ) :
    ‖lpFinset q s k‖ = (∑ v ∈ s, ‖k v‖ ^ q.toReal) ^ (q.toReal⁻¹) := by
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hqtop
  have htsum : ∑' v : V, ‖lpFinset q s k v‖ ^ q.toReal = ∑ v ∈ s, ‖k v‖ ^ q.toReal := by
    rw [tsum_eq_sum (s := s) fun v hv ↦ by
      rw [lpFinset_apply, ite_eq_right_iff.mpr fun hm ↦ absurd hm hv, norm_zero,
        Real.zero_rpow hq0.ne']]
    refine Finset.sum_congr rfl fun v hv ↦ by
      rw [lpFinset_apply, ite_eq_left_iff.mpr fun hm ↦ absurd hv hm]
  nth_rw 1 [← Real.rpow_one ‖lpFinset q s k‖]
  rw [← mul_inv_cancel₀ hq0.ne', Real.rpow_mul (norm_nonneg (lpFinset q s k)),
    lp.norm_rpow_eq_tsum hq0, htsum]

private lemma summable_tsum_le_of_finset {V : Type*} {g : V → ℝ} (hg : Summable g) {C : ℝ}
    (hbd : ∀ s : Finset V, ∑ v ∈ s, g v ≤ C) : ∑' v : V, g v ≤ C :=
  le_of_tendsto hg.hasSum (Filter.Eventually.of_forall hbd)

private lemma dualResolvent_memℓp_and_norm [DecidableEq V]
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (R : lp (fun _ : V ↦ ℂ) q →L[ℂ] lp (fun _ : V ↦ ℂ) q)
    (f : lp (fun _ : V ↦ ℂ) p) :
    let T_raw : V → ℂ := fun u ↦ (reversibilityWeight h u : ℂ)⁻¹ * wPair h f (R (lp.single q u 1))
    let M : ℝ := (Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ)) ^ 2 * ‖R‖
    ∃ hmem : Memℓp T_raw p,
      ‖(⟨T_raw, hmem⟩ : lp (fun _ : V ↦ ℂ) p)‖ ≤ M * ‖f‖ := by
  intro T_raw M
  let W := Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ)
  have hW : 0 ≤ W := Real.sqrt_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hpair_bd : ∀ (s : Finset V) (k : V → ℂ),
      ‖∑ v ∈ s, T_raw v * k v‖ ≤ M * ‖f‖ * ‖lpFinset q s k‖ := fun s k ↦ by
    let k_q := lpFinset q s (fun v ↦ (reversibilityWeight h v : ℂ)⁻¹ * k v)
    have hsum_eq : ∑ v ∈ s, T_raw v * k v = wPair h (f : V → ℂ) (R k_q : V → ℂ) := by
      have hterm : ∀ v ∈ s, T_raw v * k v =
          wPair h (f : V → ℂ) ((((reversibilityWeight h v : ℂ)⁻¹ * k v) •
            R (lp.single q v 1) : lp (fun _ : V ↦ ℂ) q) : V → ℂ) := fun v _ ↦ by
        rw [lp.coeFn_smul, wPair_smul_right]; dsimp [T_raw]; ring
      rw [Finset.sum_congr rfl hterm, ← wPair_sum_right h f s]
      congr 1; simp only [k_q, lpFinset, map_sum, map_smul]
    rw [hsum_eq]
    calc ‖wPair h f (R k_q)‖ ≤ W * ‖f‖ * ‖R k_q‖ := norm_wPair_le h f (R k_q)
      _ ≤ W * ‖f‖ * (‖R‖ * ‖k_q‖) :=
          mul_le_mul_of_nonneg_left (R.le_opNorm k_q) (by positivity)
      _ ≤ W * ‖f‖ * (‖R‖ * (W * ‖lpFinset q s k‖)) := by
          gcongr; exact norm_lpFinset_weighted_le h q s k
      _ = M * ‖f‖ * ‖lpFinset q s k‖ := by dsimp [M, W]; ring
  rcases eq_or_ne p ∞ with rfl | hptop
  · have hq1 : q = 1 := by
      have hc : (∞ : ℝ≥0∞)⁻¹ + q⁻¹ = 1 := ENNReal.holderConjugate_iff.mp ‹_›
      simpa using hc
    subst hq1
    have hpt : ∀ u : V, ‖T_raw u‖ ≤ M * ‖f‖ := fun u ↦ by
      have hbd := hpair_bd {u} (fun _ ↦ 1)
      have hnorm1 : ‖lpFinset 1 {u} (fun _ ↦ 1)‖ = 1 := by
        rw [norm_lpFinset_eq_rpow ENNReal.one_ne_top]
        simp [ENNReal.toReal_one]
      simpa [hnorm1] using hbd
    exact ⟨memℓp_infty ⟨M * ‖f‖, by rintro _ ⟨u, rfl⟩; exact hpt u⟩,
      lp.norm_le_of_forall_le (mul_nonneg hM (norm_nonneg _)) hpt⟩
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hptop
    rcases eq_or_ne p 1 with rfl | hp1
    · have hqtop : q = ∞ := by
        have hc : (1 : ℝ≥0∞)⁻¹ + q⁻¹ = 1 := ENNReal.holderConjugate_iff.mp ‹_›
        simpa using hc
      subst hqtop
      have hfin : ∀ s : Finset V, ∑ v ∈ s, ‖T_raw v‖ ^ (1 : ℝ≥0∞).toReal ≤ M * ‖f‖ := fun s ↦ by
        simp only [ENNReal.toReal_one, Real.rpow_one]
        let k : V → ℂ := fun v ↦
          if T_raw v = 0 then 0 else starRingEnd ℂ (T_raw v) / ((‖T_raw v‖ : ℝ) : ℂ)
        have hnorm_inf : ‖lpFinset ∞ s k‖ ≤ 1 := by
          refine lp.norm_le_of_forall_le zero_le_one fun w ↦ ?_
          rw [lpFinset_apply]; split_ifs with hw
          · dsimp [k]; split_ifs with h0
            · simp
            · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
                RCLike.norm_conj, div_self (norm_ne_zero_iff.mpr h0)]
          · simp
        have hsum_real : ∑ v ∈ s, T_raw v * k v = ((∑ v ∈ s, ‖T_raw v‖ : ℝ) : ℂ) := by
          push_cast; refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp [k]; split_ifs with h0
          · simp [h0]
          · rw [mul_div_assoc', Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
            push_cast
            have hn0 : ((‖T_raw v‖ : ℝ) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
            field_simp [hn0]
        have hbd := hpair_bd s k
        rw [hsum_real, Complex.norm_real,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] at hbd
        exact hbd.trans (mul_le_of_le_one_right (by positivity) hnorm_inf)
      have hmem := (memℓp_gen_iff'' hp0).mpr ⟨M * ‖f‖, mul_nonneg hM (norm_nonneg _), hfin⟩
      have hsumm := (memℓp_gen_iff hp0).mp hmem
      have htsum_le : ∑' v : V, ‖T_raw v‖ ^ (1 : ℝ≥0∞).toReal ≤ M * ‖f‖ :=
        summable_tsum_le_of_finset hsumm hfin
      exact ⟨hmem, lp.norm_le_of_tsum_le hp0 (mul_nonneg hM (norm_nonneg _))
        (by simpa [ENNReal.toReal_one, Real.rpow_one] using htsum_le)⟩
    · have hqtop : q ≠ ∞ := by
        rintro rfl
        have hc : p⁻¹ + (∞ : ℝ≥0∞)⁻¹ = 1 := ENNReal.holderConjugate_iff.mp ‹_›
        simp only [ENNReal.inv_top, add_zero, ENNReal.inv_eq_one] at hc
        exact hp1 hc
      have hreal := ENNReal.HolderConjugate.toReal_of_ne_top hptop hqtop
      have hinv_sum : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by simpa using hreal.inv_add_inv_eq_inv
      have hp_gt1 : 1 < p.toReal := by simpa using hreal.lt
      have hq_gt1 : 1 < q.toReal := by simpa using hreal.symm.lt
      have hpq_exp : (p.toReal - 1) * q.toReal = p.toReal := by
        have hpne : p.toReal ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
        have hqne : q.toReal ≠ 0 := (zero_lt_one.trans hq_gt1).ne'
        field_simp [hpne, hqne] at hinv_sum ⊢; linarith
      have hfin : ∀ s : Finset V, ∑ v ∈ s, ‖T_raw v‖ ^ p.toReal ≤ (M * ‖f‖) ^ p.toReal :=
        fun s ↦ by
          set S : ℝ := ∑ v ∈ s, ‖T_raw v‖ ^ p.toReal
          have hS_nn : 0 ≤ S :=
            Finset.sum_nonneg fun v _ ↦ Real.rpow_nonneg (norm_nonneg (T_raw v)) p.toReal
          rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
          · rw [← hS0]; positivity
          · let k : V → ℂ := fun v ↦
              if T_raw v = 0 then 0
              else ((‖T_raw v‖ ^ (p.toReal - 2) : ℝ) : ℂ) * starRingEnd ℂ (T_raw v)
            have hk_norm : ∀ v : V, ‖k v‖ ^ q.toReal = ‖T_raw v‖ ^ p.toReal := fun v ↦ by
              dsimp [k]; split_ifs with h0
              · rw [h0, norm_zero, Real.zero_rpow (zero_lt_one.trans hq_gt1).ne',
                  Real.zero_rpow hp0.ne']
              · have hnv : 0 < ‖T_raw v‖ := norm_pos_iff.mpr h0
                rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnv.le _),
                  RCLike.norm_conj, show ‖T_raw v‖ ^ (p.toReal - 2) * ‖T_raw v‖ =
                    ‖T_raw v‖ ^ (p.toReal - 1) by
                    nth_rw 2 [← Real.rpow_one ‖T_raw v‖]
                    rw [← Real.rpow_add hnv]; congr 1; ring,
                  ← Real.rpow_mul hnv.le, hpq_exp]
            have hnorm_q : ‖lpFinset q s k‖ = S ^ (q.toReal⁻¹) := by
              rw [norm_lpFinset_eq_rpow hqtop, Finset.sum_congr rfl fun v _ ↦ hk_norm v]
            have hsum_eq : ∑ v ∈ s, T_raw v * k v = (S : ℂ) := by
              push_cast [S]; refine Finset.sum_congr rfl fun v _ ↦ ?_
              dsimp [k]; split_ifs with h0
              · rw [h0, zero_mul, norm_zero, Real.zero_rpow hp0.ne', Complex.ofReal_zero]
              · have hnv : 0 < ‖T_raw v‖ := norm_pos_iff.mpr h0
                rw [show T_raw v * (((‖T_raw v‖ ^ (p.toReal - 2) : ℝ) : ℂ) *
                      starRingEnd ℂ (T_raw v)) =
                    ((‖T_raw v‖ ^ (p.toReal - 2) : ℝ) : ℂ) *
                      (T_raw v * starRingEnd ℂ (T_raw v)) by ring,
                  Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  ← Complex.ofReal_mul, ← Real.rpow_natCast ‖T_raw v‖ 2, ← Real.rpow_add hnv]
                congr 2; push_cast; ring
            have hbd := hpair_bd s k
            rw [hsum_eq, Complex.norm_real, Real.norm_of_nonneg hS_pos.le, hnorm_q] at hbd
            have hSp : S ^ (p.toReal⁻¹) ≤ M * ‖f‖ := by
              have hS_pow : S = S ^ (p.toReal⁻¹) * S ^ (q.toReal⁻¹) := by
                rw [← Real.rpow_add hS_pos, hinv_sum, Real.rpow_one]
              have hS_q_pos : 0 < S ^ (q.toReal⁻¹) := Real.rpow_pos_of_pos hS_pos _
              nlinarith
            calc S = (S ^ (p.toReal⁻¹)) ^ p.toReal := by
                  rw [← Real.rpow_mul hS_pos.le, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
              _ ≤ (M * ‖f‖) ^ p.toReal :=
                  Real.rpow_le_rpow (Real.rpow_nonneg hS_pos.le _) hSp hp0.le
      have hmem := (memℓp_gen_iff'' hp0).mpr ⟨(M * ‖f‖) ^ p.toReal, by positivity, hfin⟩
      have hsumm := (memℓp_gen_iff hp0).mp hmem
      exact ⟨hmem, lp.norm_le_of_tsum_le hp0 (mul_nonneg hM (norm_nonneg _))
        (summable_tsum_le_of_finset hsumm hfin)⟩

private noncomputable def dualResolventCLM [DecidableEq V]
    (h : G.IsSemiHomogeneousTree o qPlus qMinus) {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q]
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (R : lp (fun _ : V ↦ ℂ) q →L[ℂ] lp (fun _ : V ↦ ℂ) q) :
    lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun u ↦ (reversibilityWeight h u : ℂ)⁻¹ * wPair h f (R (lp.single q u 1)),
        (dualResolvent_memℓp_and_norm h R f).1⟩
      map_add' := fun f g ↦ by
        ext u
        change (reversibilityWeight h u : ℂ)⁻¹ *
            wPair h ((f + g : lp _ p) : V → ℂ) (R (lp.single q u 1)) =
          (reversibilityWeight h u : ℂ)⁻¹ * wPair h (f : V → ℂ) (R (lp.single q u 1)) +
            (reversibilityWeight h u : ℂ)⁻¹ * wPair h (g : V → ℂ) (R (lp.single q u 1))
        have hadd : wPair h ((f : V → ℂ) + (g : V → ℂ)) (R (lp.single q u 1)) =
            wPair h (f : V → ℂ) (R (lp.single q u 1)) +
              wPair h (g : V → ℂ) (R (lp.single q u 1)) := by
          simp only [wPair_def, Pi.add_apply,
            show ∀ v, (reversibilityWeight h v : ℂ) * (f v + g v) * R (lp.single q u 1) v =
              (reversibilityWeight h v : ℂ) * f v * R (lp.single q u 1) v +
                (reversibilityWeight h v : ℂ) * g v * R (lp.single q u 1) v by intro v; ring]
          exact (summable_wPair h (lp.memℓp f) (lp.memℓp (R (lp.single q u 1)))).tsum_add
            (summable_wPair h (lp.memℓp g) (lp.memℓp (R (lp.single q u 1))))
        rw [lp.coeFn_add, hadd]; ring
      map_smul' := fun c f ↦ by
        ext u
        change (reversibilityWeight h u : ℂ)⁻¹ * wPair h ((c • f : lp _ p) : V → ℂ)
            (R (lp.single q u 1)) =
          c * ((reversibilityWeight h u : ℂ)⁻¹ * wPair h (f : V → ℂ) (R (lp.single q u 1)))
        have hsm : wPair h (c • (f : V → ℂ)) (R (lp.single q u 1)) =
            c * wPair h (f : V → ℂ) (R (lp.single q u 1)) := by
          simp only [wPair_def, Pi.smul_apply, smul_eq_mul,
            show ∀ v, (reversibilityWeight h v : ℂ) * (c * f v) * R (lp.single q u 1) v =
              c * ((reversibilityWeight h v : ℂ) * f v * R (lp.single q u 1) v) by intro v; ring]
          exact tsum_mul_left
        rw [lp.coeFn_smul, hsm]; ring }
    ((Real.sqrt ((max qPlus qMinus + 1 : ℕ) : ℝ)) ^ 2 * ‖R‖)
    (fun f ↦ (dualResolvent_memℓp_and_norm h R f).2)

/-- Hölder spectral inclusion `spectrum ℂ (laplacianCLM h p) ⊆ spectrum ℂ (laplacianCLM h q)`
for conjugate exponents `[ENNReal.HolderConjugate p q]`. -/
theorem spectrum_laplacianCLM_subset_holderConjugate (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p q : ℝ≥0∞) [ENNReal.HolderConjugate p q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    spectrum ℂ (laplacianCLM h p) ⊆ spectrum ℂ (laplacianCLM h q) := by
  classical
  intro γ hγ; by_contra hnot
  have hUnit : IsUnit
      (algebraMap ℂ (lp (fun _ : V ↦ ℂ) q →L[ℂ] lp (fun _ : V ↦ ℂ) q) γ - laplacianCLM h q) :=
    not_not.mp (mt spectrum.mem_iff.mpr hnot)
  let U := hUnit.unit
  let R : lp (fun _ : V ↦ ℂ) q →L[ℂ] lp (fun _ : V ↦ ℂ) q := (U⁻¹ : _).val
  let T : lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p := dualResolventCLM h R
  let A_p := algebraMap ℂ (lp (fun _ : V ↦ ℂ) p →L[ℂ] lp (fun _ : V ↦ ℂ) p) γ - laplacianCLM h p
  let A_q := algebraMap ℂ (lp (fun _ : V ↦ ℂ) q →L[ℂ] lp (fun _ : V ↦ ℂ) q) γ - laplacianCLM h q
  have hUR : A_q ∘L R = ContinuousLinearMap.id ℂ _ := by
    change A_q * R = 1; dsimp [A_q]; rw [← hUnit.unit_spec]; exact U.mul_inv
  have hRU : R ∘L A_q = ContinuousLinearMap.id ℂ _ := by
    change R * A_q = 1; dsimp [A_q]; rw [← hUnit.unit_spec]; exact U.inv_mul
  have hm_ne : ∀ u : V, (reversibilityWeight h u : ℂ) ≠ 0 := fun u ↦
    Complex.ofReal_ne_zero.mpr (reversibilityWeight_pos h u).ne'
  have hleft : T ∘L A_p = ContinuousLinearMap.id ℂ _ := by
    ext f u
    change (reversibilityWeight h u : ℂ)⁻¹ * wPair h (A_p f) (R (lp.single q u 1)) = f u
    rw [wPair_resolvent_eq h γ f (R (lp.single q u 1)),
      show A_q (R (lp.single q u 1)) = (A_q ∘L R) (lp.single q u 1) from rfl, hUR,
      ContinuousLinearMap.id_apply, wPair_single_right, mul_one,
      inv_mul_cancel_left₀ (hm_ne u)]
  have hright : A_p ∘L T = ContinuousLinearMap.id ℂ _ := by
    ext f u
    have hpt1 : A_p (T f) u = (reversibilityWeight h u : ℂ)⁻¹ *
        wPair h (A_p (T f)) (lp.single q u 1) := by
      rw [wPair_single_right, mul_one, inv_mul_cancel_left₀ (hm_ne u)]
    let z : lp (fun _ : V ↦ ℂ) q := A_q (lp.single q u (1 : ℂ))
    let s : Finset V := insert u (G.neighborFinset u)
    have hz_supp : ∀ w ∉ s, z w = 0 := fun w hw ↦ by
      simp only [s, Finset.mem_insert, mem_neighborFinset, not_or] at hw
      have hwu : w ≠ u := hw.1
      have hwn : ¬ G.Adj u w := hw.2
      dsimp [z, A_q]
      rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
        one_apply_eq_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, laplacianCLM_apply,
        lp.single_apply, Pi.single_eq_of_ne hwu, mul_zero, zero_sub, neg_eq_zero,
        laplacianAvg_def, Finset.sum_eq_zero, mul_zero]
      intro v hv; have hvu : v ≠ u := by
        intro heq; subst heq; exact hwn ((mem_neighborFinset G w v).mp hv).symm
      rw [lp.single_apply, Pi.single_eq_of_ne hvu]
    have hz_eq : z = ∑ w ∈ s, z w • lp.single q w 1 := by
      ext x; rw [lp.coeFn_sum]
      simp only [Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.single_apply,
        Pi.single_apply]
      by_cases hx : x ∈ s
      · rw [Finset.sum_eq_single x (fun w _ hne ↦ by simp [hne.symm]) (fun h ↦ absurd hx h)]
        simp
      · rw [hz_supp x hx, Finset.sum_eq_zero]
        intro w hw; have hne : x ≠ w := fun heq ↦ hx (heq ▸ hw); simp [hne]
    have hwp : wPair h (T f : V → ℂ) (z : V → ℂ) = wPair h (f : V → ℂ) (R z : V → ℂ) := by
      conv_lhs => rw [hz_eq]
      rw [wPair_sum_right h (T f) s]
      have hterm : ∀ w ∈ s, wPair h (T f : V → ℂ) ((z w • lp.single q w 1 : lp _ q) : V → ℂ) =
          wPair h (f : V → ℂ) ((z w • R (lp.single q w 1) : lp _ q) : V → ℂ) := fun w _ ↦ by
        rw [lp.coeFn_smul, lp.coeFn_smul, wPair_smul_right, wPair_smul_right,
          wPair_single_right, mul_one]
        change z w * ((reversibilityWeight h w : ℂ) * ((reversibilityWeight h w : ℂ)⁻¹ *
          wPair h f (R (lp.single q w 1)))) = _
        rw [mul_inv_cancel_left₀ (hm_ne w)]
      rw [Finset.sum_congr rfl hterm, ← wPair_sum_right h f s]
      congr 1; conv_rhs => rw [hz_eq]
      simp only [map_sum, map_smul]
    change A_p (T f) u = f u
    rw [hpt1, wPair_resolvent_eq h γ (T f) (lp.single q u 1), hwp,
      show R z = (R ∘L A_q) (lp.single q u 1) from rfl, hRU, ContinuousLinearMap.id_apply,
      wPair_single_right, mul_one, inv_mul_cancel_left₀ (hm_ne u)]
  exact (spectrum.mem_iff.mp hγ) ⟨⟨A_p, T, hright, hleft⟩, rfl⟩

/-- Exact Hölder spectral duality `spectrum ℂ (laplacianCLM h p) = spectrum ℂ (laplacianCLM h q)`
(`rem:reversible`, `theo:the_spectrum_of_M1`). -/
theorem spectrum_laplacianCLM_eq_holderConjugate (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (p q : ℝ≥0∞) [ENNReal.HolderConjugate p q] [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    spectrum ℂ (laplacianCLM h p) = spectrum ℂ (laplacianCLM h q) :=
  le_antisymm (spectrum_laplacianCLM_subset_holderConjugate h p q)
    (spectrum_laplacianCLM_subset_holderConjugate h q p)

end HolderDuality

end Papers.arxiv_2208_00910
