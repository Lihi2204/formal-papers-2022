module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08643.Defs
public import Papers.arxiv_2202_08643.VolovikBandIntegrals
public import Papers.arxiv_2202_08643.VolovikFaceLimits
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2202_08643.CoordCalculus
import Papers.arxiv_2202_08643.VolovikBoxCalculus
import Papers.arxiv_2202_08643.VolovikChernSimons
import Papers.arxiv_2202_08643.VolovikCobordism
import Papers.arxiv_2202_08643.VolovikResolventAlgebra
import Papers.arxiv_2202_08643.VolovikSpectralAsymmetry

/-!
# Volovik Bulk-Edge Correspondence and Mode-Counting Theorems

Building on `VolovikResolventAlgebra`, `VolovikCobordism`, and `VolovikFaceLimits`, this module
formalizes the Volovik bulk-edge correspondence theorems (`spectralAsymmetry_eq_nuBar_diff`,
`interfaceModeCount_eq_chern_diff`) and a concrete $N = 2$ joint-hypothesis witness with an
interior gap closing from Section VI of S. A. R. Horsley,
*Tutorial: Topology, waves, and the refractive index* (`arXiv:2202.08643v1`), under standard Lean
axioms.

## Main declarations

* `spectralAsymmetry_eq_nuBar_diff`, `interfaceModeCount_eq_chern_diff`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VI (, lines 542–603):
* , ,
  : `spectralAsymmetry_eq_nuBar_diff`,
  `interfaceModeCount_eq_chern_diff`.

## Formalization Notes

1. In  (line 545), inserting $\partial_\lambda (L - i\lambda I) =
   -i I$ multiplies the trace by $+i$, changing $\mathrm{Im}\,\mathrm{tr}[\cdots]$ to
   $-\mathrm{Re}\,\mathrm{tr}[\cdots]$; on $L(X, k_x) = X\sigma_x + k_x\sigma_y + m\sigma_z$
   ($m \neq 0$), the literal imaginary part vanishes identically whereas line 544 and the repaired
   $-\mathrm{Re}$ integral equal $\frac{1}{2}\mathrm{sign}(m) \neq 0$ (verified in
   `VolovikSpectralAsymmetry.lean`).
2. In  (line 565), $\frac{i}{24\pi^2}\mathrm{Im}\oint$ has an
   extraneous factor of $i$; the real prefactor $\frac{1}{24\pi^2}$ matches line 576 and
   `firstOrderGreen_trace_im_eq_cubic_connection` (`VolovikResolventAlgebra.lean`).
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter Electromagnetism
open scoped Matrix Topology

/-! ### Volovik Bulk-Edge Correspondence Theorems -/

private lemma mem_uIcc_split3 {x a b c d : ℝ} (hx : x ∈ Set.uIcc a d) :
    x ∈ Set.uIcc a b ∨ x ∈ Set.uIcc b c ∨ x ∈ Set.uIcc c d := by
  rcases Set.mem_uIcc.mp hx with ⟨hax, hxd⟩ | ⟨hdx, hxa⟩
  · by_cases hxb : x ≤ b
    · exact Or.inl (Set.mem_uIcc.mpr (Or.inl ⟨hax, hxb⟩))
    · by_cases hxc : x ≤ c
      · exact Or.inr (Or.inl (Set.mem_uIcc.mpr (Or.inl ⟨le_of_not_ge hxb, hxc⟩)))
      · exact Or.inr (Or.inr (Set.mem_uIcc.mpr (Or.inl ⟨le_of_not_ge hxc, hxd⟩)))
  · by_cases hbx : b ≤ x
    · exact Or.inl (Set.mem_uIcc.mpr (Or.inr ⟨hbx, hxa⟩))
    · by_cases hcx : c ≤ x
      · exact Or.inr (Or.inl (Set.mem_uIcc.mpr (Or.inr ⟨hcx, le_of_not_ge hbx⟩)))
      · exact Or.inr (Or.inr (Set.mem_uIcc.mpr (Or.inr ⟨hdx, le_of_not_ge hcx⟩)))

/-- Volovik bulk-edge correspondence (Eq. 50 of `topology-book.tex`): the change in integrated
first-order spectral asymmetry $\nu(K) - \nu(-K)$ across an inhomogeneous slab $[X_-, X_+]$ equals
the difference $\bar{\nu}(X_{A'}) - \bar{\nu}(X_A)$ of occupied-band asymptotic first Chern numbers
on the two gapped asymptotic media $A'$ and $A$. -/
theorem spectralAsymmetry_eq_nuBar_diff {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ)
    (X_minus X_A' X_A X_plus kx₀ kx₁ k₀ K k₁ : ℝ)
    (eigA' eigA : ℝ → ℝ → Fin N → ℝ) (vA' vA : ℝ → ℝ → Fin N → Fin N → ℂ)
    (h1 : ∀ p ∈ (Set.uIcc X_minus X_A' ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K,
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (L ![p.1.1, p.1.2, p.2]).det ≠ 0)
    (h2 : ∀ p ∈ (Set.uIcc X_A X_plus ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K,
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (L ![p.1.1, p.1.2, p.2]).det ≠ 0)
    (h3 : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc k₀ (-K),
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (L ![p.1.1, p.1.2, p.2]).det ≠ 0)
    (h4 : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc K k₁,
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (L ![p.1.1, p.1.2, p.2]).det ≠ 0)
    (hcore : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K,
      (∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian)
    (hkx_wall : ∀ c ∈ ({kx₀, kx₁} : Set ℝ), ∀ X ∈ Set.uIcc X_A' X_A, ∀ k ∈ Set.uIcc (-K) K,
      (L ![X, c, k]).det ≠ 0)
    (hper_kx_slab : ∀ X ∈ Set.uIcc X_minus X_plus, ∀ k ∈ Set.uIcc (-K) K,
      (fun q : Vec3R ↦ L (q + ![0, kx₁ - kx₀, 0])) =ᶠ[𝓝 ![X, kx₀, k]] L)
    (hper_kx_asymp : ∀ X ∈ Set.uIcc X_A' X_A, ∀ k ∈ Set.uIcc k₀ k₁,
      (fun q : Vec3R ↦ L (q + ![0, kx₁ - kx₀, 0])) =ᶠ[𝓝 ![X, kx₀, k]] L)
    (hper_k : ∀ X ∈ Set.uIcc X_A' X_A, ∀ kx ∈ Set.uIcc kx₀ kx₁,
      (fun q : Vec3R ↦ L (q + ![0, 0, k₁ - k₀])) =ᶠ[𝓝 ![X, kx, k₀]] L)
    (hX_deriv_k : ∀ c ∈ ({X_minus, X_plus} : Set ℝ), ∀ kx ∈ Set.uIcc kx₀ kx₁,
      ∀ k ∈ Set.uIcc (-K) K, matCoordDeriv 2 L ![c, kx, k] = 0)
    (heigA'_ortho : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, hermitianInner (vA' p.1 p.2 m) (vA' p.1 p.2 n) = if m = n then 1 else 0)
    (heigA'_eig : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ n : Fin N, L ![X_A', p.1, p.2] *ᵥ vA' p.1 p.2 n =
        (eigA' p.1 p.2 n : ℂ) • vA' p.1 p.2 n)
    (heigA'_dist : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, m ≠ n → eigA' p.1 p.2 m ≠ eigA' p.1 p.2 n)
    (heigA'_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ eigA' p.1 p.2 n) (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (hcurvA'_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ (bandOperatorCurvature (eigA' p.1 p.2) (vA' p.1 p.2)
        (matCoordDeriv 1 L ![X_A', p.1, p.2]) (matCoordDeriv 2 L ![X_A', p.1, p.2]) n).re)
        (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (heigA_ortho : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, hermitianInner (vA p.1 p.2 m) (vA p.1 p.2 n) = if m = n then 1 else 0)
    (heigA_eig : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ n : Fin N, L ![X_A, p.1, p.2] *ᵥ vA p.1 p.2 n =
        (eigA p.1 p.2 n : ℂ) • vA p.1 p.2 n)
    (heigA_dist : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, m ≠ n → eigA p.1 p.2 m ≠ eigA p.1 p.2 n)
    (heigA_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ eigA p.1 p.2 n) (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (hcurvA_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ (bandOperatorCurvature (eigA p.1 p.2) (vA p.1 p.2)
        (matCoordDeriv 1 L ![X_A, p.1, p.2]) (matCoordDeriv 2 L ![X_A, p.1, p.2]) n).re)
        (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁)) :
    spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ K -
        spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ (-K) =
      (∑ n : Fin N,
          if eigA' kx₀ k₀ n < 0 then operatorBandChern L eigA' vA' X_A' kx₀ kx₁ k₀ k₁ n else 0) -
        (∑ n : Fin N,
          if eigA kx₀ k₀ n < 0 then operatorBandChern L eigA vA X_A kx₀ kx₁ k₀ k₁ n else 0) := by
  let J := resolventChernSimonsCurrent (operatorResolventInv L)
    (fun y ↦ (operatorResolventInv L y)⁻¹)
  have houter_reg : ∀ (u₁ v₁ u₃ v₃ : ℝ),
      (∀ p ∈ (Set.uIcc u₁ v₁ ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc u₃ v₃,
        (∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
        (L ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (L ![p.1.1, p.1.2, p.2]).det ≠ 0) →
      ∀ Λ : ℝ, (∀ i : Fin 4, ∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc u₁ v₁ →
          x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc u₃ v₃ → ContDiffAt ℝ 1 (J i) x) ∧
        (∀ x : Vec4R, x 0 ∈ Set.uIcc (-Λ) Λ → x 1 ∈ Set.uIcc u₁ v₁ →
          x 2 ∈ Set.uIcc kx₀ kx₁ → x 3 ∈ Set.uIcc u₃ v₃ → ∑ i : Fin 4, coordDeriv i (J i) x = 0) :=
    fun u₁ v₁ u₃ v₃ hR _ ↦ by
      have hdet4 : ∀ x : Vec4R, x 1 ∈ Set.uIcc u₁ v₁ → x 2 ∈ Set.uIcc kx₀ kx₁ →
          x 3 ∈ Set.uIcc u₃ v₃ → (operatorResolventInv L x).det ≠ 0 := fun x hx1 hx2 hx3 ↦ by
        obtain ⟨_, hH, hd⟩ := hR ((x 1, x 2), x 3) ⟨⟨hx1, hx2⟩, hx3⟩
        by_cases h0 : x 0 = 0
        · have hM0 : operatorResolventInv L x = L ![x 1, x 2, x 3] := by
            simp [operatorResolventInv_apply, h0]
          rw [hM0]; exact hd
        · have hq : x = ![x 0, x 1, x 2, x 3] := by ext m; fin_cases m <;> rfl
          rw [hq]; exact hermitian_operatorResolventInv_det_ne_zero hH h0
      refine ⟨fun i x _ h1 h2 h3 ↦ contDiffAt_resolventChernSimonsCurrent_inv
          (hR ((x 1, x 2), x 3) ⟨⟨h1, h2⟩, h3⟩).1 (hdet4 x h1 h2 h3) i,
        fun x _ h1 h2 h3 ↦ div_resolventChernSimonsCurrent_inv_eq_zero
          (hR ((x 1, x 2), x 3) ⟨⟨h1, h2⟩, h3⟩).1 (hdet4 x h1 h2 h3)⟩
  have hR1 := houter_reg X_minus X_A' (-K) K h1
  have hR2 := houter_reg X_A X_plus (-K) K h2
  have hR3 := houter_reg X_A' X_A k₀ (-K) h3
  have hR4 := houter_reg X_A' X_A K k₁ h4
  have hcore_L : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2] := fun p hp ↦ (hcore p hp).1
  have hcore_H : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K,
      (L ![p.1.1, p.1.2, p.2]).IsHermitian := fun p hp ↦ (hcore p hp).2
  have hslab_LH : ∀ p ∈ (Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K,
      (∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian := fun p hp ↦ by
    rcases mem_uIcc_split3 hp.1.1 with hx | hx | hx
    · exact ⟨fun a b ↦ ((h1 ((p.1.1, p.1.2), p.2) ⟨⟨hx, hp.1.2⟩, hp.2⟩).1 a b).of_le
        (by norm_num), (h1 ((p.1.1, p.1.2), p.2) ⟨⟨hx, hp.1.2⟩, hp.2⟩).2.1⟩
    · exact hcore ((p.1.1, p.1.2), p.2) ⟨⟨hx, hp.1.2⟩, hp.2⟩
    · exact ⟨fun a b ↦ ((h2 ((p.1.1, p.1.2), p.2) ⟨⟨hx, hp.1.2⟩, hp.2⟩).1 a b).of_le
        (by norm_num), (h2 ((p.1.1, p.1.2), p.2) ⟨⟨hx, hp.1.2⟩, hp.2⟩).2.1⟩
  have hBk_wall_det : ∀ c ∈ ({-K, K} : Set ℝ),
      ∀ p ∈ Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁, (L ![p.1, p.2, c]).det ≠ 0 := by
    intro c hc p hp
    rcases mem_uIcc_split3 hp.1 with hx | hx | hx
    · have hcK : c ∈ Set.uIcc (-K) K :=
        hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
      exact (h1 ((p.1, p.2), c) ⟨⟨hx, hp.2⟩, hcK⟩).2.2
    · rcases hc with hK | hK
      · rw [hK]; exact (h3 ((p.1, p.2), -K) ⟨⟨hx, hp.2⟩, Set.right_mem_uIcc⟩).2.2
      · rw [hK]; exact (h4 ((p.1, p.2), K) ⟨⟨hx, hp.2⟩, Set.left_mem_uIcc⟩).2.2
    · have hcK : c ∈ Set.uIcc (-K) K :=
        hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
      exact (h2 ((p.1, p.2), c) ⟨⟨hx, hp.2⟩, hcK⟩).2.2
  have hBk_wall_L : ∀ c ∈ ({-K, K} : Set ℝ),
      ∀ p ∈ Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁,
        ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1, p.2, c] := fun c hc p hp ↦
    (hslab_LH ((p.1, p.2), c) ⟨hp, hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc)
      (fun e ↦ e ▸ Set.right_mem_uIcc)⟩).1
  have hBk_wall_H : ∀ c ∈ ({-K, K} : Set ℝ),
      ∀ p ∈ Set.uIcc X_minus X_plus ×ˢ Set.uIcc kx₀ kx₁,
        (L ![p.1, p.2, c]).IsHermitian := fun c hc p hp ↦
    (hslab_LH ((p.1, p.2), c) ⟨hp, hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc)
      (fun e ↦ e ▸ Set.right_mem_uIcc)⟩).2
  have hBX_L : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc k₀ k₁,
      ∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2] := fun p hp a b ↦ by
    rcases mem_uIcc_split3 hp.2 with hk | hk | hk
    · exact ((h3 ((p.1.1, p.1.2), p.2) ⟨hp.1, hk⟩).1 a b).of_le (by norm_num)
    · exact hcore_L ((p.1.1, p.1.2), p.2) ⟨hp.1, hk⟩ a b
    · exact ((h4 ((p.1.1, p.1.2), p.2) ⟨hp.1, hk⟩).1 a b).of_le (by norm_num)
  have hBX_H : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc k₀ k₁,
      (L ![p.1.1, p.1.2, p.2]).IsHermitian := fun p hp ↦ by
    rcases mem_uIcc_split3 hp.2 with hk | hk | hk
    · exact (h3 ((p.1.1, p.1.2), p.2) ⟨hp.1, hk⟩).2.1
    · exact hcore_H ((p.1.1, p.1.2), p.2) ⟨hp.1, hk⟩
    · exact (h4 ((p.1.1, p.1.2), p.2) ⟨hp.1, hk⟩).2.1
  have hX_wall_all : ∀ {X₀ : ℝ}, X₀ = X_A' ∨ X₀ = X_A →
      ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
        (∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![X₀, p.1, p.2]) ∧
        (L ![X₀, p.1, p.2]).IsHermitian ∧ (L ![X₀, p.1, p.2]).det ≠ 0 := by
    intro X₀ hX₀ p hp
    have hmemA : X₀ ∈ Set.uIcc X_A' X_A :=
      hX₀.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
    refine ⟨hBX_L ((X₀, p.1), p.2) ⟨⟨hmemA, hp.1⟩, hp.2⟩,
      hBX_H ((X₀, p.1), p.2) ⟨⟨hmemA, hp.1⟩, hp.2⟩, ?_⟩
    rcases mem_uIcc_split3 hp.2 with hk | hk | hk
    · exact (h3 ((X₀, p.1), p.2) ⟨⟨hmemA, hp.1⟩, hk⟩).2.2
    · rcases hX₀ with hX₀ | hX₀
      · rw [hX₀]; exact (h1 ((X_A', p.1), p.2) ⟨⟨Set.right_mem_uIcc, hp.1⟩, hk⟩).2.2
      · rw [hX₀]; exact (h2 ((X_A, p.1), p.2) ⟨⟨Set.left_mem_uIcc, hp.1⟩, hk⟩).2.2
    · exact (h4 ((X₀, p.1), p.2) ⟨⟨hmemA, hp.1⟩, hk⟩).2.2
  have hcob_ev : ∀ᶠ Λ : ℝ in atTop,
      boxFlux4D J (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K =
        boxFlux4D J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Λ hΛ
    have hm0 : ∀ c ∈ ({-Λ, Λ} : Set ℝ), ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ J 0 ![c, p.1.1, p.1.2, p.2])
        ((Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K) := fun c hc p hp ↦ by
      have hc0 : c ≠ 0 := by
        rcases hc with rfl | rfl <;> linarith
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![c, q.1.1, q.1.2, q.2]) :=
        continuous_pi fun m ↦ by
          fin_cases m <;> [exact continuous_const; exact continuous_fst.fst;
            exact continuous_fst.snd; exact continuous_snd]
      have hqx : ![(![c, p.1.1, p.1.2, p.2] 1), (![c, p.1.1, p.1.2, p.2] 2),
          (![c, p.1.1, p.1.2, p.2] 3)] = ![p.1.1, p.1.2, p.2] := by ext m; fin_cases m <;> rfl
      have hLp := hqx.symm ▸ hcore_L p hp
      have hdet_p := hermitian_operatorResolventInv_det_ne_zero (hcore_H p hp) hc0
      exact ((continuousAt_resolventChernSimonsCurrent_inv hLp hdet_p 0).comp
        (f := fun q : (ℝ × ℝ) × ℝ ↦ ![c, q.1.1, q.1.2, q.2])
        (hm.continuousAt (x := p))).continuousWithinAt
    have hm2 : ∀ c ∈ ({kx₀, kx₁} : Set ℝ), ContinuousOn
        (fun p : (ℝ × ℝ) × ℝ ↦ J 2 ![p.1.1, p.1.2, c, p.2])
        ((Set.uIcc (-Λ) Λ ×ˢ Set.uIcc X_A' X_A) ×ˢ Set.uIcc (-K) K) := fun c hc p hp ↦ by
      have hm : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, c, q.2]) :=
        continuous_pi fun m ↦ by
          fin_cases m <;> [exact continuous_fst.fst; exact continuous_fst.snd;
            exact continuous_const; exact continuous_snd]
      have hckx : c ∈ Set.uIcc kx₀ kx₁ :=
        hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc) (fun e ↦ e ▸ Set.right_mem_uIcc)
      have hqx : ![(![p.1.1, p.1.2, c, p.2] 1), (![p.1.1, p.1.2, c, p.2] 2),
          (![p.1.1, p.1.2, c, p.2] 3)] = ![p.1.2, c, p.2] := by ext m; fin_cases m <;> rfl
      have hLp := hqx.symm ▸ hcore_L ((p.1.2, c), p.2) ⟨⟨hp.1.2, hckx⟩, hp.2⟩
      have hdet_p : (operatorResolventInv L ![p.1.1, p.1.2, c, p.2]).det ≠ 0 := by
        by_cases h0 : p.1.1 = 0
        · have hM0 : operatorResolventInv L ![p.1.1, p.1.2, c, p.2] = L ![p.1.2, c, p.2] := by
            simp [operatorResolventInv_apply, h0]
          rw [hM0]; exact hkx_wall c hc p.1.2 hp.1.2 p.2 hp.2
        · exact hermitian_operatorResolventInv_det_ne_zero
            (hcore_H ((p.1.2, c), p.2) ⟨⟨hp.1.2, hckx⟩, hp.2⟩) h0
      exact ((continuousAt_resolventChernSimonsCurrent_inv hLp hdet_p 2).comp
        (f := fun q : (ℝ × ℝ) × ℝ ↦ ![q.1.1, q.1.2, c, q.2])
        (hm.continuousAt (x := p))).continuousWithinAt
    exact boxFlux4D_cobordism_eq J Λ X_minus X_A' X_A X_plus kx₀ kx₁ k₀ K k₁
      (hR1 Λ).1 (hR1 Λ).2 (hR2 Λ).1 (hR2 Λ).2 (hR3 Λ).1 (hR3 Λ).2 (hR4 Λ).1 (hR4 Λ).2 hm0 hm2
  have hL0 : Tendsto (fun Λ : ℝ ↦ boxFace0 J (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K) atTop (𝓝 0) :=
    boxFace0_resolventChernSimonsCurrent_tendsto_zero L X_minus X_plus kx₀ kx₁ (-K) K
      (fun p hp ↦ (hslab_LH p hp).1) (fun p hp ↦ (hslab_LH p hp).2)
  have hL1 : ∀ Λ : ℝ, boxFace1 J (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K = 0 := fun Λ ↦
    boxFace1_eq_zero_of_deriv_k_eq_zero L (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K
      fun c hc kx hkx k hk ↦
      ⟨fun a b ↦ (hslab_LH ((c, kx), k) ⟨⟨hc.elim (fun e ↦ e ▸ Set.left_mem_uIcc)
        (fun e ↦ e ▸ Set.right_mem_uIcc), hkx⟩, hk⟩).1 a b |>.differentiableAt one_ne_zero,
        hX_deriv_k c hc kx hkx k hk⟩
  have hL2 : ∀ Λ : ℝ, boxFace2 J (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K = 0 := fun Λ ↦
    boxFace2_eq_zero_of_periodic_kx L (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K hper_kx_slab
  have hL3 := tendsto_boxFace3_resolventChernSimonsCurrent L X_minus X_plus kx₀ kx₁ K
    hBk_wall_L hBk_wall_H hBk_wall_det
  have hR0 : Tendsto (fun Λ : ℝ ↦ boxFace0 J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁) atTop (𝓝 0) :=
    boxFace0_resolventChernSimonsCurrent_tendsto_zero L X_A' X_A kx₀ kx₁ k₀ k₁ hBX_L hBX_H
  have hR1_lim := tendsto_boxFace1_resolventChernSimonsCurrent L X_A' X_A kx₀ kx₁ k₀ k₁
    eigA' eigA vA' vA
    (fun p hp ↦ (hX_wall_all (Or.inl rfl) p hp).1)
    (fun p hp ↦ (hX_wall_all (Or.inl rfl) p hp).2.1)
    (fun p hp ↦ (hX_wall_all (Or.inl rfl) p hp).2.2)
    heigA'_ortho heigA'_eig heigA'_dist heigA'_cont hcurvA'_cont
    (fun p hp ↦ (hX_wall_all (Or.inr rfl) p hp).1)
    (fun p hp ↦ (hX_wall_all (Or.inr rfl) p hp).2.1)
    (fun p hp ↦ (hX_wall_all (Or.inr rfl) p hp).2.2)
    heigA_ortho heigA_eig heigA_dist heigA_cont hcurvA_cont
  have hR2_van : ∀ Λ : ℝ, boxFace2 J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁ = 0 := fun Λ ↦
    boxFace2_eq_zero_of_periodic_kx L (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁ hper_kx_asymp
  have hR3_van : ∀ Λ : ℝ, boxFace3 J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁ = 0 := fun Λ ↦
    boxFace3_eq_zero_of_periodic_k L (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁ hper_k
  have hLHS : Tendsto (fun Λ : ℝ ↦ boxFlux4D J (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K)
      atTop (𝓝 (-(spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ K -
        spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ (-K)))) := by
    have hfl : (fun Λ : ℝ ↦ boxFlux4D J (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K) =
        fun Λ ↦ boxFace0 J (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K +
          boxFace3 J (-Λ) Λ X_minus X_plus kx₀ kx₁ (-K) K := by
      ext Λ; simp only [boxFlux4D_apply, hL1 Λ, hL2 Λ, add_zero]
    rw [hfl]
    simpa only [zero_add] using hL0.add hL3
  have hRHS : Tendsto (fun Λ : ℝ ↦ boxFlux4D J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁)
      atTop (𝓝 ((∑ n : Fin N,
          if eigA kx₀ k₀ n < 0 then operatorBandChern L eigA vA X_A kx₀ kx₁ k₀ k₁ n else 0) -
        (∑ n : Fin N,
          if eigA' kx₀ k₀ n < 0 then
            operatorBandChern L eigA' vA' X_A' kx₀ kx₁ k₀ k₁ n else 0))) := by
    have hfr : (fun Λ : ℝ ↦ boxFlux4D J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁) =
        fun Λ ↦ boxFace0 J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁ +
          boxFace1 J (-Λ) Λ X_A' X_A kx₀ kx₁ k₀ k₁ := by
      ext Λ; simp only [boxFlux4D_apply, hR2_van Λ, hR3_van Λ, add_zero]
    rw [hfr]
    simpa only [zero_add] using hR0.add hR1_lim
  have heq := tendsto_nhds_unique (hLHS.congr' hcob_ev) hRHS
  linarith

/-- Volovik interface mode-count Chern difference formula (,
Eq. 52 of `topology-book.tex`): when the asymptotic media $A'$ and $A$ share the same occupied
band index set ($\lambda'_{n}(k_{x0}, k_0) < 0 \iff \lambda_{n}(k_{x0}, k_0) < 0$), the spectral
asymmetry difference equals $\sum_{\lambda_n < 0} [\mathrm{Ch}_{1,n}(X_{A'}) -
\mathrm{Ch}_{1,n}(X_A)]$. -/
theorem interfaceModeCount_eq_chern_diff {N : ℕ}
    (L : Vec3R → Matrix (Fin N) (Fin N) ℂ)
    (X_minus X_A' X_A X_plus kx₀ kx₁ k₀ K k₁ : ℝ)
    (eigA' eigA : ℝ → ℝ → Fin N → ℝ) (vA' vA : ℝ → ℝ → Fin N → Fin N → ℂ)
    (h1 : ∀ p ∈ (Set.uIcc X_minus X_A' ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K,
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (L ![p.1.1, p.1.2, p.2]).det ≠ 0)
    (h2 : ∀ p ∈ (Set.uIcc X_A X_plus ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K,
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (L ![p.1.1, p.1.2, p.2]).det ≠ 0)
    (h3 : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc k₀ (-K),
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (L ![p.1.1, p.1.2, p.2]).det ≠ 0)
    (h4 : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc K k₁,
      (∀ a b, ContDiffAt ℝ 2 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian ∧ (L ![p.1.1, p.1.2, p.2]).det ≠ 0)
    (hcore : ∀ p ∈ (Set.uIcc X_A' X_A ×ˢ Set.uIcc kx₀ kx₁) ×ˢ Set.uIcc (-K) K,
      (∀ a b, ContDiffAt ℝ 1 (fun q ↦ L q a b) ![p.1.1, p.1.2, p.2]) ∧
      (L ![p.1.1, p.1.2, p.2]).IsHermitian)
    (hkx_wall : ∀ c ∈ ({kx₀, kx₁} : Set ℝ), ∀ X ∈ Set.uIcc X_A' X_A, ∀ k ∈ Set.uIcc (-K) K,
      (L ![X, c, k]).det ≠ 0)
    (hper_kx_slab : ∀ X ∈ Set.uIcc X_minus X_plus, ∀ k ∈ Set.uIcc (-K) K,
      (fun q : Vec3R ↦ L (q + ![0, kx₁ - kx₀, 0])) =ᶠ[𝓝 ![X, kx₀, k]] L)
    (hper_kx_asymp : ∀ X ∈ Set.uIcc X_A' X_A, ∀ k ∈ Set.uIcc k₀ k₁,
      (fun q : Vec3R ↦ L (q + ![0, kx₁ - kx₀, 0])) =ᶠ[𝓝 ![X, kx₀, k]] L)
    (hper_k : ∀ X ∈ Set.uIcc X_A' X_A, ∀ kx ∈ Set.uIcc kx₀ kx₁,
      (fun q : Vec3R ↦ L (q + ![0, 0, k₁ - k₀])) =ᶠ[𝓝 ![X, kx, k₀]] L)
    (hX_deriv_k : ∀ c ∈ ({X_minus, X_plus} : Set ℝ), ∀ kx ∈ Set.uIcc kx₀ kx₁,
      ∀ k ∈ Set.uIcc (-K) K, matCoordDeriv 2 L ![c, kx, k] = 0)
    (heigA'_ortho : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, hermitianInner (vA' p.1 p.2 m) (vA' p.1 p.2 n) = if m = n then 1 else 0)
    (heigA'_eig : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ n : Fin N, L ![X_A', p.1, p.2] *ᵥ vA' p.1 p.2 n =
        (eigA' p.1 p.2 n : ℂ) • vA' p.1 p.2 n)
    (heigA'_dist : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, m ≠ n → eigA' p.1 p.2 m ≠ eigA' p.1 p.2 n)
    (heigA'_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ eigA' p.1 p.2 n) (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (hcurvA'_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ (bandOperatorCurvature (eigA' p.1 p.2) (vA' p.1 p.2)
        (matCoordDeriv 1 L ![X_A', p.1, p.2]) (matCoordDeriv 2 L ![X_A', p.1, p.2]) n).re)
        (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (heigA_ortho : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, hermitianInner (vA p.1 p.2 m) (vA p.1 p.2 n) = if m = n then 1 else 0)
    (heigA_eig : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ n : Fin N, L ![X_A, p.1, p.2] *ᵥ vA p.1 p.2 n =
        (eigA p.1 p.2 n : ℂ) • vA p.1 p.2 n)
    (heigA_dist : ∀ p ∈ Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁,
      ∀ m n : Fin N, m ≠ n → eigA p.1 p.2 m ≠ eigA p.1 p.2 n)
    (heigA_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ eigA p.1 p.2 n) (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (hcurvA_cont : ∀ n : Fin N,
      ContinuousOn (fun p : ℝ × ℝ ↦ (bandOperatorCurvature (eigA p.1 p.2) (vA p.1 p.2)
        (matCoordDeriv 1 L ![X_A, p.1, p.2]) (matCoordDeriv 2 L ![X_A, p.1, p.2]) n).re)
        (Set.uIcc kx₀ kx₁ ×ˢ Set.uIcc k₀ k₁))
    (hsame : ∀ n : Fin N, eigA' kx₀ k₀ n < 0 ↔ eigA kx₀ k₀ n < 0) :
    spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ K -
        spectralAsymmetrySlab L X_minus X_plus kx₀ kx₁ (-K) =
      ∑ n : Fin N, if eigA' kx₀ k₀ n < 0 then
        operatorBandChern L eigA' vA' X_A' kx₀ kx₁ k₀ k₁ n -
          operatorBandChern L eigA vA X_A kx₀ kx₁ k₀ k₁ n
      else 0 := by
  rw [spectralAsymmetry_eq_nuBar_diff L X_minus X_A' X_A X_plus kx₀ kx₁ k₀ K k₁ eigA' eigA vA' vA
    h1 h2 h3 h4 hcore hkx_wall hper_kx_slab hper_kx_asymp hper_k hX_deriv_k
    heigA'_ortho heigA'_eig heigA'_dist heigA'_cont hcurvA'_cont
    heigA_ortho heigA_eig heigA_dist heigA_cont hcurvA_cont]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : eigA' kx₀ k₀ n < 0
  · have hn' := (hsame n).mp hn; simp [hn, hn']
  · have hn' : ¬eigA kx₀ k₀ n < 0 := fun h ↦ hn ((hsame n).mpr h)
    simp [hn, hn']

end Papers.arxiv_2202_08643
