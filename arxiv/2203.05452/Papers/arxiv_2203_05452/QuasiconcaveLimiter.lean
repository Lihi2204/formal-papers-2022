module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Carlier, Florent Renac, "Invariant
   domain preserving high-order spectral discontinuous approximations of hyperbolic systems",
   arXiv:2203.05452, https://arxiv.org/abs/2203.05452. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.EntropyScaling
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# Quasiconcave Cell-Average Bounds, Repaired Scaling Limiters, and SSPRK Invariant Domains

Complete, `sorry`-free formalization of convex-combination time-stepping invariance (Section 3.1)
and the quasiconcave cell-average lower bounds and cell-average-preserving scaling limiter
(Section 3.4) of Valentin Carlier and Florent Renac, *Invariant domain preserving
high-order spectral discontinuous approximations of hyperbolic systems*
(`main.tex`), together with compiling counterexamples and repaired
theorems for the two limiter sign/duality errata in Section 3.4.

## Main declarations

* **Finite convex-combination quasiconcave lower bounds**:
  `quasiconcaveOn_sum_mem_and_inf'_le`, `cellQuasiconcaveBound`, `cellQuasiconcaveBound_def`,
  `cellQuasiconcaveBound_zero`, `cellQuasiconcaveBound_of_pos`, `cellQuasiconcaveBound_of_neZero`,
  `cellQuasiconcaveBound_le_vol`, `cellQuasiconcaveBound_le_surf`, `le_cellQuasiconcaveBound_iff`,
  `cellQuasiconcaveBound_le_convex_comb`.
* **Section 3.4 limiter errata counterexamples**:
  `literal_paper_limiter_collapses_to_cell_average`,
  `literal_paper_limiter_destroys_affine_profile`,
  `literal_min_damping_fails_multi_constraint`.
* **Repaired Zhang–Shu / Carlier–Renac quasiconcave scaling limiter**:
  `nodalQuasiconcaveTheta`, `nodalQuasiconcaveTheta_def`, `nodalQuasiconcaveTheta_self`,
  `nodalQuasiconcaveTheta_eq_one_of_le`, `nodalQuasiconcaveTheta_nonneg`,
  `nodalQuasiconcaveTheta_le_one`, `nodalQuasiconcaveTheta_mem_Icc`,
  `one_sub_nodalQuasiconcaveTheta_eq_sInf`,
  `singleQuasiconcaveTheta`, `singleQuasiconcaveTheta_def`, `singleQuasiconcaveTheta_singleton`,
  `singleQuasiconcaveTheta_le`, `le_singleQuasiconcaveTheta_iff`,
  `singleQuasiconcaveTheta_mem_Icc`, `singleQuasiconcaveTheta_eq_one_of_le`,
  `multiQuasiconcaveTheta`, `multiQuasiconcaveTheta_def`, `multiQuasiconcaveTheta_empty`,
  `multiQuasiconcaveTheta_of_nonempty`, `multiQuasiconcaveTheta_singleton`,
  `multiQuasiconcaveTheta_le`, `multiQuasiconcaveTheta_le_nodal`,
  `multiQuasiconcaveTheta_mem_Icc`, `multiQuasiconcaveTheta_eq_one_of_le`,
  `entropyScalingPath_multiQuasiconcaveTheta_eq_self`,
  `multiQuasiconcaveDamping`, `multiQuasiconcaveDamping_def`, `multiQuasiconcaveDamping_empty`,
  `multiQuasiconcaveDamping_mem_Icc`, `multiQuasiconcaveDamping_eq_zero_of_le`,
  `multiQuasiconcaveDamping_eq_sup'_sInf`, `damping_comb_eq_entropyScalingPath`,
  `damping_comb_eq_entropyScalingPath_apply`.
* **Cell-average and discrete conservation preservation**:
  `setAverage_multiQuasiconcaveTheta`, `quadrature_entropyScalingPath_eq`,
  `split_quadrature_entropyScalingPath_eq`, `split_quadrature_multiQuasiconcaveTheta_eq`,
  `cell_conservation_of_entropyScalingPath`.
* **Attainment, simultaneous multi-quasiconcave enforcement, and sequential composition**:
  `isGreatest_nodalQuasiconcaveTheta`, `le_apply_entropyScalingPath_of_le_nodalQuasiconcaveTheta`,
  `multiQuasiconcaveTheta_mem_and_le_of_usc`, `multiQuasiconcaveTheta_mem_and_le_of_continuousOn`,
  `entropyScalingPath_comp`, `sequentialEntropyScaling`, `sequentialEntropyScaling_def`,
  `sequentialEntropyScaling_nil`, `sequentialEntropyScaling_cons`,
  `sequentialEntropyScaling_eq_prod`, `setAverage_sequentialEntropyScaling`,
  `split_quadrature_sequentialEntropyScaling_eq`, `twoStage_quasiconcave_limiter_mem_and_le`,
  `twoStage_superlevel_quasiconcave_limiter`.
* **SSPRK convex-combination invariant-domain preservation**:
  `shuOsherStages_mem_convex`, `shuOsherStages_final_mem_convex`,
  `shuOsherRK3_mem_convex`, `shuOsherStages_quasiconcave_ge`.
* **Nontrivial nonlinear multi-constraint witness**:
  `nonlinear_two_constraint_limiter_witness`.

## Source correspondence

* `main.tex`:
  - Section 3.1 (`\label{sec:cell-av-scheme}`, line 341 & `\label{eqn:meaneqngen}`):
    `shuOsherStages_mem_convex`, `shuOsherStages_final_mem_convex`, `shuOsherRK3_mem_convex`,
    `shuOsherStages_quasiconcave_ge`, `cell_conservation_of_entropyScalingPath`.
  - Section 3.3 (`\label{eq:convex_comb_un+1}`, `\label{eqn:surfquad}`):
    `split_quadrature_entropyScalingPath_eq`, `split_quadrature_multiQuasiconcaveTheta_eq`,
    `cellQuasiconcaveBound_le_convex_comb`.
  - Section 3.4 (`\label{sec:convex_limiter}`, `\label{eqn:qcbound}`, lines 685–690):
    `quasiconcaveOn_sum_mem_and_inf'_le`, `cellQuasiconcaveBound`,
    `cellQuasiconcaveBound_le_convex_comb`.
  - Section 3.4 (`\label{eqn:IRPlim}`, lines 691–702):
    `nodalQuasiconcaveTheta`, `singleQuasiconcaveTheta`, `multiQuasiconcaveTheta`,
    `multiQuasiconcaveDamping`, `damping_comb_eq_entropyScalingPath`,
    `setAverage_multiQuasiconcaveTheta`, `multiQuasiconcaveTheta_eq_one_of_le`,
    `isGreatest_nodalQuasiconcaveTheta`, `multiQuasiconcaveTheta_mem_and_le_of_usc`,
    `multiQuasiconcaveTheta_mem_and_le_of_continuousOn`,
    `setAverage_sequentialEntropyScaling`, `split_quadrature_sequentialEntropyScaling_eq`,
    `twoStage_quasiconcave_limiter_mem_and_le`, `nonlinear_two_constraint_limiter_witness`.

## Formalization notes

* **Note C.1 (Section 3.4, lines 694 & 698, `\label{eqn:IRPlim}`)**:
  Line 694 defines the limited state in damping form
  $\tilde{\mathbf{u}}_h^{(n+1)} = (1 - \theta_\kappa)\mathbf{u}_h^{(n+1)} +
  \theta_\kappa \langle \mathbf{u}_h^{(n+1)} \rangle_\kappa$, while line 698 sets
  $\theta_\kappa = \min_{\mathbf{z}} \max \{0 \le t \le 1 :
  \psi((1 - t)\mathbf{u}_h(\mathbf{z}) + t \langle \mathbf{u}_h^{(n+1)} \rangle_\kappa)
  \ge m_\kappa^\psi\}$. Since $\psi(\langle \mathbf{u}_h^{(n+1)} \rangle_\kappa) \ge m_\kappa^\psi$
  holds by `\eqref{eqn:qcbound}`, $t = 1$ always belongs to the feasible set at every node
  $\mathbf{z}$, forcing $\theta_\kappa = 1$ and $\tilde{\mathbf{u}}_h^{(n+1)} \equiv
  \langle \mathbf{u}_h^{(n+1)} \rangle_\kappa$ identically even on smooth strictly admissible
  non-constant profiles (`literal_paper_limiter_collapses_to_cell_average`,
  `literal_paper_limiter_destroys_affine_profile`).
* **Note C.2 (Section 3.4, line 701)**:
  Even after replacing $\max_t$ by $\min_t$ in the damping convention
  $(1 - \theta)\mathbf{u}_h + \theta \langle \mathbf{u}_h \rangle_\kappa$, line 701 aggregates
  multiple constraints via $\theta_\kappa = \min_{1 \le i \le n_c} \theta_\kappa(\psi_i)$
  instead of $\max_{1 \le i \le n_c}$. Whenever one constraint is already satisfied ($\theta_i = 0$)
  and another is violated ($\theta_j > 0$), taking the minimum yields $\theta_\kappa = 0$ and fails
  to enforce the violated constraint (`literal_min_damping_fails_multi_constraint`).
* **Repair**:
  In the canonical Zhang–Shu retention parameterization
  `entropyScalingPath uBar u θ = (1 - θ) • uBar + θ • u`, one takes `sSup` over $t \in [0, 1]$,
  `Finset.inf'` over nodes $z \in S$, and `Finset.inf'` over constraints $c \in C$
  (`multiQuasiconcaveTheta`); equivalently, in the Carlier–Renac damping parameterization
  `(1 - d) • u + d • uBar` with `d = 1 - θ` (`multiQuasiconcaveDamping`), one takes `sInf` over
  $d \in [0, 1]$, `Finset.sup'` over $z \in S$, and `Finset.sup'` over $c \in C$
  (`multiQuasiconcaveDamping_eq_sup'_sInf`, `damping_comb_eq_entropyScalingPath`).
-/

@[expose] public section

open MeasureTheory Set NumericalAnalysis.DiscontinuousGalerkin

namespace Papers.arxiv_2203_05452

namespace NumericalAnalysis

/-! ### 1. Finite Convex-Combination Quasiconcave Lower Bounds -/

section QuasiconcaveBounds

section CellBound
variable {E : Type*}
/-- Cellwise quasiconcave lower bound `m_κ^ψ` over `Nv` volume quadrature states `uVol` and
`Nf` (`Nf ≥ 1`) surface-update states `uSurf`, handling `Nv = 0` cleanly without empty-infimum
defaults. -/
def cellQuasiconcaveBound {Nv Nf : ℕ} [NeZero Nf] (ψ : E → ℝ)
    (uVol : Fin Nv → E) (uSurf : Fin Nf → E) : ℝ :=
  if hNv : 0 < Nv then
    min (Finset.univ.inf' ⟨⟨0, hNv⟩, Finset.mem_univ _⟩ (fun i ↦ ψ (uVol i)))
      (Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ψ (uSurf k)))
  else
    Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ψ (uSurf k))
/-- Definitional unfolding of `cellQuasiconcaveBound`. -/
theorem cellQuasiconcaveBound_def {Nv Nf : ℕ} [NeZero Nf] (ψ : E → ℝ)
    (uVol : Fin Nv → E) (uSurf : Fin Nf → E) :
    cellQuasiconcaveBound ψ uVol uSurf =
      if hNv : 0 < Nv then
        min (Finset.univ.inf' ⟨⟨0, hNv⟩, Finset.mem_univ _⟩ (fun i ↦ ψ (uVol i)))
          (Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ψ (uSurf k)))
      else
        Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ψ (uSurf k)) := rfl
/-- When `Nv = 0`, `cellQuasiconcaveBound` reduces to the surface nodal infimum. -/
@[simp, grind =] theorem cellQuasiconcaveBound_zero {Nf : ℕ} [NeZero Nf] (ψ : E → ℝ)
    (uVol : Fin 0 → E) (uSurf : Fin Nf → E) :
    cellQuasiconcaveBound ψ uVol uSurf =
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ψ (uSurf k)) := by
  simp [cellQuasiconcaveBound]
/-- When `0 < Nv`, `cellQuasiconcaveBound` equals the minimum of the volume and surface nodal
infima. -/
theorem cellQuasiconcaveBound_of_pos {Nv Nf : ℕ} [NeZero Nf] (hNv : 0 < Nv) (ψ : E → ℝ)
    (uVol : Fin Nv → E) (uSurf : Fin Nf → E) :
    cellQuasiconcaveBound ψ uVol uSurf =
      min (Finset.univ.inf' ⟨⟨0, hNv⟩, Finset.mem_univ _⟩ (fun i ↦ ψ (uVol i)))
        (Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ψ (uSurf k))) := by
  simp [cellQuasiconcaveBound, hNv]
/-- Under `[NeZero Nv]`, `cellQuasiconcaveBound` equals the minimum of the volume and surface
nodal infima. -/
@[simp, grind =]
theorem cellQuasiconcaveBound_of_neZero {Nv Nf : ℕ} [NeZero Nv] [NeZero Nf] (ψ : E → ℝ)
    (uVol : Fin Nv → E) (uSurf : Fin Nf → E) :
    cellQuasiconcaveBound ψ uVol uSurf =
      min (Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ψ (uVol i)))
        (Finset.univ.inf' Finset.univ_nonempty (fun k ↦ ψ (uSurf k))) := by
  have hNv : 0 < Nv := NeZero.pos Nv
  simp [cellQuasiconcaveBound, hNv]
/-- `cellQuasiconcaveBound` bounds `ψ (uVol i)` below at every volume node `i : Fin Nv`. -/
theorem cellQuasiconcaveBound_le_vol {Nv Nf : ℕ} [NeZero Nf] (ψ : E → ℝ)
    (uVol : Fin Nv → E) (uSurf : Fin Nf → E) (i : Fin Nv) :
    cellQuasiconcaveBound ψ uVol uSurf ≤ ψ (uVol i) := by
  rw [cellQuasiconcaveBound_of_pos i.pos]
  exact min_le_of_left_le (Finset.inf'_le (fun j ↦ ψ (uVol j)) (Finset.mem_univ i))
/-- `cellQuasiconcaveBound` bounds `ψ (uSurf k)` below at every surface state `k : Fin Nf`. -/
theorem cellQuasiconcaveBound_le_surf {Nv Nf : ℕ} [NeZero Nf] (ψ : E → ℝ)
    (uVol : Fin Nv → E) (uSurf : Fin Nf → E) (k : Fin Nf) :
    cellQuasiconcaveBound ψ uVol uSurf ≤ ψ (uSurf k) := by
  rw [cellQuasiconcaveBound_def]
  split_ifs with hNv
  · exact min_le_of_right_le (Finset.inf'_le (fun l ↦ ψ (uSurf l)) (Finset.mem_univ k))
  · exact Finset.inf'_le (fun l ↦ ψ (uSurf l)) (Finset.mem_univ k)
/-- Universal lower-bound characterization of `cellQuasiconcaveBound` across volume and surface
nodes. -/
@[simp, grind =] theorem le_cellQuasiconcaveBound_iff {Nv Nf : ℕ} [NeZero Nf] {c : ℝ} {ψ : E → ℝ}
    {uVol : Fin Nv → E} {uSurf : Fin Nf → E} :
    c ≤ cellQuasiconcaveBound ψ uVol uSurf ↔
      (∀ i : Fin Nv, c ≤ ψ (uVol i)) ∧ (∀ k : Fin Nf, c ≤ ψ (uSurf k)) := by
  refine ⟨fun hc ↦ ⟨fun i ↦ hc.trans (cellQuasiconcaveBound_le_vol ψ uVol uSurf i),
    fun k ↦ hc.trans (cellQuasiconcaveBound_le_surf ψ uVol uSurf k)⟩, fun ⟨hV, hS⟩ ↦ ?_⟩
  rw [cellQuasiconcaveBound_def]
  split_ifs with hNv
  · exact le_min (Finset.le_inf' _ _ fun i _ ↦ hV i) (Finset.le_inf' _ _ fun k _ ↦ hS k)
  · exact Finset.le_inf' _ _ fun k _ ↦ hS k

end CellBound

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- **Finite convex-combination quasiconcave Jensen theorem**: for any `QuasiconcaveOn ℝ B ψ`,
nonempty `s : Finset ι`, non-negative weights `w : ι → ℝ` summing to `1` on `s`, and states
`u : ι → E` in `B` on `s`, the convex combination `∑ i ∈ s, w i • u i` lies in `B` and satisfies
`s.inf' hs (fun i ↦ ψ (u i)) ≤ ψ (∑ i ∈ s, w i • u i)`. -/
theorem quasiconcaveOn_sum_mem_and_inf'_le {ι : Type*} {B : Set E} {ψ : E → ℝ}
    (hψ : QuasiconcaveOn ℝ B ψ) {s : Finset ι} (hs : s.Nonempty) {w : ι → ℝ} {u : ι → E}
    (hw₀ : ∀ i ∈ s, 0 ≤ w i) (hw₁ : ∑ i ∈ s, w i = 1) (hu : ∀ i ∈ s, u i ∈ B) :
    (∑ i ∈ s, w i • u i) ∈ B ∧ s.inf' hs (fun i ↦ ψ (u i)) ≤ ψ (∑ i ∈ s, w i • u i) :=
  (hψ (s.inf' hs (fun i ↦ ψ (u i)))).sum_mem hw₀ hw₁ fun i hi ↦
    ⟨hu i hi, Finset.inf'_le (fun j ↦ ψ (u j)) hi⟩
/-- **Cellwise split convex-combination quasiconcave bound**: if `ψ` is quasiconcave on `B`,
weights `ν : Fin Nv → ℝ` (`0 ≤ ν i`) and `β : Fin Nf → ℝ` (`0 ≤ β k`) satisfy
`(∑ i, ν i) + (∑ k, β k) = 1`, and all volume states `uVol i` and surface updates `uSurf k`
belong to `B`, then the updated cell average `uAvg = (∑ i, ν i • uVol i) + (∑ k, β k • uSurf k)`
belongs to `B` and satisfies `cellQuasiconcaveBound ψ uVol uSurf ≤ ψ uAvg`. -/
theorem cellQuasiconcaveBound_le_convex_comb {Nv Nf : ℕ} [NeZero Nf] {B : Set E} {ψ : E → ℝ}
    {ν : Fin Nv → ℝ} {β : Fin Nf → ℝ} {uVol : Fin Nv → E} {uSurf : Fin Nf → E}
    (hψ : QuasiconcaveOn ℝ B ψ) (hν : ∀ i, 0 ≤ ν i) (hβ : ∀ k, 0 ≤ β k)
    (hsum : (∑ i, ν i) + (∑ k, β k) = 1)
    (huVol : ∀ i, uVol i ∈ B) (huSurf : ∀ k, uSurf k ∈ B) :
    ((∑ i, ν i • uVol i) + (∑ k, β k • uSurf k)) ∈ B ∧
      cellQuasiconcaveBound ψ uVol uSurf ≤
        ψ ((∑ i, ν i • uVol i) + (∑ k, β k • uSurf k)) := by
  let w : Fin Nv ⊕ Fin Nf → ℝ := Sum.elim ν β
  let u : Fin Nv ⊕ Fin Nf → E := Sum.elim uVol uSurf
  have hw₀ : ∀ x ∈ (Finset.univ : Finset (Fin Nv ⊕ Fin Nf)), 0 ≤ w x := by
    rintro (i | k) _
    · exact hν i
    · exact hβ k
  have hw₁ : ∑ x : Fin Nv ⊕ Fin Nf, w x = 1 := by
    simpa [w, Fintype.sum_sum_type] using hsum
  have huB : ∀ x ∈ (Finset.univ : Finset (Fin Nv ⊕ Fin Nf)),
      u x ∈ {v ∈ B | cellQuasiconcaveBound ψ uVol uSurf ≤ ψ v} := by
    rintro (i | k) _
    · exact ⟨huVol i, cellQuasiconcaveBound_le_vol ψ uVol uSurf i⟩
    · exact ⟨huSurf k, cellQuasiconcaveBound_le_surf ψ uVol uSurf k⟩
  have hmem := (hψ (cellQuasiconcaveBound ψ uVol uSurf)).sum_mem hw₀ hw₁ huB
  have hcomb : (∑ x : Fin Nv ⊕ Fin Nf, w x • u x) =
      (∑ i, ν i • uVol i) + (∑ k, β k • uSurf k) := by
    simp [w, u, Fintype.sum_sum_type]
  rwa [hcomb] at hmem

end QuasiconcaveBounds

/-! ### 2. Compiling Counterexamples for Section 3.4 Limiter Errata -/

section ErrataCounterexamples
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- **Erratum C.1 (general collapse theorem)**: when pairing the damping combination
`(1 - θ_κ) • u z + θ_κ • uBar` with the maximum feasible ray parameter
`sSup {t ∈ Set.Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • u z + t • uBar)}`, cell-average admissibility
`m ≤ ψ uBar` forces `1` to be the greatest feasible parameter at every node `z : Z`, so
`θ_κ = S.inf' hS (fun z ↦ sSup ...)` equals `1` and the limited state collapses identically to
the constant cell average `uBar`. -/
theorem literal_paper_limiter_collapses_to_cell_average {Z : Type*} (S : Finset Z)
    (hS : S.Nonempty) (ψ : E → ℝ) (m : ℝ) (uBar : E) (u : Z → E) (hm : m ≤ ψ uBar) :
    (∀ z : Z, IsGreatest {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • u z + t • uBar)} 1) ∧
      S.inf' hS (fun z ↦ sSup {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • u z + t • uBar)}) = 1 ∧
      (let θLit :=
          S.inf' hS (fun z ↦ sSup {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • u z + t • uBar)});
        (fun z ↦ (1 - θLit) • u z + θLit • uBar) = fun _ ↦ uBar) := by
  have hgreat : ∀ z : Z,
      IsGreatest {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • u z + t • uBar)} 1 := fun z ↦
    ⟨⟨right_mem_Icc.mpr zero_le_one, by simpa using hm⟩, fun t ht ↦ ht.1.2⟩
  have hsup : ∀ z : Z,
      sSup {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • u z + t • uBar)} = 1 :=
    fun z ↦ (hgreat z).csSup_eq
  have hinf :
      S.inf' hS (fun z ↦ sSup {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • u z + t • uBar)}) = 1 := by
    apply le_antisymm
    · obtain ⟨z₀, hz₀⟩ := hS
      exact (Finset.inf'_le _ hz₀).trans_eq (hsup z₀)
    · exact Finset.le_inf' hS _ fun z _ ↦ (hsup z).ge
  refine ⟨hgreat, hinf, ?_⟩
  dsimp only; ext z
  rw [hinf, sub_self, zero_smul, one_smul, zero_add]
/-- **Erratum C.1 (explicit non-constant affine counterexample)**: on `Z = Fin 2`, `E = ℝ`,
`ψ = id`, `m = 0`, the strictly positive non-constant profile `u = ![1, 3]` with cell average
`uBar = 2` already satisfies `m < ψ (u z)` strictly at every node, yet pairing `(1 - θ) • u +
θ • uBar` with `sSup {t ∈ [0, 1] | m ≤ ψ ((1 - t) • u z + t • uBar)}` produces `θLit = 1` and
overwrites `u` with the constant profile `![2, 2] ≠ u`. -/
theorem literal_paper_limiter_destroys_affine_profile :
    let u : Fin 2 → ℝ := ![1, 3]
    let uBar : ℝ := 2
    let ψ : ℝ → ℝ := id
    let m : ℝ := 0
    let θLit := (Finset.univ : Finset (Fin 2)).inf' Finset.univ_nonempty
      (fun z ↦ sSup {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • u z + t • uBar)})
    QuasiconcaveOn ℝ univ ψ ∧
      (1 / 2 : ℝ) • u 0 + (1 / 2 : ℝ) • u 1 = uBar ∧
      (∀ z : Fin 2, m < ψ (u z)) ∧
      u 0 ≠ u 1 ∧
      θLit = 1 ∧
      (fun z ↦ (1 - θLit) • u z + θLit • uBar) = (fun _ ↦ uBar) ∧
      (fun z ↦ (1 - θLit) • u z + θLit • uBar) ≠ u := by
  intro u uBar ψ m θLit
  have hqc : QuasiconcaveOn ℝ univ ψ := monotone_id.quasiconcaveOn
  have havg : (1 / 2 : ℝ) • u 0 + (1 / 2 : ℝ) • u 1 = uBar := by
    norm_num [u, uBar]
  have hadm : ∀ z : Fin 2, m < ψ (u z) := by
    rw [Fin.forall_fin_two]; norm_num [u, ψ, m]
  have hnonconst : u 0 ≠ u 1 := by norm_num [u]
  have hcol := literal_paper_limiter_collapses_to_cell_average
    (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty ψ m uBar u (by norm_num [ψ, m, uBar])
  have hθ : θLit = 1 := hcol.2.1
  have hconst : (fun z ↦ (1 - θLit) • u z + θLit • uBar) = fun _ ↦ uBar := hcol.2.2
  have hne : (fun z ↦ (1 - θLit) • u z + θLit • uBar) ≠ u := by
    intro heq
    have h0 := congrFun heq 0; rw [hθ] at h0
    norm_num [u, uBar] at h0
  exact ⟨hqc, havg, hadm, hnonconst, hθ, hconst, hne⟩
/-- **Erratum C.2 (multi-constraint minimum-damping failure)**: in the damping parameterization
`(1 - θ) • u + θ • uBar` on `E = ℝ × ℝ`, `Z = Fin 1`, `uBar = (1, 1)`, `u 0 = (-1, 1)`,
`m = ![0, 0]`, `ψ 0 = Prod.fst`, `ψ 1 = Prod.snd`, the minimal feasible damping factors are
`θ₀ = 1 / 2` and `θ₁ = 0`, and aggregating via `θ = min θ₀ θ₁ = 0` leaves
`ψ 0 ((1 - θ) • u 0 + θ • uBar) = -1 < 0 = m 0`. -/
theorem literal_min_damping_fails_multi_constraint :
    let uBar : ℝ × ℝ := (1, 1)
    let u : Fin 1 → ℝ × ℝ := fun _ ↦ (-1, 1)
    let ψ : Fin 2 → (ℝ × ℝ) → ℝ := ![Prod.fst, Prod.snd]
    let m : Fin 2 → ℝ := ![0, 0]
    let S₀ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | m 0 ≤ ψ 0 ((1 - t) • u 0 + t • uBar)}
    let S₁ : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | m 1 ≤ ψ 1 ((1 - t) • u 0 + t • uBar)}
    let θ₀ : ℝ := sInf S₀
    let θ₁ : ℝ := sInf S₁
    let θ : ℝ := min θ₀ θ₁
    (∀ c : Fin 2, QuasiconcaveOn ℝ univ (ψ c)) ∧
      (∀ c : Fin 2, m c ≤ ψ c uBar) ∧
      IsLeast S₀ (1 / 2) ∧ θ₀ = 1 / 2 ∧
      IsLeast S₁ 0 ∧ θ₁ = 0 ∧
      θ = 0 ∧
      ψ 0 ((1 - θ) • u 0 + θ • uBar) = -1 ∧
      ψ 0 ((1 - θ) • u 0 + θ • uBar) < m 0 := by
  intro uBar u ψ m S₀ S₁ θ₀ θ₁ θ
  have hqc : ∀ c : Fin 2, QuasiconcaveOn ℝ univ (ψ c) := by
    rw [Fin.forall_fin_two]; exact ⟨(LinearMap.fst ℝ ℝ ℝ).concaveOn convex_univ |>.quasiconcaveOn,
      (LinearMap.snd ℝ ℝ ℝ).concaveOn convex_univ |>.quasiconcaveOn⟩
  have hfeas : ∀ c : Fin 2, m c ≤ ψ c uBar := by
    rw [Fin.forall_fin_two]; norm_num [m, ψ, uBar]
  have hleast0 : IsLeast S₀ (1 / 2) := by
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, fun t ht ↦ ?_⟩
    · norm_num [m, ψ, u, uBar]
    · have hmem : 0 ≤ (1 - t) * (-1) + t * 1 := by simpa [S₀, m, ψ, u, uBar] using ht.2
      linarith
  have hleast1 : IsLeast S₁ 0 := by
    refine ⟨⟨left_mem_Icc.mpr zero_le_one, ?_⟩, fun t ht ↦ ht.1.1⟩
    norm_num [m, ψ, u, uBar]
  have hθ₀ : θ₀ = 1 / 2 := hleast0.csInf_eq
  have hθ₁ : θ₁ = 0 := hleast1.csInf_eq
  have hθ : θ = 0 := by simp [θ, hθ₀, hθ₁]
  have heval : ψ 0 ((1 - θ) • u 0 + θ • uBar) = -1 := by
    rw [hθ]; norm_num [ψ, u, uBar]
  exact ⟨hqc, hfeas, hleast0, hθ₀, hleast1, hθ₁, hθ, heval, by norm_num [heval, m]⟩

end ErrataCounterexamples

/-! ### 3. Repaired Zhang–Shu / Carlier–Renac Quasiconcave Scaling Limiter -/

section RepairedLimiter
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Nodal Zhang–Shu quasiconcave retention parameter
`sSup {t ∈ [0, 1] | m ≤ ψ ((1 - t) • uBar + t • uZ)}` along the ray from `uBar` (`t = 0`) to
`uZ` (`t = 1`). -/
noncomputable def nodalQuasiconcaveTheta (ψ : E → ℝ) (m : ℝ) (uBar uZ : E) : ℝ :=
  sSup {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • uBar + t • uZ)}
/-- Definitional unfolding of `nodalQuasiconcaveTheta`. -/
theorem nodalQuasiconcaveTheta_def (ψ : E → ℝ) (m : ℝ) (uBar uZ : E) :
    nodalQuasiconcaveTheta ψ m uBar uZ =
      sSup {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • uBar + t • uZ)} := rfl
/-- If the endpoint `uZ` already satisfies `m ≤ ψ uZ`, no nodal limiting is needed
(`nodalQuasiconcaveTheta ψ m uBar uZ = 1`). -/
theorem nodalQuasiconcaveTheta_eq_one_of_le {ψ : E → ℝ} {m : ℝ} {uBar uZ : E} (hZ : m ≤ ψ uZ) :
    nodalQuasiconcaveTheta ψ m uBar uZ = 1 := by
  have hgreat : IsGreatest {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • uBar + t • uZ)} 1 :=
    ⟨⟨right_mem_Icc.mpr zero_le_one, by simpa using hZ⟩, fun t ht ↦ ht.1.2⟩
  exact hgreat.csSup_eq
/-- Evaluating `nodalQuasiconcaveTheta` at the cell average `uBar` itself yields `1` whenever
`m ≤ ψ uBar`. -/
@[simp, grind =]
theorem nodalQuasiconcaveTheta_self {ψ : E → ℝ} {m : ℝ} {uBar : E} (hm : m ≤ ψ uBar) :
    nodalQuasiconcaveTheta ψ m uBar uBar = 1 :=
  nodalQuasiconcaveTheta_eq_one_of_le hm
/-- Under cell-average admissibility `m ≤ ψ uBar`, `0 ≤ nodalQuasiconcaveTheta ψ m uBar uZ`. -/
theorem nodalQuasiconcaveTheta_nonneg {ψ : E → ℝ} {m : ℝ} {uBar uZ : E} (hm : m ≤ ψ uBar) :
    0 ≤ nodalQuasiconcaveTheta ψ m uBar uZ := by
  have h0 : (0 : ℝ) ∈ {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • uBar + t • uZ)} :=
    ⟨left_mem_Icc.mpr zero_le_one, by simpa using hm⟩
  exact le_csSup ⟨1, fun t ht ↦ ht.1.2⟩ h0
/-- `nodalQuasiconcaveTheta` never exceeds `1`. -/
theorem nodalQuasiconcaveTheta_le_one (ψ : E → ℝ) (m : ℝ) (uBar uZ : E) :
    nodalQuasiconcaveTheta ψ m uBar uZ ≤ 1 := by
  let A := {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • uBar + t • uZ)}
  by_cases hA : A.Nonempty
  · exact csSup_le hA fun t ht ↦ ht.1.2
  · rw [Set.not_nonempty_iff_eq_empty] at hA
    change sSup A ≤ 1; rw [hA, Real.sSup_empty]
    exact zero_le_one
/-- Under `m ≤ ψ uBar`, `nodalQuasiconcaveTheta ψ m uBar uZ ∈ Set.Icc 0 1`. -/
theorem nodalQuasiconcaveTheta_mem_Icc {ψ : E → ℝ} {m : ℝ} {uBar uZ : E} (hm : m ≤ ψ uBar) :
    nodalQuasiconcaveTheta ψ m uBar uZ ∈ Icc (0 : ℝ) 1 :=
  ⟨nodalQuasiconcaveTheta_nonneg hm, nodalQuasiconcaveTheta_le_one ψ m uBar uZ⟩
/-- **Nodal retention–damping duality**: under `m ≤ ψ uBar`, `1 - nodalQuasiconcaveTheta` equals
the minimal damping parameter `sInf {d ∈ [0, 1] | m ≤ ψ ((1 - d) • uZ + d • uBar)}`. -/
theorem one_sub_nodalQuasiconcaveTheta_eq_sInf {ψ : E → ℝ} {m : ℝ} {uBar uZ : E}
    (hm : m ≤ ψ uBar) :
    1 - nodalQuasiconcaveTheta ψ m uBar uZ =
      sInf {d ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - d) • uZ + d • uBar)} := by
  rw [nodalQuasiconcaveTheta_def]
  let A := {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • uBar + t • uZ)}
  let B := {d ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - d) • uZ + d • uBar)}
  have hA_ne : A.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, by simpa using hm⟩
  have hB_ne : B.Nonempty := ⟨1, right_mem_Icc.mpr zero_le_one, by simpa using hm⟩
  have hA_bdd : BddAbove A := ⟨1, fun t ht ↦ ht.1.2⟩
  have hB_bdd : BddBelow B := ⟨0, fun d hd ↦ hd.1.1⟩
  have hswap : ∀ x : ℝ, (1 - (1 - x)) • uBar + (1 - x) • uZ = (1 - x) • uZ + x • uBar := by
    intro x; module
  apply le_antisymm
  · refine le_csInf hB_ne fun d hd ↦ ?_
    have h1d : 1 - d ∈ A := by
      refine ⟨⟨sub_nonneg.mpr hd.1.2, sub_le_self 1 hd.1.1⟩, ?_⟩
      rw [hswap d]; exact hd.2
    have hsup_le := le_csSup hA_bdd h1d
    change 1 - sSup A ≤ d; linarith
  · have hle : sSup A ≤ 1 - sInf B := by
      refine csSup_le hA_ne fun t ht ↦ ?_
      have h1t : 1 - t ∈ B := by
        refine ⟨⟨sub_nonneg.mpr ht.1.2, sub_le_self 1 ht.1.1⟩, ?_⟩
        have heq : (1 - (1 - t)) • uZ + (1 - t) • uBar = (1 - t) • uBar + t • uZ := by module
        rw [heq]; exact ht.2
      linarith [csInf_le hB_bdd h1t]
    change sInf B ≤ 1 - sSup A; linarith
/-- Cell-wide single-constraint quasiconcave retention parameter over a nonempty finite nodal
evaluation set `S : Finset Z` (covering volume and face quadrature nodes `y_i^κ ∪ x_k^κ`). -/
noncomputable def singleQuasiconcaveTheta {Z : Type*} (S : Finset Z) (hS : S.Nonempty)
    (ψ : E → ℝ) (m : ℝ) (uBar : E) (u : Z → E) : ℝ :=
  S.inf' hS (fun z ↦ nodalQuasiconcaveTheta ψ m uBar (u z))
/-- Definitional unfolding of `singleQuasiconcaveTheta`. -/
theorem singleQuasiconcaveTheta_def {Z : Type*} (S : Finset Z) (hS : S.Nonempty)
    (ψ : E → ℝ) (m : ℝ) (uBar : E) (u : Z → E) :
    singleQuasiconcaveTheta S hS ψ m uBar u =
      S.inf' hS (fun z ↦ nodalQuasiconcaveTheta ψ m uBar (u z)) := rfl
/-- Over a singleton nodal set `{z}`, `singleQuasiconcaveTheta` reduces to
`nodalQuasiconcaveTheta`. -/
@[simp, grind =] theorem singleQuasiconcaveTheta_singleton {Z : Type*} (z : Z) (ψ : E → ℝ) (m : ℝ)
    (uBar : E) (u : Z → E) :
    singleQuasiconcaveTheta {z} (Finset.singleton_nonempty z) ψ m uBar u =
      nodalQuasiconcaveTheta ψ m uBar (u z) := by
  simp [singleQuasiconcaveTheta]
/-- `singleQuasiconcaveTheta` is at most the nodal retention parameter at every `z ∈ S`. -/
theorem singleQuasiconcaveTheta_le {Z : Type*} {S : Finset Z} (hS : S.Nonempty)
    {ψ : E → ℝ} {m : ℝ} {uBar : E} {u : Z → E} {z : Z} (hz : z ∈ S) :
    singleQuasiconcaveTheta S hS ψ m uBar u ≤ nodalQuasiconcaveTheta ψ m uBar (u z) :=
  Finset.inf'_le (fun w ↦ nodalQuasiconcaveTheta ψ m uBar (u w)) hz
/-- Universal lower-bound characterization of `singleQuasiconcaveTheta` over `z ∈ S`. -/
@[simp, grind =] theorem le_singleQuasiconcaveTheta_iff {Z : Type*} {S : Finset Z} {hS : S.Nonempty}
    {ψ : E → ℝ} {m : ℝ} {uBar : E} {u : Z → E} {θ : ℝ} :
    θ ≤ singleQuasiconcaveTheta S hS ψ m uBar u ↔
      ∀ z ∈ S, θ ≤ nodalQuasiconcaveTheta ψ m uBar (u z) := by
  rw [singleQuasiconcaveTheta_def, Finset.le_inf'_iff]
/-- Under `m ≤ ψ uBar`, `singleQuasiconcaveTheta S hS ψ m uBar u ∈ Set.Icc 0 1`. -/
theorem singleQuasiconcaveTheta_mem_Icc {Z : Type*} {S : Finset Z} (hS : S.Nonempty)
    {ψ : E → ℝ} {m : ℝ} {uBar : E} {u : Z → E} (hm : m ≤ ψ uBar) :
    singleQuasiconcaveTheta S hS ψ m uBar u ∈ Icc (0 : ℝ) 1 := by
  have ⟨z₀, hz₀⟩ := hS
  exact ⟨Finset.le_inf' hS _ fun z _ ↦ nodalQuasiconcaveTheta_nonneg hm,
    (singleQuasiconcaveTheta_le hS hz₀).trans (nodalQuasiconcaveTheta_le_one ψ m uBar (u z₀))⟩
/-- If `m ≤ ψ (u z)` holds at every evaluation node `z ∈ S`, `singleQuasiconcaveTheta = 1`. -/
theorem singleQuasiconcaveTheta_eq_one_of_le {Z : Type*} {S : Finset Z} (hS : S.Nonempty)
    {ψ : E → ℝ} {m : ℝ} {uBar : E} {u : Z → E} (hadm : ∀ z ∈ S, m ≤ ψ (u z)) :
    singleQuasiconcaveTheta S hS ψ m uBar u = 1 := by
  have ⟨z₀, hz₀⟩ := hS
  apply le_antisymm
  · exact (singleQuasiconcaveTheta_le hS hz₀).trans_eq
      (nodalQuasiconcaveTheta_eq_one_of_le (hadm z₀ hz₀))
  · exact Finset.le_inf' hS _ fun z hz ↦ (nodalQuasiconcaveTheta_eq_one_of_le (hadm z hz)).ge
/-- Multi-constraint Zhang–Shu quasiconcave retention parameter over a finite constraint set
`C : Finset ι` and nonempty finite nodal set `S : Finset Z`, defaulting to `1` when `C = ∅`. -/
noncomputable def multiQuasiconcaveTheta {ι Z : Type*} (C : Finset ι) (S : Finset Z)
    (hS : S.Nonempty) (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) : ℝ :=
  if hC : C.Nonempty then
    C.inf' hC (fun c ↦ singleQuasiconcaveTheta S hS (ψ c) (m c) uBar u)
  else 1
/-- Definitional unfolding of `multiQuasiconcaveTheta`. -/
theorem multiQuasiconcaveTheta_def {ι Z : Type*} (C : Finset ι) (S : Finset Z)
    (hS : S.Nonempty) (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) :
    multiQuasiconcaveTheta C S hS ψ m uBar u =
      if hC : C.Nonempty then
        C.inf' hC (fun c ↦ singleQuasiconcaveTheta S hS (ψ c) (m c) uBar u)
      else 1 := rfl
/-- Over an empty constraint set, `multiQuasiconcaveTheta` defaults to `1`. -/
@[simp, grind =] theorem multiQuasiconcaveTheta_empty {ι Z : Type*} (S : Finset Z) (hS : S.Nonempty)
    (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) :
    multiQuasiconcaveTheta (∅ : Finset ι) S hS ψ m uBar u = 1 := by
  simp [multiQuasiconcaveTheta]
/-- For a nonempty constraint set `C`, `multiQuasiconcaveTheta` is the infimum over `c ∈ C` of
`singleQuasiconcaveTheta`. -/
theorem multiQuasiconcaveTheta_of_nonempty {ι Z : Type*} {C : Finset ι} (hC : C.Nonempty)
    (S : Finset Z) (hS : S.Nonempty) (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) :
    multiQuasiconcaveTheta C S hS ψ m uBar u =
      C.inf' hC (fun c ↦ singleQuasiconcaveTheta S hS (ψ c) (m c) uBar u) := by
  simp [multiQuasiconcaveTheta, hC]
/-- Over a singleton constraint set `{c}`, `multiQuasiconcaveTheta` reduces to
`singleQuasiconcaveTheta`. -/
@[simp, grind =]
theorem multiQuasiconcaveTheta_singleton {ι Z : Type*} (c : ι) (S : Finset Z) (hS : S.Nonempty)
    (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) :
    multiQuasiconcaveTheta {c} S hS ψ m uBar u =
      singleQuasiconcaveTheta S hS (ψ c) (m c) uBar u := by
  simp [multiQuasiconcaveTheta]
/-- For every active constraint `c ∈ C`, `multiQuasiconcaveTheta` is at most
`singleQuasiconcaveTheta` for `c`. -/
theorem multiQuasiconcaveTheta_le {ι Z : Type*} {C : Finset ι} {S : Finset Z} (hS : S.Nonempty)
    {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E} {u : Z → E} {c : ι} (hc : c ∈ C) :
    multiQuasiconcaveTheta C S hS ψ m uBar u ≤
      singleQuasiconcaveTheta S hS (ψ c) (m c) uBar u := by
  rw [multiQuasiconcaveTheta_of_nonempty ⟨c, hc⟩]
  exact Finset.inf'_le (fun d ↦ singleQuasiconcaveTheta S hS (ψ d) (m d) uBar u) hc
/-- For every `c ∈ C` and `z ∈ S`, `multiQuasiconcaveTheta` is at most
`nodalQuasiconcaveTheta (ψ c) (m c) uBar (u z)`. -/
theorem multiQuasiconcaveTheta_le_nodal {ι Z : Type*} {C : Finset ι} {S : Finset Z}
    (hS : S.Nonempty) {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E} {u : Z → E}
    {c : ι} (hc : c ∈ C) {z : Z} (hz : z ∈ S) :
    multiQuasiconcaveTheta C S hS ψ m uBar u ≤
      nodalQuasiconcaveTheta (ψ c) (m c) uBar (u z) :=
  (multiQuasiconcaveTheta_le hS hc).trans (singleQuasiconcaveTheta_le hS hz)
/-- **Range of `multiQuasiconcaveTheta`**: under `∀ c ∈ C, m c ≤ ψ c uBar`,
`multiQuasiconcaveTheta C S hS ψ m uBar u ∈ Set.Icc 0 1`. -/
theorem multiQuasiconcaveTheta_mem_Icc {ι Z : Type*} {C : Finset ι} {S : Finset Z}
    (hS : S.Nonempty) {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E} {u : Z → E}
    (hm : ∀ c ∈ C, m c ≤ ψ c uBar) :
    multiQuasiconcaveTheta C S hS ψ m uBar u ∈ Icc (0 : ℝ) 1 := by
  rw [multiQuasiconcaveTheta_def]
  split_ifs with hC
  · have ⟨c₀, hc₀⟩ := hC
    exact ⟨Finset.le_inf' hC _ fun c hc ↦ (singleQuasiconcaveTheta_mem_Icc hS (hm c hc)).1,
      (Finset.inf'_le _ hc₀).trans (singleQuasiconcaveTheta_mem_Icc hS (hm c₀ hc₀)).2⟩
  · exact right_mem_Icc.mpr zero_le_one
/-- **Exact smooth/admissible identity (`θ = 1`)**: when `m c ≤ ψ c (u z)` holds for all `c ∈ C`
and `z ∈ S`, `multiQuasiconcaveTheta` equals `1`. -/
theorem multiQuasiconcaveTheta_eq_one_of_le {ι Z : Type*} {C : Finset ι} {S : Finset Z}
    (hS : S.Nonempty) {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E} {u : Z → E}
    (hadm : ∀ c ∈ C, ∀ z ∈ S, m c ≤ ψ c (u z)) :
    multiQuasiconcaveTheta C S hS ψ m uBar u = 1 := by
  rw [multiQuasiconcaveTheta_def]
  split_ifs with hC
  · have ⟨c₀, hc₀⟩ := hC
    apply le_antisymm
    · exact (Finset.inf'_le _ hc₀).trans_eq (singleQuasiconcaveTheta_eq_one_of_le hS (hadm c₀ hc₀))
    · exact Finset.le_inf' hC _ fun c hc ↦
        (singleQuasiconcaveTheta_eq_one_of_le hS (hadm c hc)).ge
  · rfl
/-- **Exact smooth/admissible profile preservation**: when `m c ≤ ψ c (u z)` holds for all `c ∈ C`
and `z ∈ S`, the repaired quasiconcave scaling limiter leaves `u` completely unmodified. -/
theorem entropyScalingPath_multiQuasiconcaveTheta_eq_self {ι Z : Type*} {C : Finset ι}
    {S : Finset Z} (hS : S.Nonempty) {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E} {u : Z → E}
    (hadm : ∀ c ∈ C, ∀ z ∈ S, m c ≤ ψ c (u z)) :
    entropyScalingPath uBar u (multiQuasiconcaveTheta C S hS ψ m uBar u) = u := by
  rw [multiQuasiconcaveTheta_eq_one_of_le hS hadm, entropyScalingPath_one]
/-- Dual Carlier–Renac multi-constraint damping parameter `1 - multiQuasiconcaveTheta` for the
parameterization `(1 - d) • u + d • uBar`. -/
noncomputable def multiQuasiconcaveDamping {ι Z : Type*} (C : Finset ι) (S : Finset Z)
    (hS : S.Nonempty) (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) : ℝ :=
  1 - multiQuasiconcaveTheta C S hS ψ m uBar u
/-- Definitional unfolding of `multiQuasiconcaveDamping`. -/
theorem multiQuasiconcaveDamping_def {ι Z : Type*} (C : Finset ι) (S : Finset Z)
    (hS : S.Nonempty) (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) :
    multiQuasiconcaveDamping C S hS ψ m uBar u =
      1 - multiQuasiconcaveTheta C S hS ψ m uBar u := rfl
/-- Over an empty constraint set, `multiQuasiconcaveDamping` vanishes. -/
@[simp, grind =]
theorem multiQuasiconcaveDamping_empty {ι Z : Type*} (S : Finset Z) (hS : S.Nonempty)
    (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) :
    multiQuasiconcaveDamping (∅ : Finset ι) S hS ψ m uBar u = 0 := by
  simp [multiQuasiconcaveDamping]
/-- Under `∀ c ∈ C, m c ≤ ψ c uBar`, `multiQuasiconcaveDamping ∈ Set.Icc 0 1`. -/
theorem multiQuasiconcaveDamping_mem_Icc {ι Z : Type*} {C : Finset ι} {S : Finset Z}
    (hS : S.Nonempty) {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E} {u : Z → E}
    (hm : ∀ c ∈ C, m c ≤ ψ c uBar) :
    multiQuasiconcaveDamping C S hS ψ m uBar u ∈ Icc (0 : ℝ) 1 := by
  have hθ := multiQuasiconcaveTheta_mem_Icc (u := u) hS hm
  rw [multiQuasiconcaveDamping_def]; exact ⟨sub_nonneg.mpr hθ.2, sub_le_self 1 hθ.1⟩
/-- When all nodal bounds are already satisfied, `multiQuasiconcaveDamping = 0`. -/
theorem multiQuasiconcaveDamping_eq_zero_of_le {ι Z : Type*} {C : Finset ι} {S : Finset Z}
    (hS : S.Nonempty) {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E} {u : Z → E}
    (hadm : ∀ c ∈ C, ∀ z ∈ S, m c ≤ ψ c (u z)) :
    multiQuasiconcaveDamping C S hS ψ m uBar u = 0 := by
  rw [multiQuasiconcaveDamping_def, multiQuasiconcaveTheta_eq_one_of_le hS hadm, sub_self]
private lemma one_sub_inf'_eq_sup'_sub {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    1 - s.inf' hs f = s.sup' hs (fun a ↦ 1 - f a) := by
  apply le_antisymm
  · have hle : 1 - s.sup' hs (fun a ↦ 1 - f a) ≤ s.inf' hs f := by
      refine Finset.le_inf' hs _ fun a ha ↦ ?_
      linarith [Finset.le_sup' (fun b ↦ 1 - f b) ha]
    linarith
  · refine Finset.sup'_le hs _ fun a ha ↦ ?_
    linarith [Finset.inf'_le f ha]
/-- **Repaired Carlier–Renac `sup–sup–sInf` formula**: for a nonempty constraint set `C` with
`∀ c ∈ C, m c ≤ ψ c uBar`, `multiQuasiconcaveDamping` equals the nested supremum over `c ∈ C`
and `z ∈ S` of `sInf {d ∈ [0, 1] | m c ≤ ψ c ((1 - d) • u z + d • uBar)}`. -/
theorem multiQuasiconcaveDamping_eq_sup'_sInf {ι Z : Type*} {C : Finset ι} (hC : C.Nonempty)
    {S : Finset Z} (hS : S.Nonempty) {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E} {u : Z → E}
    (hm : ∀ c ∈ C, m c ≤ ψ c uBar) :
    multiQuasiconcaveDamping C S hS ψ m uBar u =
      C.sup' hC (fun c ↦ S.sup' hS fun z ↦
        sInf {d ∈ Icc (0 : ℝ) 1 | m c ≤ ψ c ((1 - d) • u z + d • uBar)}) := by
  rw [multiQuasiconcaveDamping_def, multiQuasiconcaveTheta_of_nonempty hC,
    one_sub_inf'_eq_sup'_sub]
  refine Finset.sup'_congr hC rfl fun c hc ↦ ?_
  rw [singleQuasiconcaveTheta_def, one_sub_inf'_eq_sup'_sub]
  exact Finset.sup'_congr hS rfl fun z _ ↦ one_sub_nodalQuasiconcaveTheta_eq_sInf (hm c hc)
/-- **Equivalence of Carlier–Renac damping and Zhang–Shu scaling**: for any field `v : X → E` and
point `x : X`, `(1 - d) • v x + d • uBar` with `d = multiQuasiconcaveDamping` coincides with
`entropyScalingPath uBar v (multiQuasiconcaveTheta ...) x`. -/
theorem damping_comb_eq_entropyScalingPath_apply {ι Z X : Type*} (C : Finset ι) (S : Finset Z)
    (hS : S.Nonempty) (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) (v : X → E) (x : X) :
    (1 - multiQuasiconcaveDamping C S hS ψ m uBar u) • v x +
        multiQuasiconcaveDamping C S hS ψ m uBar u • uBar =
      entropyScalingPath uBar v (multiQuasiconcaveTheta C S hS ψ m uBar u) x := by
  rw [multiQuasiconcaveDamping_def, entropyScalingPath_apply]; module
/-- Pointwise equivalence of Carlier–Renac damping and Zhang–Shu scaling on the limited field `u`
itself. -/
@[simp] theorem damping_comb_eq_entropyScalingPath {ι Z : Type*} (C : Finset ι) (S : Finset Z)
    (hS : S.Nonempty) (ψ : ι → E → ℝ) (m : ι → ℝ) (uBar : E) (u : Z → E) (z : Z) :
    (1 - multiQuasiconcaveDamping C S hS ψ m uBar u) • u z +
        multiQuasiconcaveDamping C S hS ψ m uBar u • uBar =
      entropyScalingPath uBar u (multiQuasiconcaveTheta C S hS ψ m uBar u) z :=
  damping_comb_eq_entropyScalingPath_apply C S hS ψ m uBar u u z

end RepairedLimiter

/-! ### 4. Cell-Average and Discrete Quadrature Conservation Preservation -/

section MeasureAveragePreservation
variable {Z X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- **Measure-theoretic cell-average preservation**: limiting an integrable field `v : X → E`
around its cell average `uBar = ⨍ y in K, v y ∂μ` via `multiQuasiconcaveTheta` preserves the exact
cell average over `K`. -/
theorem setAverage_multiQuasiconcaveTheta {ι : Type*} [CompleteSpace E] {μ : Measure X}
    {K : Set X} (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) {v : X → E} (hv : IntegrableOn v K μ)
    (C : Finset ι) (S : Finset Z) (hS : S.Nonempty) (ψ : ι → E → ℝ) (m : ι → ℝ) (u : Z → E) :
    ⨍ x in K,
        entropyScalingPath (⨍ y in K, v y ∂μ) v
          (multiQuasiconcaveTheta C S hS ψ m (⨍ y in K, v y ∂μ) u) x ∂μ =
      ⨍ y in K, v y ∂μ :=
  setAverage_entropyScalingPath hK0 hKtop hv _

end MeasureAveragePreservation

section DiscreteConservation
variable {Z E : Type*} [AddCommGroup E] [Module ℝ E]
/-- **General discrete quadrature cell-average preservation**: for any finite index set `s` with
weights `w : κ → ℝ` summing to `1`, if `∑ j ∈ s, w j • u (pts j) = uBar`, then scaling `u` around
`uBar` by any `θ : ℝ` preserves `∑ j ∈ s, w j • entropyScalingPath uBar u θ (pts j) = uBar`. -/
theorem quadrature_entropyScalingPath_eq {κ : Type*} (s : Finset κ) {w : κ → ℝ} {pts : κ → Z}
    {u : Z → E} {uBar : E} (hw : ∑ j ∈ s, w j = 1) (hquad : ∑ j ∈ s, w j • u (pts j) = uBar)
    (θ : ℝ) :
    ∑ j ∈ s, w j • entropyScalingPath uBar u θ (pts j) = uBar := by
  have hterm : ∀ j ∈ s,
      w j • entropyScalingPath uBar u θ (pts j) =
        w j • ((1 - θ) • uBar) + θ • (w j • u (pts j)) := fun j _ ↦ by
    rw [entropyScalingPath_eq_convex_comb]; module
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul, hw,
    ← Finset.smul_sum, hquad]
  module

/-- **Split volume-and-surface quadrature cell-average preservation**: for any weights
`ν : Fin Nv → ℝ` and `β : Fin Nf → ℝ` satisfying `(∑ i, ν i) + (∑ k, β k) = 1`, if
`(∑ i, ν i • u (y i)) + (∑ k, β k • u (x k)) = uBar`, then scaling `u` around `uBar` by any
`θ : ℝ` preserves `(∑ i, ν i • ũ (y i)) + (∑ k, β k • ũ (x k)) = uBar`. -/
theorem split_quadrature_entropyScalingPath_eq {Nv Nf : ℕ} {ν : Fin Nv → ℝ} {β : Fin Nf → ℝ}
    {y : Fin Nv → Z} {x : Fin Nf → Z} {u : Z → E} {uBar : E}
    (hsum : (∑ i, ν i) + (∑ k, β k) = 1)
    (hquad : (∑ i, ν i • u (y i)) + (∑ k, β k • u (x k)) = uBar) (θ : ℝ) :
    (∑ i, ν i • entropyScalingPath uBar u θ (y i)) +
        (∑ k, β k • entropyScalingPath uBar u θ (x k)) = uBar := by
  have hw : ∑ p : Fin Nv ⊕ Fin Nf, Sum.elim ν β p = 1 := by
    simpa [Fintype.sum_sum_type] using hsum
  have hq : ∑ p : Fin Nv ⊕ Fin Nf, Sum.elim ν β p • u (Sum.elim y x p) = uBar := by
    simpa [Fintype.sum_sum_type] using hquad
  simpa [Fintype.sum_sum_type] using
    quadrature_entropyScalingPath_eq Finset.univ hw hq θ
/-- Split quadrature preservation specialized to `multiQuasiconcaveTheta`. -/
theorem split_quadrature_multiQuasiconcaveTheta_eq {ι : Type*} {Nv Nf : ℕ}
    (C : Finset ι) (S : Finset Z) (hS : S.Nonempty) (ψ : ι → E → ℝ) (m : ι → ℝ)
    {ν : Fin Nv → ℝ} {β : Fin Nf → ℝ} {y : Fin Nv → Z} {x : Fin Nf → Z} {u : Z → E} {uBar : E}
    (hsum : (∑ i, ν i) + (∑ k, β k) = 1)
    (hquad : (∑ i, ν i • u (y i)) + (∑ k, β k • u (x k)) = uBar) :
    let θ := multiQuasiconcaveTheta C S hS ψ m uBar u
    (∑ i, ν i • entropyScalingPath uBar u θ (y i)) +
        (∑ k, β k • entropyScalingPath uBar u θ (x k)) = uBar :=
  split_quadrature_entropyScalingPath_eq hsum hquad _
/-- **Cellwise discrete conservation under scaling limiting**: if the unlimited update `uNext`
satisfies the discrete conservation balance
`uBarNext = uBarPrev - Δt • ∑ k, s k • flux k` with quadrature cell average `uBarNext`, then the
scaled update `entropyScalingPath uBarNext uNext θ` satisfies the identical discrete conservation
law for every `θ : ℝ`. -/
theorem cell_conservation_of_entropyScalingPath {Nv Nf : ℕ} {ν : Fin Nv → ℝ} {β s : Fin Nf → ℝ}
    {y : Fin Nv → Z} {x : Fin Nf → Z} {uNext : Z → E} {uBarPrev uBarNext : E}
    {flux : Fin Nf → E} {Δt : ℝ}
    (hsum : (∑ i, ν i) + (∑ k, β k) = 1)
    (hquad : (∑ i, ν i • uNext (y i)) + (∑ k, β k • uNext (x k)) = uBarNext)
    (hcons : uBarNext = uBarPrev - Δt • ∑ k, s k • flux k) (θ : ℝ) :
    (∑ i, ν i • entropyScalingPath uBarNext uNext θ (y i)) +
        (∑ k, β k • entropyScalingPath uBarNext uNext θ (x k)) =
      uBarPrev - Δt • ∑ k, s k • flux k :=
  (split_quadrature_entropyScalingPath_eq hsum hquad θ).trans hcons

end DiscreteConservation

/-! ### 5. Attainment, Simultaneous Enforcement, and Sequential Composition -/

section AttainmentAndEnforcement
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- **Attainment (`IsGreatest`) of `nodalQuasiconcaveTheta`**: if `m ≤ ψ uBar` and the ray
composition `t ↦ ψ ((1 - t) • uBar + t • uZ)` is upper semicontinuous on `[0, 1]`, then
`nodalQuasiconcaveTheta ψ m uBar uZ` is the greatest element of
`{t ∈ [0, 1] | m ≤ ψ ((1 - t) • uBar + t • uZ)}`. -/
theorem isGreatest_nodalQuasiconcaveTheta {ψ : E → ℝ} {m : ℝ} {uBar uZ : E}
    (hm : m ≤ ψ uBar)
    (husc : UpperSemicontinuousOn (fun t : ℝ ↦ ψ ((1 - t) • uBar + t • uZ)) (Icc 0 1)) :
    IsGreatest {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • uBar + t • uZ)}
      (nodalQuasiconcaveTheta ψ m uBar uZ) := by
  have hcomp : IsCompact {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • uBar + t • uZ)} :=
    husc.isCompact_inter_preimage_Ici isCompact_Icc m
  have hne : {t ∈ Icc (0 : ℝ) 1 | m ≤ ψ ((1 - t) • uBar + t • uZ)}.Nonempty :=
    ⟨0, left_mem_Icc.mpr zero_le_one, by simpa using hm⟩
  exact hcomp.isGreatest_sSup hne
/-- **Ray interval admissibility**: if `ψ` is quasiconcave on `D`, `uBar ∈ D`, `u z ∈ D`,
`m ≤ ψ uBar`, and `t ↦ ψ ((1 - t) • uBar + t • u z)` is upper semicontinuous on `[0, 1]`, then
every retention factor `θ ∈ [0, nodalQuasiconcaveTheta ψ m uBar (u z)]` satisfies both
`entropyScalingPath uBar u θ z ∈ D` and `m ≤ ψ (entropyScalingPath uBar u θ z)`. -/
theorem le_apply_entropyScalingPath_of_le_nodalQuasiconcaveTheta {Z : Type*} {D : Set E}
    {ψ : E → ℝ} {m θ : ℝ} {uBar : E} {u : Z → E} {z : Z}
    (hψ : QuasiconcaveOn ℝ D ψ) (huBar : uBar ∈ D) (huz : u z ∈ D) (hm : m ≤ ψ uBar)
    (husc : UpperSemicontinuousOn (fun t : ℝ ↦ ψ ((1 - t) • uBar + t • u z)) (Icc 0 1))
    (hθ : θ ∈ Icc 0 (nodalQuasiconcaveTheta ψ m uBar (u z))) :
    entropyScalingPath uBar u θ z ∈ D ∧ m ≤ ψ (entropyScalingPath uBar u θ z) := by
  set θStar := nodalQuasiconcaveTheta ψ m uBar (u z)
  have hgreat := isGreatest_nodalQuasiconcaveTheta hm husc
  have hStar_mem : θStar ∈ Icc (0 : ℝ) 1 ∧ m ≤ ψ ((1 - θStar) • uBar + θStar • u z) := hgreat.1
  rcases hStar_mem.1.1.eq_or_lt with h0 | hpos
  · have hθ0 : θ = 0 := le_antisymm (hθ.2.trans_eq h0.symm) hθ.1
    rw [hθ0, entropyScalingPath_zero]; exact ⟨huBar, hm⟩
  · set α : ℝ := θ / θStar
    have hα0 : 0 ≤ α := div_nonneg hθ.1 hpos.le
    have hα1 : α ≤ 1 := (div_le_one hpos).mpr hθ.2
    let vStar : E := (1 - θStar) • uBar + θStar • u z
    have hvStar_D : vStar ∈ D :=
      hψ.convex huBar huz (sub_nonneg.mpr hStar_mem.1.2) hStar_mem.1.1 (sub_add_cancel 1 θStar)
    have hcomb : (1 - α) • uBar + α • vStar = entropyScalingPath uBar u θ z := by
      dsimp only [vStar]; rw [entropyScalingPath_eq_convex_comb, smul_add, smul_smul, smul_smul,
        div_mul_cancel₀ θ hpos.ne']
      have h1 : (1 - α) • uBar + (α * (1 - θStar)) • uBar = (1 - θ) • uBar := by
        rw [← add_smul]
        congr 1
        dsimp only [α]
        field_simp [hpos.ne']
        ring
      rw [← add_assoc, h1]
    rw [← hcomb]
    exact hψ m ⟨huBar, hm⟩ ⟨hvStar_D, hStar_mem.2⟩ (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
/-- **Simultaneous multi-quasiconcave bound enforcement (ray upper-semicontinuous form)**: for any
convex domain `D : Set E` containing `uBar` and `u z` (`z ∈ S`), if every constraint `ψ c` (`c ∈ C`)
is quasiconcave on `D` with `m c ≤ ψ c uBar` and ray-wise upper semicontinuous on `[0, 1]`, then
scaling `u` around `uBar` by `θ = multiQuasiconcaveTheta C S hS ψ m uBar u` keeps
`entropyScalingPath uBar u θ z ∈ D` for all `z ∈ S` and enforces `m c ≤ ψ c (...)` simultaneously
for all `c ∈ C` and `z ∈ S`. -/
theorem multiQuasiconcaveTheta_mem_and_le_of_usc {ι Z : Type*} {C : Finset ι} {S : Finset Z}
    (hS : S.Nonempty) {D : Set E} {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E} {u : Z → E}
    (hD : Convex ℝ D) (huBar : uBar ∈ D) (hu : ∀ z ∈ S, u z ∈ D)
    (hψ : ∀ c ∈ C, QuasiconcaveOn ℝ D (ψ c)) (hm : ∀ c ∈ C, m c ≤ ψ c uBar)
    (husc : ∀ c ∈ C, ∀ z ∈ S,
      UpperSemicontinuousOn (fun t : ℝ ↦ ψ c ((1 - t) • uBar + t • u z)) (Icc 0 1)) :
    let θ := multiQuasiconcaveTheta C S hS ψ m uBar u
    (∀ z ∈ S, entropyScalingPath uBar u θ z ∈ D) ∧
      (∀ c ∈ C, ∀ z ∈ S, m c ≤ ψ c (entropyScalingPath uBar u θ z)) := by
  intro θ
  have hθ_mem : θ ∈ Icc (0 : ℝ) 1 := multiQuasiconcaveTheta_mem_Icc hS hm
  refine ⟨fun z hz ↦ entropyScalingPath_mem hD huBar (hu z hz) hθ_mem, fun c hc z hz ↦ ?_⟩
  exact (le_apply_entropyScalingPath_of_le_nodalQuasiconcaveTheta (hψ c hc) huBar (hu z hz)
    (hm c hc) (husc c hc z hz) ⟨hθ_mem.1, multiQuasiconcaveTheta_le_nodal hS hc hz⟩).2

section TopologicalVectorSpace
variable [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
/-- **Simultaneous multi-quasiconcave bound enforcement (`ContinuousOn` form)**: in any topological
real module with continuous addition and scalar multiplication, if `D : Set E` is convex with
`uBar ∈ D` and `∀ z ∈ S, u z ∈ D`, and each `ψ c` (`c ∈ C`) is quasiconcave and continuous on `D`
with `m c ≤ ψ c uBar`, then scaling by `multiQuasiconcaveTheta` keeps all nodal values in `D` and
simultaneously enforces `m c ≤ ψ c (entropyScalingPath uBar u θ z)` for all `c ∈ C` and `z ∈ S`. -/
theorem multiQuasiconcaveTheta_mem_and_le_of_continuousOn {ι Z : Type*} {C : Finset ι}
    {S : Finset Z} (hS : S.Nonempty) {D : Set E} {ψ : ι → E → ℝ} {m : ι → ℝ} {uBar : E}
    {u : Z → E} (hD : Convex ℝ D) (huBar : uBar ∈ D) (hu : ∀ z ∈ S, u z ∈ D)
    (hψ : ∀ c ∈ C, QuasiconcaveOn ℝ D (ψ c)) (hm : ∀ c ∈ C, m c ≤ ψ c uBar)
    (hcont : ∀ c ∈ C, ContinuousOn (ψ c) D) :
    let θ := multiQuasiconcaveTheta C S hS ψ m uBar u
    (∀ z ∈ S, entropyScalingPath uBar u θ z ∈ D) ∧
      (∀ c ∈ C, ∀ z ∈ S, m c ≤ ψ c (entropyScalingPath uBar u θ z)) := by
  refine multiQuasiconcaveTheta_mem_and_le_of_usc hS hD huBar hu hψ hm fun c hc z hz ↦ ?_
  have hγ_cont : Continuous (fun t : ℝ ↦ (1 - t) • uBar + t • u z) :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hmaps : MapsTo (fun t : ℝ ↦ (1 - t) • uBar + t • u z) (Icc (0 : ℝ) 1) D :=
    fun t ht ↦ hD huBar (hu z hz) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  exact ((hcont c hc).comp hγ_cont.continuousOn hmaps).upperSemicontinuousOn

end TopologicalVectorSpace

/-! ### 6. Sequential Domain-Refining Limiter Composition -/
/-- Composing two `entropyScalingPath` operations centered at the same state `uBar` multiplies
their retention parameters (`θ₁ * θ₂`). -/
@[simp, grind =] theorem entropyScalingPath_comp {X : Type*} (uBar : E) (u : X → E) (θ₁ θ₂ : ℝ) :
    entropyScalingPath uBar (entropyScalingPath uBar u θ₁) θ₂ =
      entropyScalingPath uBar u (θ₁ * θ₂) := by
  ext x; simp only [entropyScalingPath_apply]
  module

/-- Multi-stage sequential scaling limiter folding a list of retention parameters `θs : List ℝ`
around a common cell average `uBar`. -/
def sequentialEntropyScaling {X : Type*} (uBar : E) (u : X → E) (θs : List ℝ) : X → E :=
  θs.foldl (fun v θ ↦ entropyScalingPath uBar v θ) u
/-- Definitional unfolding of `sequentialEntropyScaling`. -/
theorem sequentialEntropyScaling_def {X : Type*} (uBar : E) (u : X → E) (θs : List ℝ) :
    sequentialEntropyScaling uBar u θs =
      θs.foldl (fun v θ ↦ entropyScalingPath uBar v θ) u := rfl
/-- Folding an empty list of retention parameters leaves `u` unchanged. -/
@[simp, grind =] theorem sequentialEntropyScaling_nil {X : Type*} (uBar : E) (u : X → E) :
    sequentialEntropyScaling uBar u [] = u := rfl
/-- Cons recurrence for `sequentialEntropyScaling` applying `entropyScalingPath uBar u θ` first. -/
@[simp, grind =]
theorem sequentialEntropyScaling_cons {X : Type*} (uBar : E) (u : X → E) (θ : ℝ) (θs : List ℝ) :
    sequentialEntropyScaling uBar u (θ :: θs) =
      sequentialEntropyScaling uBar (entropyScalingPath uBar u θ) θs := rfl
private lemma foldl_entropyScalingPath_eq {X : Type*} (uBar : E) (u : X → E) :
    ∀ (θs : List ℝ) (α : ℝ),
      θs.foldl (fun v θ ↦ entropyScalingPath uBar v θ) (entropyScalingPath uBar u α) =
        entropyScalingPath uBar u (α * θs.prod)
  | [], α => by simp
  | θ :: rest, α => by
    simp only [List.foldl_cons, entropyScalingPath_comp, List.prod_cons, ← mul_assoc]
    exact foldl_entropyScalingPath_eq uBar u rest (α * θ)
/-- **Multi-stage sequential scaling collapse**: any cascade of scaling limiters centered at `uBar`
reduces to a single `entropyScalingPath` with retention factor `θs.prod`. -/
theorem sequentialEntropyScaling_eq_prod {X : Type*} (uBar : E) (u : X → E) (θs : List ℝ) :
    sequentialEntropyScaling uBar u θs = entropyScalingPath uBar u θs.prod := by
  have h := foldl_entropyScalingPath_eq uBar u θs 1
  simpa [sequentialEntropyScaling_def, one_mul] using h
/-- **Discrete quadrature cell-average preservation for multi-stage sequential scaling**: if
`(∑ i, ν i • u (y i)) + (∑ k, β k • u (x k)) = uBar` with `(∑ i, ν i) + (∑ k, β k) = 1`, then
any multi-stage sequential scaling `sequentialEntropyScaling uBar u θs` preserves `uBar`. -/
theorem split_quadrature_sequentialEntropyScaling_eq {Z : Type*} {Nv Nf : ℕ}
    {ν : Fin Nv → ℝ} {β : Fin Nf → ℝ} {y : Fin Nv → Z} {x : Fin Nf → Z} {u : Z → E} {uBar : E}
    (hsum : (∑ i, ν i) + (∑ k, β k) = 1)
    (hquad : (∑ i, ν i • u (y i)) + (∑ k, β k • u (x k)) = uBar) (θs : List ℝ) :
    (∑ i, ν i • sequentialEntropyScaling uBar u θs (y i)) +
        (∑ k, β k • sequentialEntropyScaling uBar u θs (x k)) = uBar := by
  rw [sequentialEntropyScaling_eq_prod]
  exact split_quadrature_entropyScalingPath_eq hsum hquad θs.prod
/-- **Two-stage domain-refining quasiconcave limiter composition** (e.g., density/pressure
positivity into `D₁` followed by specific-entropy limiting on `D₁`): if Stage 1 scales `u` by
`θ₁ ∈ [0, multiQuasiconcaveTheta C₁ S hS ψ₁ m₁ uBar u]` so that `u₁ = entropyScalingPath uBar u θ₁`
satisfies `∀ z ∈ S, u₁ z ∈ D₁` on a refined convex domain `D₁` (`uBar ∈ D₁`), and Stage 2 scales
`u₁` by `θ₂ = multiQuasiconcaveTheta C₂ S hS ψ₂ m₂ uBar u₁` for quasiconcave constraints `ψ₂`
defined on `D₁`, then `u₂ = entropyScalingPath uBar u₁ θ₂` equals
`entropyScalingPath uBar u (θ₁ * θ₂)`, keeps `u₂ z ∈ D₁ ∩ D₀`, preserves discrete quadrature cell
averages, retains all Stage-1 bounds `m₁ c₁ ≤ ψ₁ c₁ (u₂ z)`, and simultaneously enforces all
Stage-2 bounds `m₂ c₂ ≤ ψ₂ c₂ (u₂ z)`. -/
theorem twoStage_quasiconcave_limiter_mem_and_le {ι₁ ι₂ Z : Type*}
    {C₁ : Finset ι₁} {C₂ : Finset ι₂} {S : Finset Z} (hS : S.Nonempty)
    {D₀ D₁ : Set E} {ψ₁ : ι₁ → E → ℝ} {m₁ : ι₁ → ℝ} {ψ₂ : ι₂ → E → ℝ} {m₂ : ι₂ → ℝ}
    {uBar : E} {u : Z → E} {θ₁ : ℝ}
    (hD₀ : Convex ℝ D₀) (huBar₀ : uBar ∈ D₀) (hu₀ : ∀ z ∈ S, u z ∈ D₀)
    (hψ₁ : ∀ c₁ ∈ C₁, QuasiconcaveOn ℝ D₀ (ψ₁ c₁)) (hm₁ : ∀ c₁ ∈ C₁, m₁ c₁ ≤ ψ₁ c₁ uBar)
    (husc₁ : ∀ c₁ ∈ C₁, ∀ z ∈ S,
      UpperSemicontinuousOn (fun t : ℝ ↦ ψ₁ c₁ ((1 - t) • uBar + t • u z)) (Icc 0 1))
    (hθ₁ : θ₁ ∈ Icc 0 (multiQuasiconcaveTheta C₁ S hS ψ₁ m₁ uBar u))
    (hD₁ : Convex ℝ D₁) (huBar₁ : uBar ∈ D₁)
    (hu₁_mem : ∀ z ∈ S, entropyScalingPath uBar u θ₁ z ∈ D₁)
    (hψ₂ : ∀ c₂ ∈ C₂, QuasiconcaveOn ℝ D₁ (ψ₂ c₂)) (hm₂ : ∀ c₂ ∈ C₂, m₂ c₂ ≤ ψ₂ c₂ uBar)
    (husc₂ : ∀ c₂ ∈ C₂, ∀ z ∈ S,
      UpperSemicontinuousOn (fun t : ℝ ↦
        ψ₂ c₂ ((1 - t) • uBar + t • entropyScalingPath uBar u θ₁ z)) (Icc 0 1)) :
    let u₁ := entropyScalingPath uBar u θ₁
    let θ₂ := multiQuasiconcaveTheta C₂ S hS ψ₂ m₂ uBar u₁
    let u₂ := entropyScalingPath uBar u₁ θ₂
    u₂ = entropyScalingPath uBar u (θ₁ * θ₂) ∧
      θ₁ * θ₂ ∈ Icc (0 : ℝ) 1 ∧
      (∀ z ∈ S, u₂ z ∈ D₀ ∧ u₂ z ∈ D₁) ∧
      (∀ c₁ ∈ C₁, ∀ z ∈ S, m₁ c₁ ≤ ψ₁ c₁ (u₂ z)) ∧
      (∀ c₂ ∈ C₂, ∀ z ∈ S, m₂ c₂ ≤ ψ₂ c₂ (u₂ z)) := by
  intro u₁ θ₂ u₂
  have hθ₁_le_one : θ₁ ≤ 1 := hθ₁.2.trans (multiQuasiconcaveTheta_mem_Icc hS hm₁).2
  have hθ₂_mem : θ₂ ∈ Icc (0 : ℝ) 1 := multiQuasiconcaveTheta_mem_Icc hS hm₂
  have hprod_le_θ₁ : θ₁ * θ₂ ≤ θ₁ := mul_le_of_le_one_right hθ₁.1 hθ₂_mem.2
  have hprod_mem : θ₁ * θ₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hθ₁.1 hθ₂_mem.1, hprod_le_θ₁.trans hθ₁_le_one⟩
  have hstage2 := multiQuasiconcaveTheta_mem_and_le_of_usc hS hD₁ huBar₁ hu₁_mem hψ₂ hm₂ husc₂
  have hcomp : u₂ = entropyScalingPath uBar u (θ₁ * θ₂) := entropyScalingPath_comp uBar u θ₁ θ₂
  refine ⟨hcomp, hprod_mem, fun z hz ↦ ?_, fun c₁ hc₁ z hz ↦ ?_, hstage2.2⟩
  · exact ⟨hcomp ▸ entropyScalingPath_mem hD₀ huBar₀ (hu₀ z hz) hprod_mem, hstage2.1 z hz⟩
  · rw [hcomp]
    have hle_nodal : θ₁ * θ₂ ≤ nodalQuasiconcaveTheta (ψ₁ c₁) (m₁ c₁) uBar (u z) :=
      hprod_le_θ₁.trans (hθ₁.2.trans (multiQuasiconcaveTheta_le_nodal hS hc₁ hz))
    exact (le_apply_entropyScalingPath_of_le_nodalQuasiconcaveTheta (hψ₁ c₁ hc₁) huBar₀ (hu₀ z hz)
      (hm₁ c₁ hc₁) (husc₁ c₁ hc₁ z hz) ⟨hprod_mem.1, hle_nodal⟩).2
/-- Specialization of `twoStage_quasiconcave_limiter_mem_and_le` where Stage 1 uses the exact
parameter `θ₁ = multiQuasiconcaveTheta C₁ S hS ψ₁ m₁ uBar u` and Stage 2 acts on the convex
superlevel domain `D₁ = {v ∈ D₀ | ∀ c₁ ∈ C₁, m₁ c₁ ≤ ψ₁ c₁ v}`. -/
theorem twoStage_superlevel_quasiconcave_limiter {ι₁ ι₂ Z : Type*}
    {C₁ : Finset ι₁} {C₂ : Finset ι₂} {S : Finset Z} (hS : S.Nonempty)
    {D₀ : Set E} {ψ₁ : ι₁ → E → ℝ} {m₁ : ι₁ → ℝ} {ψ₂ : ι₂ → E → ℝ} {m₂ : ι₂ → ℝ}
    {uBar : E} {u : Z → E}
    (hD₀ : Convex ℝ D₀) (huBar₀ : uBar ∈ D₀) (hu₀ : ∀ z ∈ S, u z ∈ D₀)
    (hψ₁ : ∀ c₁ ∈ C₁, QuasiconcaveOn ℝ D₀ (ψ₁ c₁)) (hm₁ : ∀ c₁ ∈ C₁, m₁ c₁ ≤ ψ₁ c₁ uBar)
    (husc₁ : ∀ c₁ ∈ C₁, ∀ z ∈ S,
      UpperSemicontinuousOn (fun t : ℝ ↦ ψ₁ c₁ ((1 - t) • uBar + t • u z)) (Icc 0 1))
    (hψ₂ : ∀ c₂ ∈ C₂, QuasiconcaveOn ℝ {v ∈ D₀ | ∀ c₁ ∈ C₁, m₁ c₁ ≤ ψ₁ c₁ v} (ψ₂ c₂))
    (hm₂ : ∀ c₂ ∈ C₂, m₂ c₂ ≤ ψ₂ c₂ uBar)
    (husc₂ : ∀ c₂ ∈ C₂, ∀ z ∈ S,
      UpperSemicontinuousOn (fun t : ℝ ↦ ψ₂ c₂ ((1 - t) • uBar +
        t • entropyScalingPath uBar u (multiQuasiconcaveTheta C₁ S hS ψ₁ m₁ uBar u) z))
        (Icc 0 1)) :
    let θ₁ := multiQuasiconcaveTheta C₁ S hS ψ₁ m₁ uBar u
    let u₁ := entropyScalingPath uBar u θ₁
    let θ₂ := multiQuasiconcaveTheta C₂ S hS ψ₂ m₂ uBar u₁
    let u₂ := entropyScalingPath uBar u₁ θ₂
    u₂ = entropyScalingPath uBar u (θ₁ * θ₂) ∧
      (∀ z ∈ S, u₂ z ∈ D₀) ∧
      (∀ c₁ ∈ C₁, ∀ z ∈ S, m₁ c₁ ≤ ψ₁ c₁ (u₂ z)) ∧
      (∀ c₂ ∈ C₂, ∀ z ∈ S, m₂ c₂ ≤ ψ₂ c₂ (u₂ z)) := by
  intro θ₁ u₁ θ₂ u₂
  let D₁ : Set E := {v ∈ D₀ | ∀ c₁ ∈ C₁, m₁ c₁ ≤ ψ₁ c₁ v}
  have hD₁ : Convex ℝ D₁ := fun x hx y hy a b ha hb hab ↦
    ⟨hD₀ hx.1 hy.1 ha hb hab,
      fun c₁ hc₁ ↦ (hψ₁ c₁ hc₁ (m₁ c₁) ⟨hx.1, hx.2 c₁ hc₁⟩ ⟨hy.1, hy.2 c₁ hc₁⟩ ha hb hab).2⟩
  have hstage1 := multiQuasiconcaveTheta_mem_and_le_of_usc hS hD₀ huBar₀ hu₀ hψ₁ hm₁ husc₁
  have hθ₁_mem : θ₁ ∈ Icc 0 θ₁ := ⟨(multiQuasiconcaveTheta_mem_Icc hS hm₁).1, le_rfl⟩
  have h2 := twoStage_quasiconcave_limiter_mem_and_le hS hD₀ huBar₀ hu₀ hψ₁ hm₁ husc₁ hθ₁_mem
    hD₁ ⟨huBar₀, hm₁⟩ (fun z hz ↦ ⟨hstage1.1 z hz, fun c₁ hc₁ ↦ hstage1.2 c₁ hc₁ z hz⟩)
    hψ₂ hm₂ husc₂
  exact ⟨h2.1, fun z hz ↦ (h2.2.2.1 z hz).1, h2.2.2.2.1, h2.2.2.2.2⟩

end AttainmentAndEnforcement

section SequentialMeasurePreservation
variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- **Measure-theoretic cell-average preservation for multi-stage sequential scaling**: any list
of scaling factors `θs : List ℝ` centered at `⨍ y in K, v y ∂μ` preserves the cell average over
`K`. -/
theorem setAverage_sequentialEntropyScaling [CompleteSpace F] {μ : Measure X} {K : Set X}
    (hK0 : μ K ≠ 0) (hKtop : μ K ≠ ⊤) {v : X → F} (hv : IntegrableOn v K μ) (θs : List ℝ) :
    ⨍ x in K, sequentialEntropyScaling (⨍ y in K, v y ∂μ) v θs x ∂μ = ⨍ y in K, v y ∂μ := by
  simp_rw [sequentialEntropyScaling_eq_prod]
  exact setAverage_entropyScalingPath hK0 hKtop hv θs.prod

end SequentialMeasurePreservation

/-! ### 7. SSPRK Convex-Combination Invariant-Domain Preservation -/

section SSPRKInvariantDomain
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
/-- **Shu–Osher SSPRK convex invariant-domain preservation**: if `B : Set V` is convex and forward
Euler `forwardEulerStep L τ` maps `B` into `B` for every step `τ ∈ [0, τ_FE]`, then for any
`s`-stage Shu–Osher tableau `(α, β)` with `0 ≤ α i k`, `∑ k : Fin i, α i k = 1`, `0 ≤ β i k`,
`0 ≤ Δt`, and `Δt * β i k ≤ τ_FE * α i k`, every stage `shuOsherStages α β L Δt u₀ i` (`i ≤ s`)
remains in `B` whenever `u₀ ∈ B`. -/
theorem shuOsherStages_mem_convex {B : Set V} {L : V → V} {α β : ℕ → ℕ → ℝ}
    {τ_FE Δt : ℝ} {s : ℕ} {u₀ : V} (hB : Convex ℝ B) (hu₀ : u₀ ∈ B)
    (hFE : ∀ τ ∈ Icc 0 τ_FE, ∀ v ∈ B, forwardEulerStep L τ v ∈ B)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt)
    (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) :
    ∀ i ≤ s, shuOsherStages α β L Δt u₀ i ∈ B := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero =>
      rw [shuOsherStages_zero]; exact hu₀
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      let v : Fin (m + 1) → V := fun k ↦
        if α (m + 1) k = 0 then u₀
        else forwardEulerStep L (Δt * β (m + 1) k / α (m + 1) k) (shuOsherStages α β L Δt u₀ k)
      have hterm : ∀ k : Fin (m + 1),
          α (m + 1) k • shuOsherStages α β L Δt u₀ k +
              (Δt * β (m + 1) k) • L (shuOsherStages α β L Δt u₀ k) =
            α (m + 1) k • v k := fun k ↦ by
        by_cases hα0 : α (m + 1) k = 0
        · have hΔβ0 : Δt * β (m + 1) k = 0 := le_antisymm
            (by simpa [hα0] using hcfl (m + 1) hm1 hi k)
            (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k))
          simp [v, hα0, hΔβ0]
        · simp only [v, hα0, ↓reduceIte, forwardEulerStep_apply, smul_add, smul_smul]
          rw [mul_div_cancel₀ _ hα0]
      have hv_mem : ∀ k ∈ (Finset.univ : Finset (Fin (m + 1))), v k ∈ B := fun k _ ↦ by
        rcases (hα_nonneg (m + 1) hm1 hi k).eq_or_lt with hα0 | hα_pos
        · simp [v, ← hα0, hu₀]
        · simp only [v, hα_pos.ne', ↓reduceIte]
          have hτ : Δt * β (m + 1) k / α (m + 1) k ∈ Icc 0 τ_FE :=
            ⟨div_nonneg (mul_nonneg hΔt (hβ_nonneg (m + 1) hm1 hi k)) hα_pos.le,
              (div_le_iff₀ hα_pos).mpr (hcfl (m + 1) hm1 hi k)⟩
          exact hFE _ hτ _ (ih k k.2 ((Nat.le_of_lt_succ k.2).trans (Nat.le_of_succ_le hi)))
      rw [shuOsherStages_succ, Finset.sum_congr rfl fun k _ ↦ hterm k]
      exact hB.sum_mem (fun k _ ↦ hα_nonneg (m + 1) hm1 hi k) (hα_sum (m + 1) hm1 hi) hv_mem
/-- Final-stage (`i = s`) invariant-domain corollary of `shuOsherStages_mem_convex`. -/
theorem shuOsherStages_final_mem_convex {B : Set V} {L : V → V} {α β : ℕ → ℕ → ℝ}
    {τ_FE Δt : ℝ} {s : ℕ} {u₀ : V} (hB : Convex ℝ B) (hu₀ : u₀ ∈ B)
    (hFE : ∀ τ ∈ Icc 0 τ_FE, ∀ v ∈ B, forwardEulerStep L τ v ∈ B)
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt)
    (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) :
    shuOsherStages α β L Δt u₀ s ∈ B :=
  shuOsherStages_mem_convex hB hu₀ hFE hα_nonneg hα_sum hβ_nonneg hΔt hcfl s le_rfl
private lemma rk3_coeff_bounds {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) (k : Fin i) :
    0 ≤ shuOsherRK3Alpha i k ∧ 0 ≤ shuOsherRK3Beta i k ∧
      shuOsherRK3Beta i k ≤ shuOsherRK3Alpha i k := by
  interval_cases i <;> fin_cases k
  · have hα : shuOsherRK3Alpha 1 0 = 1 := rfl
    have hβ : shuOsherRK3Beta 1 0 = 1 := rfl; norm_num [hα, hβ]
  · have hα : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
    have hβ : shuOsherRK3Beta 2 0 = 0 := rfl; norm_num [hα, hβ]
  · have hα : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
    have hβ : shuOsherRK3Beta 2 1 = 1 / 4 := rfl; norm_num [hα, hβ]
  · have hα : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
    have hβ : shuOsherRK3Beta 3 0 = 0 := rfl; norm_num [hα, hβ]
  · have hα : shuOsherRK3Alpha 3 1 = 0 := rfl
    have hβ : shuOsherRK3Beta 3 1 = 0 := rfl; norm_num [hα, hβ]
  · have hα : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
    have hβ : shuOsherRK3Beta 3 2 = 2 / 3 := rfl; norm_num [hα, hβ]
private lemma rk3_alpha_sum {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    (∑ k : Fin i, shuOsherRK3Alpha i k) = 1 := by
  interval_cases i
  · rw [Fin.sum_univ_one]
    rfl
  · rw [Fin.sum_univ_two]
    have h0 : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl; have h1 : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
    norm_num [Fin.val_zero, Fin.val_one, h0, h1]
  · rw [Fin.sum_univ_three]
    have h0 : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl; have h1 : shuOsherRK3Alpha 3 1 = 0 := rfl
    have h2 : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
    norm_num [Fin.val_zero, Fin.val_one, Fin.val_two, h0, h1, h2]
/-- **Optimal 3-stage, 3rd-order Shu–Osher SSPRK3 invariant-domain preservation**: if `B : Set V`
is convex and forward Euler preserves `B` for `τ ∈ [0, τ_FE]`, then under `0 ≤ Δt ≤ τ_FE` and
`u₀ ∈ B`, all stages `0 ≤ i ≤ 3` (including the step output `i = 3`) belong to `B`. -/
theorem shuOsherRK3_mem_convex {B : Set V} {L : V → V} {τ_FE Δt : ℝ} {u₀ : V}
    (hB : Convex ℝ B) (hu₀ : u₀ ∈ B)
    (hFE : ∀ τ ∈ Icc 0 τ_FE, ∀ v ∈ B, forwardEulerStep L τ v ∈ B)
    (hΔt_nonneg : 0 ≤ Δt) (hΔt_le : Δt ≤ τ_FE) :
    (∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i ∈ B) ∧
      shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 ∈ B := by
  have hall : ∀ i ≤ 3, shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ i ∈ B :=
    shuOsherStages_mem_convex hB hu₀ hFE
      (fun _ hi1 hi3 k ↦ (rk3_coeff_bounds hi1 hi3 k).1)
      (fun _ hi1 hi3 ↦ rk3_alpha_sum hi1 hi3)
      (fun _ hi1 hi3 k ↦ (rk3_coeff_bounds hi1 hi3 k).2.1)
      hΔt_nonneg
      (fun _ hi1 hi3 k ↦ (mul_le_mul_of_nonneg_right hΔt_le
        (rk3_coeff_bounds hi1 hi3 k).2.1).trans
        (mul_le_mul_of_nonneg_left (rk3_coeff_bounds hi1 hi3 k).2.2
          (hΔt_nonneg.trans hΔt_le)))
  exact ⟨hall, hall 3 le_rfl⟩
/-- **SSPRK quasiconcave superlevel preservation**: if `ψ` is quasiconcave on `B` and forward Euler
preserves `{v ∈ B | m ≤ ψ v}` on `[0, τ_FE]`, then every Shu–Osher stage `i ≤ s` remains in `B` and
satisfies `m ≤ ψ (shuOsherStages α β L Δt u₀ i)`. -/
theorem shuOsherStages_quasiconcave_ge {B : Set V} {ψ : V → ℝ} {m : ℝ} {L : V → V}
    {α β : ℕ → ℕ → ℝ} {τ_FE Δt : ℝ} {s : ℕ} {u₀ : V}
    (hψ : QuasiconcaveOn ℝ B ψ) (hu₀ : u₀ ∈ B) (hm₀ : m ≤ ψ u₀)
    (hFE : ∀ τ ∈ Icc 0 τ_FE, ∀ v ∈ B, m ≤ ψ v →
      forwardEulerStep L τ v ∈ B ∧ m ≤ ψ (forwardEulerStep L τ v))
    (hα_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ α i k)
    (hα_sum : ∀ i, 1 ≤ i → i ≤ s → (∑ k : Fin i, α i k) = 1)
    (hβ_nonneg : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, 0 ≤ β i k)
    (hΔt : 0 ≤ Δt)
    (hcfl : ∀ i, 1 ≤ i → i ≤ s → ∀ k : Fin i, Δt * β i k ≤ τ_FE * α i k) :
    ∀ i ≤ s, shuOsherStages α β L Δt u₀ i ∈ B ∧ m ≤ ψ (shuOsherStages α β L Δt u₀ i) :=
  shuOsherStages_mem_convex (hψ m) ⟨hu₀, hm₀⟩ (fun τ hτ v hv ↦ hFE τ hτ v hv.1 hv.2)
    hα_nonneg hα_sum hβ_nonneg hΔt hcfl

end SSPRKInvariantDomain

/-! ### 8. Concrete Nontrivial Nonlinear Two-Constraint Witness -/

section NonlinearWitness
private lemma concaveOn_fst_sub_sq :
    ConcaveOn ℝ (univ : Set (ℝ × ℝ)) (fun w : ℝ × ℝ ↦ w.1 - w.2 ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hdiff :
      ((a * x.1 + b * y.1) - (a * x.2 + b * y.2) ^ 2) -
        (a * (x.1 - x.2 ^ 2) + b * (y.1 - y.2 ^ 2)) =
      a * b * (x.2 - y.2) ^ 2 := by
    rw [hb_eq]
    ring
  have hnn : 0 ≤ a * b * (x.2 - y.2) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  change a * (x.1 - x.2 ^ 2) + b * (y.1 - y.2 ^ 2) ≤
    (a * x.1 + b * y.1) - (a * x.2 + b * y.2) ^ 2
  linarith
/-- **Concrete nontrivial two-constraint nonlinear witness** on `E = ℝ × ℝ` over `Z = Fin 2` with
`ψ₀(ρ, q) = ρ` (linear density positivity) and `ψ₁(ρ, q) = ρ - q ^ 2` (genuinely nonlinear concave
internal-energy proxy, `¬ ConvexOn ℝ univ ψ₁`), bounds `m = ![0, 1 / 4]`, and nodal states
`u 0 = (-1, 2)`, `u 1 = (3, -2)` around `uBar = (1, 0)`:
1. The unscaled profile violates both constraints (`ψ₀(u 0) = -1 < 0`, `ψ₁(u 0) = -5 < 1 / 4`,
   `ψ₁(u 1) = -1 < 1 / 4`);
2. The single-constraint retention parameters are `1 / 2` and `1 / 4`, so
   `multiQuasiconcaveTheta = 1 / 4 ∈ Set.Ioo 0 1` (and `multiQuasiconcaveDamping = 3 / 4`);
3. Scaling by `θ = 1 / 4` preserves the discrete cell average `(1, 0)` and simultaneously enforces
   `m c ≤ ψ c (entropyScalingPath uBar u θ z)` for all `c : Fin 2` and `z : Fin 2`. -/
theorem nonlinear_two_constraint_limiter_witness :
    let uBar : ℝ × ℝ := (1, 0)
    let u : Fin 2 → ℝ × ℝ := ![(-1, 2), (3, -2)]
    let ψ : Fin 2 → (ℝ × ℝ) → ℝ := ![Prod.fst, fun w ↦ w.1 - w.2 ^ 2]
    let m : Fin 2 → ℝ := ![0, 1 / 4]
    let S : Finset (Fin 2) := Finset.univ
    let C : Finset (Fin 2) := Finset.univ
    let θ := multiQuasiconcaveTheta C S Finset.univ_nonempty ψ m uBar u
    let d := multiQuasiconcaveDamping C S Finset.univ_nonempty ψ m uBar u
    (∀ c : Fin 2, QuasiconcaveOn ℝ univ (ψ c)) ∧
      ¬ ConvexOn ℝ univ (ψ 1) ∧
      (1 / 2 : ℝ) • u 0 + (1 / 2 : ℝ) • u 1 = uBar ∧
      ψ 0 (u 0) < m 0 ∧ ψ 1 (u 0) < m 1 ∧ ψ 1 (u 1) < m 1 ∧
      singleQuasiconcaveTheta S Finset.univ_nonempty (ψ 0) (m 0) uBar u = 1 / 2 ∧
      singleQuasiconcaveTheta S Finset.univ_nonempty (ψ 1) (m 1) uBar u = 1 / 4 ∧
      θ = 1 / 4 ∧ θ ∈ Ioo (0 : ℝ) 1 ∧ d = 3 / 4 ∧
      (1 / 2 : ℝ) • entropyScalingPath uBar u θ 0 +
          (1 / 2 : ℝ) • entropyScalingPath uBar u θ 1 = uBar ∧
      (∀ c : Fin 2, ∀ z : Fin 2, m c ≤ ψ c (entropyScalingPath uBar u θ z)) := by
  intro uBar u ψ m S C θ d
  have hqc : ∀ c : Fin 2, QuasiconcaveOn ℝ univ (ψ c) := by
    rw [Fin.forall_fin_two]; exact ⟨(LinearMap.fst ℝ ℝ ℝ).concaveOn convex_univ |>.quasiconcaveOn,
      concaveOn_fst_sub_sq.quasiconcaveOn⟩
  have hnot_conv : ¬ ConvexOn ℝ univ (ψ 1) := by
    intro hconv
    have hmid := @hconv.2 (0, -1) trivial (0, 1) trivial (1 / 2) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [ψ] at hmid
  have havg_init : (1 / 2 : ℝ) • u 0 + (1 / 2 : ℝ) • u 1 = uBar := by
    ext <;> norm_num [u, uBar]
  have hnodal00 : nodalQuasiconcaveTheta (ψ 0) (m 0) uBar (u 0) = 1 / 2 := by
    refine IsGreatest.csSup_eq ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num [ψ, m, uBar, u]⟩, ?_⟩
    intro t ht
    have h : 0 ≤ (1 - t) * 1 + t * (-1) := by simpa [ψ, m, uBar, u] using ht.2
    linarith
  have hnodal01 : nodalQuasiconcaveTheta (ψ 0) (m 0) uBar (u 1) = 1 :=
    nodalQuasiconcaveTheta_eq_one_of_le (by norm_num [ψ, m, u])
  have hnodal10 : nodalQuasiconcaveTheta (ψ 1) (m 1) uBar (u 0) = 1 / 4 := by
    refine IsGreatest.csSup_eq ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num [ψ, m, uBar, u]⟩, ?_⟩
    intro t ht
    have hquad : 1 / 4 ≤ (1 - t) * 1 + t * (-1) - ((1 - t) * 0 + t * 2) ^ 2 := by
      simpa [ψ, m, uBar, u] using ht.2
    have hpos : 0 < 2 * t + 3 / 2 := by linarith [ht.1.1]
    nlinarith
  have hnodal11 : nodalQuasiconcaveTheta (ψ 1) (m 1) uBar (u 1) = 3 / 4 := by
    refine IsGreatest.csSup_eq ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num [ψ, m, uBar, u]⟩, ?_⟩
    intro t ht
    have hquad : 1 / 4 ≤ (1 - t) * 1 + t * 3 - ((1 - t) * 0 + t * (-2)) ^ 2 := by
      simpa [ψ, m, uBar, u] using ht.2
    have hpos : 0 < 2 * t + 1 / 2 := by linarith [ht.1.1]
    nlinarith
  have hsingle0 : singleQuasiconcaveTheta S Finset.univ_nonempty (ψ 0) (m 0) uBar u = 1 / 2 := by
    apply le_antisymm
    · exact (singleQuasiconcaveTheta_le _ (Finset.mem_univ 0)).trans_eq hnodal00
    · rw [le_singleQuasiconcaveTheta_iff]
      have hall : ∀ z : Fin 2, 1 / 2 ≤ nodalQuasiconcaveTheta (ψ 0) (m 0) uBar (u z) :=
        Fin.forall_fin_two.mpr ⟨by linarith [hnodal00], by linarith [hnodal01]⟩
      exact fun z _ ↦ hall z
  have hsingle1 : singleQuasiconcaveTheta S Finset.univ_nonempty (ψ 1) (m 1) uBar u = 1 / 4 := by
    apply le_antisymm
    · exact (singleQuasiconcaveTheta_le _ (Finset.mem_univ 0)).trans_eq hnodal10
    · rw [le_singleQuasiconcaveTheta_iff]
      have hall : ∀ z : Fin 2, 1 / 4 ≤ nodalQuasiconcaveTheta (ψ 1) (m 1) uBar (u z) :=
        Fin.forall_fin_two.mpr ⟨by linarith [hnodal10], by linarith [hnodal11]⟩
      exact fun z _ ↦ hall z
  have hθ : θ = 1 / 4 := by
    apply le_antisymm
    · exact (multiQuasiconcaveTheta_le _ (Finset.mem_univ 1)).trans_eq hsingle1
    · dsimp only [θ]
      rw [multiQuasiconcaveTheta_of_nonempty Finset.univ_nonempty]
      have hall : ∀ c : Fin 2,
          1 / 4 ≤ singleQuasiconcaveTheta S Finset.univ_nonempty (ψ c) (m c) uBar u :=
        Fin.forall_fin_two.mpr ⟨by linarith [hsingle0], by linarith [hsingle1]⟩
      exact Finset.le_inf' Finset.univ_nonempty _ fun c _ ↦ hall c
  have hd : d = 3 / 4 := by
    change 1 - θ = 3 / 4; rw [hθ]
    norm_num
  have havg_scaled :
      (1 / 2 : ℝ) • entropyScalingPath uBar u θ 0 +
        (1 / 2 : ℝ) • entropyScalingPath uBar u θ 1 = uBar := by
    have hq := quadrature_entropyScalingPath_eq (s := (Finset.univ : Finset (Fin 2)))
      (w := fun _ ↦ (1 / 2 : ℝ)) (pts := id) (u := u) (uBar := uBar)
      (by simp) (by simpa [Fin.sum_univ_two] using havg_init) θ
    simpa [Fin.sum_univ_two] using hq
  have henf : ∀ c : Fin 2, ∀ z : Fin 2, m c ≤ ψ c (entropyScalingPath uBar u θ z) := by
    have hcont : ∀ c : Fin 2, ContinuousOn (ψ c) univ := by
      rw [Fin.forall_fin_two]; exact ⟨continuous_fst.continuousOn,
        (continuous_fst.sub (continuous_snd.pow 2)).continuousOn⟩
    have hm_bar : ∀ c ∈ C, m c ≤ ψ c uBar := by
      have hall : ∀ c : Fin 2, m c ≤ ψ c uBar := by
        rw [Fin.forall_fin_two]; norm_num [m, ψ, uBar]
      exact fun c _ ↦ hall c
    have hres := multiQuasiconcaveTheta_mem_and_le_of_continuousOn
      (C := C) (S := S) Finset.univ_nonempty convex_univ (mem_univ uBar)
      (fun z _ ↦ mem_univ (u z)) (fun c _ ↦ hqc c) hm_bar (fun c _ ↦ hcont c)
    exact fun c z ↦ hres.2 c (Finset.mem_univ c) z (Finset.mem_univ z)
  exact ⟨hqc, hnot_conv, havg_init, by norm_num [ψ, u, m], by norm_num [ψ, u, m],
    by norm_num [ψ, u, m], hsingle0, hsingle1, hθ, ⟨by linarith, by linarith⟩, hd,
    havg_scaled, henf⟩

end NonlinearWitness

end NumericalAnalysis

end Papers.arxiv_2203_05452
