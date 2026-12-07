module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Carter, Daozhi Han, Nan Jiang, "Second
   Order, Unconditionally Stable, Linear Ensemble Algorithms for the Magnetohydrodynamics
   Equations", arXiv:2209.02853, https://arxiv.org/abs/2209.02853, DOI:
   https://doi.org/10.1007/s10915-022-02091-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02853.DiscreteSchemes

/-!
# Unconditional Energy Stability of GPAV Ensemble MHD Algorithms

Under standard Lean axioms, this module formalizes Section 3 ("Stability of the method") of John
Carter, Daozhi Han, and Nan Jiang, *"Second Order, Unconditionally Stable, Linear Ensemble
Algorithms for the Magnetohydrodynamics Equations"* (`arXiv:2209.02853`).

## Main results
- **Crank–Nicolson**:
  - `algoCND_forcing_energy_diff`, `algoCND_forcing_energy_eq`,
    `algoCND_zero_forcing_energy_eq`: one-step modified-energy identities with general forcing and
    with zero forcing (`fTermCN`).
  - `algoCND_step_pos_decay`, `theorem_3_1_stability_CN_of_F_pos`, `theorem_3_1_stability_CN`,
    `theorem_3_1_stability_CN_init`: unconditional positivity of `xi` and `gp.F (r n)` and
    monotonicity `gp.F (r (n + 1)) ≤ gp.F (r n)` (`Theorem 5`, Sec. 3.1, `Fineq`).
- **BDF2**:
  - `algoBDFD_forcing_energy_diff`, `algoBDFD_forcing_energy_eq_repaired` (restoring the missing
    `dt` factor on `|S₀|` in the numerator of the paper's BDF2 forcing formula),
    `algoBDFD_zero_forcing_energy_eq` (`fTermBDF`).
  - `algoBDFD_step_pos_decay`, `theorem_3_2_stability_BDF2_of_F_pos`,
    `theorem_3_2_stability_BDF2`: unconditional positivity and decay when `0 < rStar 0`
    (`Theorem 6`, Sec. 3.2, `FineqBDF`).
- **Quadratic GPAV remark**:
  - `bdf2_quadratic_nonneg_decay`, `bdf2_quadratic_pos_decay_of_ne_zero`,
    `bdf2_quadratic_pos_iff_ne_zero`, `bdf2_quadratic_zero_eq_zero`: sharp analysis for
    `quadraticGPAVPair` (`F(χ) = χ ^ 2`), showing unconditional `0 ≤ (rStar (n + 1)) ^ 2` decay
    for any `rStar 0 : ℝ` and strict positivity `0 < (rStar (n + 1)) ^ 2` iff `rStar 0 ≠ 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02853

open Bornology Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped SobolevVec

section Helpers

private theorem step_energy_eq_of_diff {Fnext Fcurr xi E D S dt : ℝ}
    (hdiff : Fnext - Fcurr = -dt * xi * D + (1 - xi) * |S| * dt + xi * S * dt)
    (hxi : xi = Fnext / E) (hdt : 0 < dt) (hE : 0 < E) (hD : 0 ≤ D) :
    Fnext = (Fcurr + |S| * dt) / (1 + (dt / E) * (D + (|S| - S))) := by
  have hS : 0 ≤ |S| - S := sub_nonneg.mpr (le_abs_self S)
  have hden_ge : 1 ≤ 1 + (dt / E) * (D + (|S| - S)) := by
    have hnonneg : 0 ≤ (dt / E) * (D + (|S| - S)) := by positivity
    linarith
  have hden_pos : 0 < 1 + (dt / E) * (D + (|S| - S)) := lt_of_lt_of_le one_pos hden_ge
  have hmul : Fnext * (1 + (dt / E) * (D + (|S| - S))) = Fcurr + |S| * dt := by
    calc Fnext * (1 + (dt / E) * (D + (|S| - S)))
      _ = Fnext + dt * (Fnext / E) * (D + (|S| - S)) := by ring
      _ = Fnext + dt * xi * (D + (|S| - S)) := by rw [← hxi]
      _ = Fcurr + (Fnext - Fcurr) + dt * xi * (D + (|S| - S)) := by ring
      _ = Fcurr + (-dt * xi * D + (1 - xi) * |S| * dt + xi * S * dt) +
            dt * xi * (D + (|S| - S)) := by rw [hdiff]
      _ = Fcurr + |S| * dt := by ring
  exact eq_div_of_mul_eq hden_pos.ne' hmul

private theorem zero_forcing_energy_eq_of_eq {Fnext Fcurr E D dt : ℝ}
    (heq : Fnext = (Fcurr + |(0 : ℝ)| * dt) / (1 + (dt / E) * (D + (|(0 : ℝ)| - 0)))) :
    Fnext = Fcurr / (1 + (dt / E) * D) := by
  simpa only [abs_zero, zero_mul, add_zero, sub_zero] using heq

private theorem step_zero_forcing_energy_eq_of_diff {Fnext Fcurr xi E D S dt : ℝ}
    (hdiff : Fnext - Fcurr = -dt * xi * D + (1 - xi) * |S| * dt + xi * S * dt)
    (hS : S = 0) (hxi : xi = Fnext / E) (hdt : 0 < dt) (hE : 0 < E) (hD : 0 ≤ D) :
    Fnext = Fcurr / (1 + (dt / E) * D) := by
  subst hS
  exact zero_forcing_energy_eq_of_eq (step_energy_eq_of_diff hdiff hxi hdt hE hD)

private theorem step_pos_decay_of_div {Fnext Fcurr xi E D dt : ℝ}
    (heq : Fnext = Fcurr / (1 + (dt / E) * D)) (hxi : xi = Fnext / E)
    (hdt : 0 < dt) (hE : 0 < E) (hD : 0 ≤ D) (hF : 0 < Fcurr) :
    0 < xi ∧ 0 < Fnext ∧ Fnext ≤ Fcurr := by
  have hden_ge : 1 ≤ 1 + (dt / E) * D := by
    have hnonneg : 0 ≤ (dt / E) * D := by positivity
    linarith
  have hden_pos : 0 < 1 + (dt / E) * D := lt_of_lt_of_le one_pos hden_ge
  have hFnext_pos : 0 < Fnext := by
    rw [heq]
    exact div_pos hF hden_pos
  have hFnext_le : Fnext ≤ Fcurr := by
    rw [heq]
    exact div_le_self hF.le hden_ge
  have hxi_pos : 0 < xi := by
    rw [hxi]
    exact div_pos hFnext_pos hE
  exact ⟨hxi_pos, hFnext_pos, hFnext_le⟩

private theorem step_nonneg_decay_of_div {Fnext Fcurr xi E D dt : ℝ}
    (heq : Fnext = Fcurr / (1 + (dt / E) * D)) (hxi : xi = Fnext / E)
    (hdt : 0 < dt) (hE : 0 < E) (hD : 0 ≤ D) (hF : 0 ≤ Fcurr) :
    0 ≤ xi ∧ 0 ≤ Fnext ∧ Fnext ≤ Fcurr := by
  have hden_ge : 1 ≤ 1 + (dt / E) * D := by
    have hnonneg : 0 ≤ (dt / E) * D := by positivity
    linarith
  have hden_pos : 0 < 1 + (dt / E) * D := lt_of_lt_of_le one_pos hden_ge
  have hFnext_nonneg : 0 ≤ Fnext := by
    rw [heq]
    exact div_nonneg hF hden_pos.le
  have hFnext_le : Fnext ≤ Fcurr := by
    rw [heq]
    exact div_le_self hF hden_ge
  have hxi_nonneg : 0 ≤ xi := by
    rw [hxi]
    exact div_nonneg hFnext_nonneg hE.le
  exact ⟨hxi_nonneg, hFnext_nonneg, hFnext_le⟩

private theorem seq_pos_decay_of_step {Fseq xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ, 0 < Fseq n → 0 < xi n ∧ 0 < Fseq (n + 1) ∧ Fseq (n + 1) ≤ Fseq n)
    (h0 : 0 < Fseq 0) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < Fseq n ∧ 0 < Fseq (n + 1) ∧
      Fseq (n + 1) ≤ Fseq n ∧ Fseq n ≤ Fseq 0 := by
  have hbase : ∀ n : ℕ, 0 < Fseq n ∧ Fseq n ≤ Fseq 0 := by
    intro n
    induction n with
    | zero => exact ⟨h0, le_rfl⟩
    | succ n ih =>
      have hs := hstep n ih.1
      exact ⟨hs.2.1, hs.2.2.trans ih.2⟩
  intro n
  have hn := hbase n
  have hs := hstep n hn.1
  exact ⟨hs.1, hn.1, hs.2.1, hs.2.2, hn.2⟩

private theorem seq_nonneg_decay_of_step {Fseq xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ, 0 ≤ Fseq n → 0 ≤ xi n ∧ 0 ≤ Fseq (n + 1) ∧ Fseq (n + 1) ≤ Fseq n)
    (h0 : 0 ≤ Fseq 0) :
    ∀ n : ℕ, 0 ≤ xi n ∧ 0 ≤ Fseq n ∧ 0 ≤ Fseq (n + 1) ∧
      Fseq (n + 1) ≤ Fseq n ∧ Fseq n ≤ Fseq 0 := by
  have hbase : ∀ n : ℕ, 0 ≤ Fseq n ∧ Fseq n ≤ Fseq 0 := by
    intro n
    induction n with
    | zero => exact ⟨h0, le_rfl⟩
    | succ n ih =>
      have hs := hstep n ih.1
      exact ⟨hs.2.1, hs.2.2.trans ih.2⟩
  intro n
  have hn := hbase n
  have hs := hstep n hn.1
  exact ⟨hs.1, hn.1, hs.2.1, hs.2.2, hn.2⟩

end Helpers

section CNStability

/-- Single-step Crank–Nicolson modified-energy difference identity with general forcing
(Section 3.1). In `IsAlgoCNDStep`, the pressure-divergence terms in `algp1`/`algp2` cancel
directly against those in `scalarEq`. -/
theorem algoCND_forcing_energy_diff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi)
    (hdt : dt ≠ 0) :
    gp.F rNext - gp.F rCurr =
      -dt * xi *
          discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 +
        (1 - xi) *
          |weakForcingPairing Ω s fNextHalf gCurlNextHalf
            (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs| * dt +
        xi *
          weakForcingPairing Ω s fNextHalf gCurlNextHalf
            (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs * dt := by
  have h1 := hstep.algp1 (cnAvg uCurr uNext)
  have h2 := hstep.algp2 (cnAvg BCurr BNext)
  have hsc := hstep.scalarEq
  have hg1 := galerkinGradForm_self_eq_formNorm_sq Xh (cnAvg uCurr uNext)
  have hg2 := galerkinGradForm_self_eq_formNorm_sq Xh (cnAvg BCurr BNext)
  have hdiv : (gp.F rNext - gp.F rCurr) / dt =
      -xi * discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 +
        (1 - xi) *
          |weakForcingPairing Ω s fNextHalf gCurlNextHalf
            (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs| +
        xi *
          weakForcingPairing Ω s fNextHalf gCurlNextHalf
            (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs := by
    linear_combination hsc + h1 + s * h2 - νBar * hg1 - (s * γBar) * hg2
  calc gp.F rNext - gp.F rCurr
    _ = ((gp.F rNext - gp.F rCurr) / dt) * dt := (div_mul_cancel₀ _ hdt).symm
    _ = _ := by
      have hmul := congrArg (· * dt) hdiv
      linear_combination hmul

/-- Closed-form single-step Crank–Nicolson modified-energy update with general forcing
(Section 3.1). -/
theorem algoCND_forcing_energy_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNextHalf gCurlNextHalf : L2Vec Ω} {bs : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNextHalf gCurlNextHalf bs uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi)
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj) :
    let D := discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1
    let S₀ := weakForcingPairing Ω s fNextHalf gCurlNextHalf
      (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1 bs
    gp.F rNext =
      (gp.F rCurr + |S₀| * dt) /
        (1 + (dt / shiftedEnergy Ω s C₀ uBarNext.1 BBarNext.1) * (D + (|S₀| - S₀))) := by
  intro D S₀
  exact step_energy_eq_of_diff (algoCND_forcing_energy_diff hstep hdt.ne') hstep.xi_eq hdt
    (shiftedEnergy_pos Ω hs hC₀ uBarNext.1 BBarNext.1)
    (discreteDissipation_nonneg Ω hs hν hγ _ _)

/-- Zero-forcing single-step Crank–Nicolson modified-energy update (`fTermCN`,
Section 3.1). -/
theorem algoCND_zero_forcing_energy_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      0 0 0 uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi)
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj) :
    gp.F rNext =
      gp.F rCurr /
        (1 + (dt / shiftedEnergy Ω s C₀ uBarNext.1 BBarNext.1) *
          discreteDissipation Ω s νj γj (cnAvg uCurr uBarNext).1 (cnAvg BCurr BBarNext).1) := by
  exact step_zero_forcing_energy_eq_of_diff
    (algoCND_forcing_energy_diff hstep hdt.ne')
    (weakForcingPairing_zero Ω s _ _) hstep.xi_eq hdt
    (shiftedEnergy_pos Ω hs hC₀ uBarNext.1 BBarNext.1)
    (discreteDissipation_nonneg Ω hs hν hγ _ _)

/-- Single-step unconditional positivity and energy decay for Crank–Nicolson with zero
forcing. -/
theorem algoCND_step_pos_decay {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext : Xh}
    {pCurr pNext lamCurr lamNext : Qh} {rCurr rNext xi : ℝ}
    (hstep : IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      0 0 0 uCurr uNext BCurr BNext uTilde BTilde uBarNext BBarNext
      pCurr pNext lamCurr lamNext rCurr rNext xi)
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr : 0 < gp.F rCurr) :
    0 < xi ∧ 0 < gp.F rNext ∧ gp.F rNext ≤ gp.F rCurr :=
  step_pos_decay_of_div (algoCND_zero_forcing_energy_eq hstep hdt hs hC₀ hν hγ) hstep.xi_eq hdt
    (shiftedEnergy_pos Ω hs hC₀ uBarNext.1 BBarNext.1)
    (discreteDissipation_nonneg Ω hs hν hγ _ _) hr

/-- Multi-step Crank–Nicolson unconditional stability assuming `0 < gp.F (r 0)`
(`Theorem 5`, Sec. 3.1). -/
theorem theorem_3_1_stability_CN_of_F_pos {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {u B uTilde BTilde uBar BBar : ℕ → Xh} {p lam : ℕ → Qh} {r xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ,
      IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        0 0 0 (u n) (u (n + 1)) (B n) (B (n + 1)) (uTilde n) (BTilde n) (uBar n) (BBar n)
        (p n) (p (n + 1)) (lam n) (lam (n + 1)) (r n) (r (n + 1)) (xi n))
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr0 : 0 < gp.F (r 0)) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < gp.F (r n) ∧ 0 < gp.F (r (n + 1)) ∧
      gp.F (r (n + 1)) ≤ gp.F (r n) ∧ gp.F (r n) ≤ gp.F (r 0) :=
  seq_pos_decay_of_step
    (fun n hn ↦ algoCND_step_pos_decay (hstep n) hdt hs hC₀ hν hγ hn) hr0

/-- `Theorem 5` (Sec. 3.1): With homogeneous boundary conditions and zero forcing,
the Crank–Nicolson GPAV scheme is unconditionally stable (`0 < xi n` and
`0 < gp.F (r (n + 1)) ≤ gp.F (r n)`) whenever `0 < r 0`. -/
theorem theorem_3_1_stability_CN {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {u B uTilde BTilde uBar BBar : ℕ → Xh} {p lam : ℕ → Qh} {r xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ,
      IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        0 0 0 (u n) (u (n + 1)) (B n) (B (n + 1)) (uTilde n) (BTilde n) (uBar n) (BBar n)
        (p n) (p (n + 1)) (lam n) (lam (n + 1)) (r n) (r (n + 1)) (xi n))
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr0 : 0 < r 0) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < gp.F (r n) ∧ 0 < gp.F (r (n + 1)) ∧
      gp.F (r (n + 1)) ≤ gp.F (r n) ∧ gp.F (r n) ≤ gp.F (r 0) :=
  theorem_3_1_stability_CN_of_F_pos hstep hdt hs hC₀ hν hγ (gp.F_pos hr0)

/-- `Theorem 5` (Sec. 3.1), initialized from
`r 0 = gp.G (shiftedEnergy Ω s C₀ (u 0).1 (B 0).1)`: positivity of `r 0` follows from
`GPAVPair.G_pos`, and `gp.F (r n)` remains bounded by the initial shifted energy. -/
theorem theorem_3_1_stability_CN_init {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {u B uTilde BTilde uBar BBar : ℕ → Xh} {p lam : ℕ → Qh} {r xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ,
      IsAlgoCNDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        0 0 0 (u n) (u (n + 1)) (B n) (B (n + 1)) (uTilde n) (BTilde n) (uBar n) (BBar n)
        (p n) (p (n + 1)) (lam n) (lam (n + 1)) (r n) (r (n + 1)) (xi n))
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr0 : r 0 = gp.G (shiftedEnergy Ω s C₀ (u 0).1 (B 0).1)) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < gp.F (r n) ∧ 0 < gp.F (r (n + 1)) ∧
      gp.F (r (n + 1)) ≤ gp.F (r n) ∧
      gp.F (r n) ≤ shiftedEnergy Ω s C₀ (u 0).1 (B 0).1 := by
  have hE0 : 0 < shiftedEnergy Ω s C₀ (u 0).1 (B 0).1 :=
    shiftedEnergy_pos Ω hs hC₀ (u 0).1 (B 0).1
  have hr0_pos : 0 < r 0 := by
    rw [hr0]
    exact gp.G_pos hE0
  have hF0 : gp.F (r 0) = shiftedEnergy Ω s C₀ (u 0).1 (B 0).1 := by
    rw [hr0]
    exact gp.F_G_id hE0
  simpa only [hF0] using theorem_3_1_stability_CN hstep hdt hs hC₀ hν hγ hr0_pos

end CNStability

section BDF2Stability

/-- Single-step BDF2 modified-energy difference identity with general forcing (Section 3.2). -/
theorem algoBDFD_forcing_energy_diff {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNext gCurlNext : L2Vec Ω} {bs : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi)
    (hdt : dt ≠ 0) :
    gp.F rStarNext - gp.F rStarCurr =
      -dt * xi * discreteDissipation Ω s νj γj uBarNext.1 BBarNext.1 +
        (1 - xi) *
          |weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs| * dt +
        xi * weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs * dt := by
  have h1 := hstep.algp1 uNext
  have h2 := hstep.algp2 BNext
  have hsc := hstep.scalarEq
  have hg1 := galerkinGradForm_self_eq_formNorm_sq Xh uNext
  have hg2 := galerkinGradForm_self_eq_formNorm_sq Xh BNext
  have hdiv : (gp.F rStarNext - gp.F rStarCurr) / dt =
      -xi * discreteDissipation Ω s νj γj uBarNext.1 BBarNext.1 +
        (1 - xi) * |weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs| +
        xi * weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs := by
    linear_combination hsc + h1 + s * h2 - νBar * hg1 - (s * γBar) * hg2
  calc gp.F rStarNext - gp.F rStarCurr
    _ = ((gp.F rStarNext - gp.F rStarCurr) / dt) * dt := (div_mul_cancel₀ _ hdt).symm
    _ = _ := by
      have hmul := congrArg (· * dt) hdiv
      linear_combination hmul

/-- Closed-form single-step BDF2 modified-energy update with general forcing (Section 3.2),
restoring the missing `dt` factor on `|S₀|` in the numerator of the paper's BDF2 forcing
formula. -/
theorem algoBDFD_forcing_energy_eq_repaired {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {fNext gCurlNext : L2Vec Ω} {bs : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      fNext gCurlNext bs uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi)
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj) :
    let D := discreteDissipation Ω s νj γj uBarNext.1 BBarNext.1
    let S₀ := weakForcingPairing Ω s fNext gCurlNext uBarNext.1 BBarNext.1 bs
    gp.F rStarNext =
      (gp.F rStarCurr + |S₀| * dt) /
        (1 + (dt / shiftedEnergy Ω s C₀ uBarHalfNext.1 BBarHalfNext.1) * (D + (|S₀| - S₀))) := by
  intro D S₀
  exact step_energy_eq_of_diff (algoBDFD_forcing_energy_diff hstep hdt.ne') hstep.xi_eq hdt
    (shiftedEnergy_pos Ω hs hC₀ uBarHalfNext.1 BBarHalfNext.1)
    (discreteDissipation_nonneg Ω hs hν hγ _ _)

/-- Zero-forcing single-step BDF2 modified-energy update (`fTermBDF`, Section 3.2). -/
theorem algoBDFD_zero_forcing_energy_eq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      0 0 0 uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi)
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj) :
    gp.F rStarNext =
      gp.F rStarCurr /
        (1 + (dt / shiftedEnergy Ω s C₀ uBarHalfNext.1 BBarHalfNext.1) *
          discreteDissipation Ω s νj γj uBarNext.1 BBarNext.1) := by
  exact step_zero_forcing_energy_eq_of_diff
    (algoBDFD_forcing_energy_diff hstep hdt.ne')
    (weakForcingPairing_zero Ω s _ _) hstep.xi_eq hdt
    (shiftedEnergy_pos Ω hs hC₀ uBarHalfNext.1 BBarHalfNext.1)
    (discreteDissipation_nonneg Ω hs hν hγ _ _)

/-- Single-step unconditional positivity and energy decay for BDF2 with zero forcing. -/
theorem algoBDFD_step_pos_decay {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext : Xh}
    {pNext lamNext : Qh} {rStarCurr rStarNext xi : ℝ}
    (hstep : IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
      0 0 0 uPrev uCurr uNext BPrev BCurr BNext uTilde BTilde
      uBarNext BBarNext uBarHalfNext BBarHalfNext pNext lamNext rStarCurr rStarNext xi)
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr : 0 < gp.F rStarCurr) :
    0 < xi ∧ 0 < gp.F rStarNext ∧ gp.F rStarNext ≤ gp.F rStarCurr :=
  step_pos_decay_of_div (algoBDFD_zero_forcing_energy_eq hstep hdt hs hC₀ hν hγ) hstep.xi_eq hdt
    (shiftedEnergy_pos Ω hs hC₀ uBarHalfNext.1 BBarHalfNext.1)
    (discreteDissipation_nonneg Ω hs hν hγ _ _) hr

/-- Multi-step BDF2 unconditional stability assuming `0 < gp.F (rStar 0)`
(`Theorem 6`, Sec. 3.2). -/
theorem theorem_3_2_stability_BDF2_of_F_pos {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {u B uTilde BTilde uBarNext BBarNext uBarHalfNext BBarHalfNext : ℕ → Xh}
    {p lam : ℕ → Qh} {rStar xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ,
      IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        0 0 0 (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
        (uTilde n) (BTilde n) (uBarNext n) (BBarNext n) (uBarHalfNext n) (BBarHalfNext n)
        (p n) (lam n) (rStar n) (rStar (n + 1)) (xi n))
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr0 : 0 < gp.F (rStar 0)) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < gp.F (rStar n) ∧ 0 < gp.F (rStar (n + 1)) ∧
      gp.F (rStar (n + 1)) ≤ gp.F (rStar n) ∧ gp.F (rStar n) ≤ gp.F (rStar 0) :=
  seq_pos_decay_of_step
    (fun n hn ↦ algoBDFD_step_pos_decay (hstep n) hdt hs hC₀ hν hγ hn) hr0

/-- `Theorem 6` (Sec. 3.2): With homogeneous boundary conditions and zero forcing,
the BDF2 GPAV scheme is unconditionally stable (`0 < xi n` and
`0 < gp.F (rStar (n + 1)) ≤ gp.F (rStar n)`) whenever `0 < rStar 0`. -/
theorem theorem_3_2_stability_BDF2 {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {gp : GPAVPair} {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {u B uTilde BTilde uBarNext BBarNext uBarHalfNext BBarHalfNext : ℕ → Xh}
    {p lam : ℕ → Qh} {rStar xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ,
      IsAlgoBDFDStep hb hd1 hd3 Xh Qh gp s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        0 0 0 (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
        (uTilde n) (BTilde n) (uBarNext n) (BBarNext n) (uBarHalfNext n) (BBarHalfNext n)
        (p n) (lam n) (rStar n) (rStar (n + 1)) (xi n))
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr0 : 0 < rStar 0) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < gp.F (rStar n) ∧ 0 < gp.F (rStar (n + 1)) ∧
      gp.F (rStar (n + 1)) ≤ gp.F (rStar n) ∧ gp.F (rStar n) ≤ gp.F (rStar 0) :=
  theorem_3_2_stability_BDF2_of_F_pos hstep hdt hs hC₀ hν hγ (gp.F_pos hr0)

end BDF2Stability

section QuadraticGPAVRemark

/-- Repaired quadratic GPAV remark (Section 3.2): for `quadraticGPAVPair` (`F(χ) = χ ^ 2`),
unconditional nonnegativity and monotonic decay `(rStar (n + 1)) ^ 2 ≤ (rStar n) ^ 2` hold for
any `rStar 0 : ℝ` (including `rStar 0 ≤ 0`). -/
theorem bdf2_quadratic_nonneg_decay {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {u B uTilde BTilde uBarNext BBarNext uBarHalfNext BBarHalfNext : ℕ → Xh}
    {p lam : ℕ → Qh} {rStar xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ,
      IsAlgoBDFDStep hb hd1 hd3 Xh Qh quadraticGPAVPair
        s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        0 0 0 (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
        (uTilde n) (BTilde n) (uBarNext n) (BBarNext n) (uBarHalfNext n) (BBarHalfNext n)
        (p n) (lam n) (rStar n) (rStar (n + 1)) (xi n))
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj) :
    ∀ n : ℕ, 0 ≤ xi n ∧ 0 ≤ (rStar n) ^ 2 ∧ 0 ≤ (rStar (n + 1)) ^ 2 ∧
      (rStar (n + 1)) ^ 2 ≤ (rStar n) ^ 2 ∧ (rStar n) ^ 2 ≤ (rStar 0) ^ 2 := by
  have hF0 : 0 ≤ quadraticGPAVPair.F (rStar 0) := by
    rw [quadraticGPAVPair_F]
    exact sq_nonneg _
  have hdecay := seq_nonneg_decay_of_step
    (Fseq := fun k ↦ quadraticGPAVPair.F (rStar k)) (xi := xi)
    (fun n hn ↦
      step_nonneg_decay_of_div (algoBDFD_zero_forcing_energy_eq (hstep n) hdt hs hC₀ hν hγ)
        (hstep n).xi_eq hdt (shiftedEnergy_pos Ω hs hC₀ (uBarHalfNext n).1 (BBarHalfNext n).1)
        (discreteDissipation_nonneg Ω hs hν hγ _ _) hn)
    hF0
  simpa only [quadraticGPAVPair_F] using hdecay

/-- Repaired quadratic GPAV remark (Section 3.2): for `quadraticGPAVPair` (`F(χ) = χ ^ 2`),
strict positivity `0 < (rStar (n + 1)) ^ 2` and `0 < xi n` hold whenever `rStar 0 ≠ 0`. -/
theorem bdf2_quadratic_pos_decay_of_ne_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {u B uTilde BTilde uBarNext BBarNext uBarHalfNext BBarHalfNext : ℕ → Xh}
    {p lam : ℕ → Qh} {rStar xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ,
      IsAlgoBDFDStep hb hd1 hd3 Xh Qh quadraticGPAVPair
        s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        0 0 0 (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
        (uTilde n) (BTilde n) (uBarNext n) (BBarNext n) (uBarHalfNext n) (BBarHalfNext n)
        (p n) (lam n) (rStar n) (rStar (n + 1)) (xi n))
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr0 : rStar 0 ≠ 0) :
    ∀ n : ℕ, 0 < xi n ∧ 0 < (rStar n) ^ 2 ∧ 0 < (rStar (n + 1)) ^ 2 ∧
      (rStar (n + 1)) ^ 2 ≤ (rStar n) ^ 2 ∧ (rStar n) ^ 2 ≤ (rStar 0) ^ 2 := by
  have hF0 : 0 < quadraticGPAVPair.F (rStar 0) := by
    rw [quadraticGPAVPair_F]
    exact sq_pos_of_ne_zero hr0
  simpa only [quadraticGPAVPair_F] using
    theorem_3_2_stability_BDF2_of_F_pos hstep hdt hs hC₀ hν hγ hF0

/-- Exact characterization of strict positivity for `quadraticGPAVPair` in BDF2:
at every step `n`, `0 < (rStar (n + 1)) ^ 2` holds iff `rStar 0 ≠ 0`. -/
theorem bdf2_quadratic_pos_iff_ne_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {u B uTilde BTilde uBarNext BBarNext uBarHalfNext BBarHalfNext : ℕ → Xh}
    {p lam : ℕ → Qh} {rStar xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ,
      IsAlgoBDFDStep hb hd1 hd3 Xh Qh quadraticGPAVPair
        s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        0 0 0 (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
        (uTilde n) (BTilde n) (uBarNext n) (BBarNext n) (uBarHalfNext n) (BBarHalfNext n)
        (p n) (lam n) (rStar n) (rStar (n + 1)) (xi n))
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj) :
    ∀ n : ℕ, 0 < (rStar (n + 1)) ^ 2 ↔ rStar 0 ≠ 0 := by
  intro n
  constructor
  · intro hpos hr0
    have hnonneg := bdf2_quadratic_nonneg_decay hstep hdt hs hC₀ hν hγ (n + 1)
    have hle : (rStar (n + 1)) ^ 2 ≤ (rStar 0) ^ 2 := hnonneg.2.2.2.2
    rw [hr0, zero_pow two_ne_zero] at hle
    exact not_lt_of_ge hle hpos
  · intro hr0
    exact (bdf2_quadratic_pos_decay_of_ne_zero hstep hdt hs hC₀ hν hγ hr0 n).2.2.1

/-- Degenerate zero initialization for `quadraticGPAVPair` in BDF2: if `rStar 0 = 0`, then
`rStar n = 0` and `xi n = 0` at every timestep. -/
theorem bdf2_quadratic_zero_eq_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd1 : 1 ≤ d} {hd3 : d ≤ 3}
    {Xh : Submodule ℝ (SobolevH10Vec Ω)} {Qh : Submodule ℝ (l2ZeroMeanSubmodule Ω)}
    {s C₀ dt α αM h νBar νPrime γBar γPrime νj γj : ℝ}
    {u B uTilde BTilde uBarNext BBarNext uBarHalfNext BBarHalfNext : ℕ → Xh}
    {p lam : ℕ → Qh} {rStar xi : ℕ → ℝ}
    (hstep : ∀ n : ℕ,
      IsAlgoBDFDStep hb hd1 hd3 Xh Qh quadraticGPAVPair
        s C₀ dt α αM h νBar νPrime γBar γPrime νj γj
        0 0 0 (u n) (u (n + 1)) (u (n + 2)) (B n) (B (n + 1)) (B (n + 2))
        (uTilde n) (BTilde n) (uBarNext n) (BBarNext n) (uBarHalfNext n) (BBarHalfNext n)
        (p n) (lam n) (rStar n) (rStar (n + 1)) (xi n))
    (hdt : 0 < dt) (hs : 0 ≤ s) (hC₀ : 0 < C₀) (hν : 0 ≤ νj) (hγ : 0 ≤ γj)
    (hr0 : rStar 0 = 0) :
    ∀ n : ℕ, rStar n = 0 ∧ xi n = 0 := by
  have hdec := bdf2_quadratic_nonneg_decay hstep hdt hs hC₀ hν hγ
  have hr_zero : ∀ n : ℕ, rStar n = 0 := by
    intro n
    have hle : (rStar n) ^ 2 ≤ (rStar 0) ^ 2 := (hdec n).2.2.2.2
    rw [hr0, zero_pow two_ne_zero] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
  intro n
  refine ⟨hr_zero n, ?_⟩
  have hxi := (hstep n).xi_eq
  rw [quadraticGPAVPair_F, hr_zero (n + 1), zero_pow two_ne_zero, zero_div] at hxi
  exact hxi

end QuadraticGPAVRemark

end Papers.arxiv_2209_02853

end
