module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario E. Villanueva, Matthias A. Müller,
   Boris Houska, "Configuration-Constrained Tube MPC", arXiv:2208.12554,
   https://arxiv.org/abs/2208.12554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12554.TerminalLyapunov
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Configuration-Constrained Tube MPC Problem and Minimizer Theory

Formalizes Section 5.4 (`eq::qp`, `eq::tocpR`) of Villanueva, Müller, and Houska,
*Configuration-Constrained Tube MPC*, `arXiv:2208.12554`, under standard Lean axioms.

## Main declarations

- `IsFeasibleCCTMPC`, `cctmpcObjective`, `lyapunovTube`, `IsCCTMPCMinimizer`: feasibility,
  objective function (`eq::qp`), rotated tube Lyapunov function $\mathcal{L}$ (`eq::tocpR`), and
  minimizer predicate for CCTMPC.
- `sum_dotProduct_sub_telescoping`, `cctmpcObjective_eq_rotated_add_const`: telescoping rotation
  equivalence between (`eq::qp`) and (`eq::tocpR`).
- `lyapunovTube_nonneg`, `lyapunovTube_steady_eq_zero`, `lyapunovTube_eq_zero_iff`: nonnegativity
  and positive definiteness of $\mathcal{L}(y)$ with respect to $[y_{\mathrm{s}}, \dots,
  y_{\mathrm{s}}]$.
- `jointFeasibleFree`, `jointFeasible`, `jointLyapunov`, `isCompact_jointLyapunov_sublevel`:
  expanded joint convex formulation and Rockafellar sublevel compactness.
- `exists_joint_witness_of_isMinimizer`, `lyapunovTube_le_of_isMinimizer`,
  `exists_cctmpcMinimizer`, `isCCTMPCMinimizer_unique`: exact attainment of $\mathcal{L}$,
  equivalence with minimizing $\mathcal{L}$, and existence and uniqueness of optimal CCTMPC
  solutions `(yStar, uStar)`.

## Source correspondence

Formalizes Section 5.4 (`eq::qp`, `eq::tocpR`) and the rotated value-function properties used in
Section 5.5 of `arXiv:2208.12554`.

## Formalization Notes

Inherits the two `arXiv:2208.12554` corrections from `TerminalLyapunov.lean` ($\lambda \in
\mathbb{R}^m$ in `IsRegularSteadyState` and contractive $u_\sigma$ at $(\sigma, \beta \sigma)$);
no additional discrepancies arise in Section 5.4.
-/

public section

namespace Papers.arxiv_2208_12554

open Matrix Set

private lemma ereal_add_coe_cancel (x : EReal) (r : ℝ) :
    x + (r : EReal) + ((-r : ℝ) : EReal) = x := by
  induction x using EReal.rec <;> [simp; (rw [← EReal.coe_add, ← EReal.coe_add]; norm_cast; ring);
    simp]

private lemma ereal_le_of_add_coe_le {x y : EReal} {r : ℝ}
    (h : x + (r : EReal) ≤ y + (r : EReal)) : x ≤ y := by
  have h1 := add_le_add h (le_refl ((-r : ℝ) : EReal))
  rwa [ereal_add_coe_cancel, ereal_add_coe_cancel] at h1

private lemma ereal_add_comm_coe_mid (a : ℝ) (x : EReal) (b : ℝ) :
    ((a + b : ℝ) : EReal) + x = (a : EReal) + x + (b : EReal) := by
  induction x using EReal.rec with
  | bot => simp
  | top => simp
  | coe t =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    exact congrArg ((↑) : ℝ → EReal) (by ring)

private lemma ereal_finset_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]

private lemma ereal_finset_sum_nonneg {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, (0 : EReal) ≤ f i) : (0 : EReal) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simpa using add_le_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma ereal_finset_sum_eq_zero_iff {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, (0 : EReal) ≤ f i) : (∑ i ∈ s, f i = 0) ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ereal_finset_sum_nonneg s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨fun hsum j hj ↦ ?_, fun hall ↦ ?_⟩
    · have hi0 : f i = 0 := le_antisymm (by simpa [hsum] using add_le_add (le_refl (f i)) h2) h1
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact hi0
      · exact (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)).mp
          (by simpa [hi0] using hsum) j hjs
    · rw [hall i (Finset.mem_insert_self i s), zero_add]
      exact (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)).mpr
        fun k hk ↦ hall k (Finset.mem_insert_of_mem hk)

private lemma ereal_finset_sum_lt_top_iff {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ i ∈ s, (0 : EReal) ≤ f i) : (∑ i ∈ s, f i < ⊤) ↔ ∀ i ∈ s, f i < ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ereal_finset_sum_nonneg s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hih := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    refine ⟨fun hlt j hj ↦ ?_, fun hall ↦ ?_⟩
    · rcases Finset.mem_insert.mp hj with rfl | hjs
      · exact lt_of_le_of_lt (by simpa using add_le_add (le_refl (f j)) h2) hlt
      · exact hih.mp (lt_of_le_of_lt (by simpa using add_le_add h1 (le_refl _)) hlt) j hjs
    · have hi_lt := hall i (Finset.mem_insert_self i s)
      have hs_lt := hih.mpr fun k hk ↦ hall k (Finset.mem_insert_of_mem hk)
      have hi_nb : f i ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h1)
      have hs_nb : ∑ k ∈ s, f k ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h2)
      rw [← EReal.coe_toReal hi_lt.ne hi_nb, ← EReal.coe_toReal hs_lt.ne hs_nb, ← EReal.coe_add]
      exact EReal.coe_lt_top _

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => exact (continuous_const (y := (0 : ℝ))).congr fun _ ↦ by simp
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr fun a ↦ by
        simp [Finset.sum_insert hi]

private lemma continuous_dotProduct_right {m : ℕ} (v : Fin m → ℝ) :
    Continuous (fun w : Fin m → ℝ ↦ v ⬝ᵥ w) := by
  simp only [dotProduct]
  exact continuous_finset_sum' Finset.univ fun i _ ↦
    (continuous_const.mul (continuous_apply i)).congr fun _ ↦ rfl

section CCTMPCProblem

variable {m nx nu nw l : ℕ}

section Defs

variable (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
  (Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ)
  (C : Matrix (Fin nx) (Fin nw) ℝ)
  (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) (W : Set (Fin nw → ℝ))
  (ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ)
  (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
  (lam : Fin m → ℝ) (γ ρ : ℝ) (N : ℕ)

/-- Feasibility of a tube parameter sequence `y` and vertex control sequence `u` for the CCTMPC
problem at measurement `xHat` with finite terminal cost `M(y_N) < ∞`. -/
def IsFeasibleCCTMPC (xHat : Fin nx → ℝ)
    (y : Fin (N + 1) → Fin m → ℝ)
    (u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) : Prop :=
  xHat ∈ Y.halfspacePolyhedron (y 0) ∧
  (∀ k : Fin N, u k ∈ feasibleControls Y σ Abar Bbar C X U W (y k.castSucc) (y k.succ)) ∧
  ∃ α ∈ Set.Icc (0 : ℝ) 1,
    (feasibleControls Y σ Abar Bbar C X U W (y (Fin.last N)) (ys + α • (σ - ys))).Nonempty

theorem isFeasibleCCTMPC_def (xHat : Fin nx → ℝ) (y : Fin (N + 1) → Fin m → ℝ)
    (u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u =
      (xHat ∈ Y.halfspacePolyhedron (y 0) ∧
      (∀ k : Fin N, u k ∈ feasibleControls Y σ Abar Bbar C X U W (y k.castSucc) (y k.succ)) ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        (feasibleControls Y σ Abar Bbar C X U W
          (y (Fin.last N)) (ys + α • (σ - ys))).Nonempty) := by rfl

/-- The CCTMPC objective function
$\lambda^\top y_0 + \sum_{k=0}^{N-1} \ell(y_k, u_k) - \lambda^\top y_N + M(y_N)$. -/
noncomputable def cctmpcObjective (y : Fin (N + 1) → Fin m → ℝ)
    (u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) : EReal :=
  ((lam ⬝ᵥ y 0 + (∑ k : Fin N, ℓ (y k.castSucc, u k)) - lam ⬝ᵥ y (Fin.last N) : ℝ) : EReal) +
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (y (Fin.last N))

theorem cctmpcObjective_def (y : Fin (N + 1) → Fin m → ℝ)
    (u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y u =
      ((lam ⬝ᵥ y 0 + (∑ k : Fin N, ℓ (y k.castSucc, u k)) - lam ⬝ᵥ y (Fin.last N) : ℝ) : EReal) +
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (y (Fin.last N)) := by rfl

/-- The rotated tube Lyapunov function $\mathcal{L}(y) = \sum_{k=0}^{N-1} R(y_k, y_{k+1}) +
M(y_N)$. -/
noncomputable def lyapunovTube (y : Fin (N + 1) → Fin m → ℝ) : EReal :=
  (∑ k : Fin N, rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam (y k.castSucc) (y k.succ)) +
    terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (y (Fin.last N))

theorem lyapunovTube_def (y : Fin (N + 1) → Fin m → ℝ) :
    lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y =
      (∑ k : Fin N, rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam (y k.castSucc) (y k.succ)) +
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (y (Fin.last N)) := by rfl

/-- Global minimizer predicate for the CCTMPC optimization problem at state measurement
`xHat`. -/
def IsCCTMPCMinimizer (xHat : Fin nx → ℝ)
    (yStar : Fin (N + 1) → Fin m → ℝ)
    (uStar : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) : Prop :=
  IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat yStar uStar ∧
  ∀ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u →
    cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar uStar ≤
      cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y u

theorem isCCTMPCMinimizer_def (xHat : Fin nx → ℝ)
    (yStar : Fin (N + 1) → Fin m → ℝ)
    (uStar : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N xHat yStar uStar =
      (IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat yStar uStar ∧
      ∀ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u →
        cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar uStar ≤
          cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y u) := by rfl

end Defs

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ} {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ} {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
  {W : Set (Fin nw → ℝ)}
  {ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ}
  {ys : Fin m → ℝ} {us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
  {lam : Fin m → ℝ} {γ ρ : ℝ} {N : ℕ}

@[simp]
theorem isFeasibleCCTMPC_iff {xHat : Fin nx → ℝ} {y : Fin (N + 1) → Fin m → ℝ}
    {u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ} :
    IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u ↔
      xHat ∈ Y.halfspacePolyhedron (y 0) ∧
      (∀ k : Fin N, u k ∈ feasibleControls Y σ Abar Bbar C X U W (y k.castSucc) (y k.succ)) ∧
      ∃ α ∈ Set.Icc (0 : ℝ) 1,
        (feasibleControls Y σ Abar Bbar C X U W
          (y (Fin.last N)) (ys + α • (σ - ys))).Nonempty := by rfl

@[simp]
theorem isCCTMPCMinimizer_iff {xHat : Fin nx → ℝ} {yStar : Fin (N + 1) → Fin m → ℝ}
    {uStar : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ} :
    IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N xHat yStar uStar ↔
      IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat yStar uStar ∧
      ∀ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u →
        cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar uStar ≤
          cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y u := by rfl

theorem isFeasibleCCTMPC_iff_terminalCost_lt_top {xHat : Fin nx → ℝ}
    {y : Fin (N + 1) → Fin m → ℝ}
    {u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ} :
    IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u ↔
      xHat ∈ Y.halfspacePolyhedron (y 0) ∧
      (∀ k : Fin N, u k ∈ feasibleControls Y σ Abar Bbar C X U W (y k.castSucc) (y k.succ)) ∧
      terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (y (Fin.last N)) < ⊤ := by
  rw [isFeasibleCCTMPC_iff, terminalCost_lt_top_iff]

/-- Telescoping identity for the dual rotation terms $\sum_{k=0}^{N-1} \lambda^\top (y_k -
y_{k+1}) = \lambda^\top y_0 - \lambda^\top y_N$. -/
theorem sum_dotProduct_sub_telescoping (lam : Fin m → ℝ) :
    ∀ {n : ℕ} (y : Fin (n + 1) → Fin m → ℝ),
      (∑ k : Fin n, lam ⬝ᵥ (y k.castSucc - y k.succ)) = lam ⬝ᵥ y 0 - lam ⬝ᵥ y (Fin.last n)
  | 0, y => by simp
  | n + 1, y => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_dotProduct_sub_telescoping lam (fun j : Fin (n + 1) ↦ y j.castSucc)
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    have hstep : ∀ k : Fin n, k.castSucc.succ = k.succ.castSucc := fun _ ↦ rfl
    simp only [hstep, h0] at ih ⊢
    rw [ih, dotProduct_sub]
    have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [hlast_succ]
    ring

/-- Telescoping equivalence: the CCTMPC objective equals the rotated stage sum plus terminal cost
$M(y_N)$ shifted by the constant $N V_{\mathrm{s}}$. -/
theorem cctmpcObjective_eq_rotated_add_const (y : Fin (N + 1) → Fin m → ℝ)
    (u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) :
    cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y u =
      ((∑ k : Fin N,
          (ℓ (y k.castSucc, u k) + lam ⬝ᵥ (y k.castSucc - y k.succ) - ℓ (ys, us)) : ℝ) : EReal) +
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (y (Fin.last N)) +
        (((N : ℝ) * ℓ (ys, us) : ℝ) : EReal) := by
  have hreal :
      lam ⬝ᵥ y 0 + (∑ k : Fin N, ℓ (y k.castSucc, u k)) - lam ⬝ᵥ y (Fin.last N) =
        (∑ k : Fin N, (ℓ (y k.castSucc, u k) + lam ⬝ᵥ (y k.castSucc - y k.succ) - ℓ (ys, us))) +
          (N : ℝ) * ℓ (ys, us) := by
    have htel := sum_dotProduct_sub_telescoping lam y
    have hsplit :
        (∑ k : Fin N, (ℓ (y k.castSucc, u k) + lam ⬝ᵥ (y k.castSucc - y k.succ) - ℓ (ys, us))) =
          (∑ k : Fin N, ℓ (y k.castSucc, u k)) +
          (∑ k : Fin N, lam ⬝ᵥ (y k.castSucc - y k.succ)) -
          (N : ℝ) * ℓ (ys, us) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    linarith
  rw [cctmpcObjective_def, hreal, ereal_add_comm_coe_mid]

/-- Nonnegativity of the rotated tube Lyapunov function $\mathcal{L}(y) \ge 0$. -/
theorem lyapunovTube_nonneg
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) (y : Fin (N + 1) → Fin m → ℝ) :
    0 ≤ lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y := by
  rw [lyapunovTube_def]
  have h1 := ereal_finset_sum_nonneg (Finset.univ : Finset (Fin N)) fun k _ ↦
    rotatedCost_nonneg hreg (y k.castSucc) (y k.succ)
  have h2 := terminalCost_nonneg hreg hγ1 hρ0 (y (Fin.last N))
  simpa using add_le_add h1 h2

/-- The rotated tube Lyapunov function vanishes at the constant steady-state tube. -/
theorem lyapunovTube_steady_eq_zero
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) :
    lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N (fun _ ↦ ys) = 0 := by
  rw [lyapunovTube_def]
  simp [rotatedCost_self_eq_zero hreg, terminalCost_self_eq_zero hreg hγ1 hρ0]

/-- Positive definiteness of $\mathcal{L}(y)$: $\mathcal{L}(y) = 0 \iff \forall j,\, y_j =
y_{\mathrm{s}}$. -/
theorem lyapunovTube_eq_zero_iff
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) (y : Fin (N + 1) → Fin m → ℝ) :
    lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y = 0 ↔
      ∀ j : Fin (N + 1), y j = ys := by
  constructor
  · intro hzero
    rw [lyapunovTube_def] at hzero
    have hsum0 := ereal_finset_sum_nonneg (Finset.univ : Finset (Fin N)) fun k _ ↦
      rotatedCost_nonneg hreg (y k.castSucc) (y k.succ)
    have hterm0 := terminalCost_nonneg hreg hγ1 hρ0 (y (Fin.last N))
    have hsum_eq :
        (∑ k : Fin N, rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam (y k.castSucc) (y k.succ)) =
          0 :=
      le_antisymm (by
        have := add_le_add
          (le_refl (∑ k : Fin N,
            rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam (y k.castSucc) (y k.succ)))
          hterm0
        simpa [hzero] using this) hsum0
    have hterm_eq : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (y (Fin.last N)) = 0 := by
      simpa [hsum_eq] using hzero
    have hR0 := (ereal_finset_sum_eq_zero_iff (Finset.univ : Finset (Fin N)) fun k _ ↦
      rotatedCost_nonneg hreg (y k.castSucc) (y k.succ)).mp hsum_eq
    intro j
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · exact (terminalCost_eq_zero_iff hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0
        (y (Fin.last N))).mp hterm_eq
    · exact rotatedCost_eq_zero_imp_fst_eq hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg
        (hR0 k (Finset.mem_univ k))
  · intro hy
    have heq : y = fun _ ↦ ys := funext hy
    rw [heq]
    exact lyapunovTube_steady_eq_zero hreg hγ1 hρ0

/-- Lower bound relating $\mathcal{L}(y)$ and the CCTMPC objective. -/
theorem lyapunovTube_add_const_le_cctmpcObjective {y : Fin (N + 1) → Fin m → ℝ}
    {u : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hu : ∀ k : Fin N, u k ∈ feasibleControls Y σ Abar Bbar C X U W (y k.castSucc) (y k.succ)) :
    lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y + (((N : ℝ) * ℓ (ys, us) : ℝ) : EReal) ≤
      cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y u := by
  rw [lyapunovTube_def, cctmpcObjective_eq_rotated_add_const]
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  rw [← ereal_finset_sum_coe]
  exact Finset.sum_le_sum fun k _ ↦ rotatedCost_le_of_mem (hu k)

end CCTMPCProblem

section JointFormulationAndMinimizers

variable {m nx nu nw l : ℕ}

section JointDefs

variable (Y : Matrix (Fin m) (Fin nx) ℝ) (σ : Fin m → ℝ)
  (Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ) (Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ)
  (C : Matrix (Fin nx) (Fin nw) ℝ)
  (X : Set (Fin nx → ℝ)) (U : Set (Fin nu → ℝ)) (W : Set (Fin nw → ℝ))
  (ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ)
  (ys : Fin m → ℝ) (us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
  (lam : Fin m → ℝ) (γ ρ : ℝ) (N : ℕ)

/-- Unanchored feasible set of expanded CCTMPC quadruples `(y, u, uN, α)` dropping the initial
state enclosure `Y *ᵥ xHat ≤ y 0`. -/
def jointFeasibleFree :
    Set ((Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ) :=
  {z | (∀ k : Fin N,
      z.2.1 k ∈ feasibleControls Y σ Abar Bbar C X U W (z.1 k.castSucc) (z.1 k.succ)) ∧
    z.2.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    z.2.2.1 ∈ feasibleControls Y σ Abar Bbar C X U W
      (z.1 (Fin.last N)) (ys + z.2.2.2 • (σ - ys))}

theorem jointFeasibleFree_def :
    jointFeasibleFree Y σ Abar Bbar C X U W ys N =
      {z | (∀ k : Fin N,
          z.2.1 k ∈ feasibleControls Y σ Abar Bbar C X U W (z.1 k.castSucc) (z.1 k.succ)) ∧
        z.2.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
        z.2.2.1 ∈ feasibleControls Y σ Abar Bbar C X U W
          (z.1 (Fin.last N)) (ys + z.2.2.2 • (σ - ys))} := by rfl

/-- Feasible set of expanded CCTMPC quadruples `(y, u, uN, α)` anchored at state `xHat`. -/
def jointFeasible (xHat : Fin nx → ℝ) :
    Set ((Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ) :=
  {z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N | xHat ∈ Y.halfspacePolyhedron (z.1 0)}

theorem jointFeasible_def (xHat : Fin nx → ℝ) :
    jointFeasible Y σ Abar Bbar C X U W ys N xHat =
      {z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N |
        xHat ∈ Y.halfspacePolyhedron (z.1 0)} := by rfl

/-- Real-valued rotated joint Lyapunov objective $\Phi(y, u, u_N, \alpha)$ expanding $\mathcal{L}$
with the auxiliary terminal variables $(u_N, \alpha)$. -/
noncomputable def jointLyapunov
    (z : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ) : ℝ :=
  (∑ k : Fin N,
      (ℓ (z.1 k.castSucc, z.2.1 k) + lam ⬝ᵥ (z.1 k.castSucc - z.1 k.succ) - ℓ (ys, us))) +
    (ℓ (z.1 (Fin.last N), z.2.2.1) +
      lam ⬝ᵥ (z.1 (Fin.last N) - (ys + z.2.2.2 • (σ - ys))) - ℓ (ys, us)) +
    ρ * z.2.2.2 / (1 - γ)

theorem jointLyapunov_def
    (z : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ) :
    jointLyapunov Y σ ℓ ys us lam γ ρ N z =
      (∑ k : Fin N,
          (ℓ (z.1 k.castSucc, z.2.1 k) + lam ⬝ᵥ (z.1 k.castSucc - z.1 k.succ) - ℓ (ys, us))) +
        (ℓ (z.1 (Fin.last N), z.2.2.1) +
          lam ⬝ᵥ (z.1 (Fin.last N) - (ys + z.2.2.2 • (σ - ys))) - ℓ (ys, us)) +
        ρ * z.2.2.2 / (1 - γ) := by rfl

end JointDefs

variable {Y : Matrix (Fin m) (Fin nx) ℝ} {σ : Fin m → ℝ}
  {Abar : Fin l → Matrix (Fin nx) (Fin nx) ℝ} {Bbar : Fin l → Matrix (Fin nx) (Fin nu) ℝ}
  {C : Matrix (Fin nx) (Fin nw) ℝ} {X : Set (Fin nx → ℝ)} {U : Set (Fin nu → ℝ)}
  {W : Set (Fin nw → ℝ)}
  {ℓ : (Fin m → ℝ) × ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) → ℝ}
  {ys : Fin m → ℝ} {us : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
  {lam : Fin m → ℝ} {γ ρ : ℝ} {N : ℕ}

@[simp]
theorem mem_jointFeasibleFree_iff
    {z : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ} :
    z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N ↔
      (∀ k : Fin N,
        z.2.1 k ∈ feasibleControls Y σ Abar Bbar C X U W (z.1 k.castSucc) (z.1 k.succ)) ∧
      z.2.2.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      z.2.2.1 ∈ feasibleControls Y σ Abar Bbar C X U W
        (z.1 (Fin.last N)) (ys + z.2.2.2 • (σ - ys)) := by rfl

@[simp]
theorem mem_jointFeasible_iff {xHat : Fin nx → ℝ}
    {z : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ} :
    z ∈ jointFeasible Y σ Abar Bbar C X U W ys N xHat ↔
      z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N ∧
      xHat ∈ Y.halfspacePolyhedron (z.1 0) := by rfl

theorem isClosed_jointFeasibleFree (hXcl : IsClosed X) (hUcl : IsClosed U) :
    IsClosed (jointFeasibleFree Y σ Abar Bbar C X U W ys N) := by
  let Z := (Fin (N + 1) → Fin m → ℝ) ×
    (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
    ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ
  have hT := isClosed_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
    (C := C) (W := W) hXcl hUcl
  have heq : jointFeasibleFree Y σ Abar Bbar C X U W ys N =
      (⋂ k : Fin N, {z : Z |
        (z.1 k.castSucc, z.1 k.succ, z.2.1 k) ∈
          feasibleTransitionTriple Y σ Abar Bbar C X U W}) ∩
      {z : Z | z.2.2.2 ∈ Set.Icc (0 : ℝ) 1} ∩
      {z : Z | (z.1 (Fin.last N), ys + z.2.2.2 • (σ - ys), z.2.2.1) ∈
        feasibleTransitionTriple Y σ Abar Bbar C X U W} := by
    ext z
    simp only [mem_jointFeasibleFree_iff, Set.mem_inter_iff, Set.mem_iInter,
      mem_feasibleTransitionTriple_iff]
    tauto
  rw [heq]
  have h1 : IsClosed (⋂ k : Fin N, {z : Z |
      (z.1 k.castSucc, z.1 k.succ, z.2.1 k) ∈
        feasibleTransitionTriple Y σ Abar Bbar C X U W}) :=
    isClosed_iInter fun k ↦ hT.preimage
      (((continuous_apply k.castSucc).comp continuous_fst).prodMk
        (((continuous_apply k.succ).comp continuous_fst).prodMk
          ((continuous_apply k).comp (continuous_fst.comp continuous_snd))))
  have h2 : IsClosed {z : Z | z.2.2.2 ∈ Set.Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have h3 : IsClosed {z : Z | (z.1 (Fin.last N), ys + z.2.2.2 • (σ - ys), z.2.2.1) ∈
      feasibleTransitionTriple Y σ Abar Bbar C X U W} :=
    hT.preimage (((continuous_apply (Fin.last N)).comp continuous_fst).prodMk
      ((continuous_const.add
        ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul continuous_const)).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))
  exact (h1.inter h2).inter h3

theorem isClosed_jointFeasible (hXcl : IsClosed X) (hUcl : IsClosed U) (xHat : Fin nx → ℝ) :
    IsClosed (jointFeasible Y σ Abar Bbar C X U W ys N xHat) := by
  let Z := (Fin (N + 1) → Fin m → ℝ) ×
    (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
    ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ
  have henc : IsClosed {z : Z | xHat ∈ Y.halfspacePolyhedron (z.1 0)} := by
    have heq : {z : Z | xHat ∈ Y.halfspacePolyhedron (z.1 0)} =
        ⋂ i : Fin m, {z : Z | (Y *ᵥ xHat) i ≤ z.1 0 i} := by
      ext z; simp [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const
        ((continuous_apply i).comp ((continuous_apply (0 : Fin (N + 1))).comp continuous_fst))
  exact (isClosed_jointFeasibleFree hXcl hUcl).inter henc

theorem convex_jointFeasibleFree (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) :
    Convex ℝ (jointFeasibleFree Y σ Abar Bbar C X U W ys N) := by
  have hT := convex_feasibleTransitionTriple (Y := Y) (σ := σ) (Abar := Abar) (Bbar := Bbar)
    (C := C) (W := W) hXconv hUconv
  rintro ⟨y₁, u₁, uN₁, α₁⟩ ⟨hu₁, hα₁, huN₁⟩ ⟨y₂, u₂, uN₂, α₂⟩ ⟨hu₂, hα₂, huN₂⟩ a b ha hb hab
  refine ⟨fun k ↦ ?_, convex_Icc (0 : ℝ) 1 hα₁ hα₂ ha hb hab, ?_⟩
  · have h1 : (y₁ k.castSucc, y₁ k.succ, u₁ k) ∈ feasibleTransitionTriple Y σ Abar Bbar C X U W :=
      mem_feasibleTransitionTriple_iff.mpr (hu₁ k)
    have h2 : (y₂ k.castSucc, y₂ k.succ, u₂ k) ∈ feasibleTransitionTriple Y σ Abar Bbar C X U W :=
      mem_feasibleTransitionTriple_iff.mpr (hu₂ k)
    simpa only [mem_feasibleTransitionTriple_iff, Prod.smul_mk, Prod.mk_add_mk,
      Pi.add_apply, Pi.smul_apply] using hT h1 h2 ha hb hab
  · have h1 : (y₁ (Fin.last N), ys + α₁ • (σ - ys), uN₁) ∈
        feasibleTransitionTriple Y σ Abar Bbar C X U W :=
      mem_feasibleTransitionTriple_iff.mpr huN₁
    have h2 : (y₂ (Fin.last N), ys + α₂ • (σ - ys), uN₂) ∈
        feasibleTransitionTriple Y σ Abar Bbar C X U W :=
      mem_feasibleTransitionTriple_iff.mpr huN₂
    have hray : a • (ys + α₁ • (σ - ys)) + b • (ys + α₂ • (σ - ys)) =
        ys + (a * α₁ + b * α₂) • (σ - ys) := by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have : (a + b) * ys i = ys i := by rw [hab, one_mul]
      linarith
    simpa only [mem_feasibleTransitionTriple_iff, Prod.smul_mk, Prod.mk_add_mk,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hray] using hT h1 h2 ha hb hab

theorem convex_jointFeasible (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) (xHat : Fin nx → ℝ) :
    Convex ℝ (jointFeasible Y σ Abar Bbar C X U W ys N xHat) := by
  rintro z₁ ⟨h₁, hx₁⟩ z₂ ⟨h₂, hx₂⟩ a b ha hb hab
  refine ⟨convex_jointFeasibleFree hXconv hUconv h₁ h₂ ha hb hab, ?_⟩
  rw [Matrix.mem_halfspacePolyhedron_iff] at hx₁ hx₂ ⊢
  intro i
  have h1 := hx₁ i; have h2 := hx₂ i
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hlhs : a * (Y *ᵥ xHat) i + b * (Y *ᵥ xHat) i = (Y *ᵥ xHat) i := by
    rw [← add_mul, hab, one_mul]
  simpa only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlhs]
    using hcomb

theorem continuous_jointLyapunov (hℓ_cont : Continuous ℓ) :
    Continuous (jointLyapunov Y σ ℓ ys us lam γ ρ N) := by
  let Z := (Fin (N + 1) → Fin m → ℝ) ×
    (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
    ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ
  have hstage : Continuous (fun z : Z ↦
      ∑ k : Fin N, (ℓ (z.1 k.castSucc, z.2.1 k) +
        lam ⬝ᵥ (z.1 k.castSucc - z.1 k.succ) - ℓ (ys, us))) :=
    continuous_finset_sum' Finset.univ fun k _ ↦
      ((hℓ_cont.comp (((continuous_apply k.castSucc).comp continuous_fst).prodMk
        ((continuous_apply k).comp (continuous_fst.comp continuous_snd)))).add
        ((continuous_dotProduct_right lam).comp
          (((continuous_apply k.castSucc).comp continuous_fst).sub
            ((continuous_apply k.succ).comp continuous_fst)))).sub continuous_const
  have hterm : Continuous (fun z : Z ↦
      ℓ (z.1 (Fin.last N), z.2.2.1) +
        lam ⬝ᵥ (z.1 (Fin.last N) - (ys + z.2.2.2 • (σ - ys))) - ℓ (ys, us)) :=
    ((hℓ_cont.comp (((continuous_apply (Fin.last N)).comp continuous_fst).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))).add
      ((continuous_dotProduct_right lam).comp
        (((continuous_apply (Fin.last N)).comp continuous_fst).sub
          (continuous_const.add
            ((continuous_snd.comp (continuous_snd.comp continuous_snd)).smul
              continuous_const))))).sub continuous_const
  have hpen : Continuous (fun z : Z ↦ ρ * z.2.2.2 / (1 - γ)) :=
    (continuous_const.mul (continuous_snd.comp (continuous_snd.comp continuous_snd))).div_const _
  exact ((hstage.add hterm).add hpen).congr fun z ↦ (jointLyapunov_def _ _ _ _ _ _ _ _ _ z).symm

private lemma rotatedStage_convex_le
    (hℓ : ConvexOn ℝ Set.univ ℓ) (y₁ y₁' y₂ y₂' : Fin m → ℝ)
    (u₁ u₂ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ℓ (a • y₁ + b • y₂, a • u₁ + b • u₂) +
      lam ⬝ᵥ ((a • y₁ + b • y₂) - (a • y₁' + b • y₂')) - ℓ (ys, us) ≤
    a * (ℓ (y₁, u₁) + lam ⬝ᵥ (y₁ - y₁') - ℓ (ys, us)) +
    b * (ℓ (y₂, u₂) + lam ⬝ᵥ (y₂ - y₂') - ℓ (ys, us)) := by
  have hℓc := hℓ.2 (Set.mem_univ (y₁, u₁)) (Set.mem_univ (y₂, u₂)) ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hℓc
  have hsub : (a • y₁ + b • y₂) - (a • y₁' + b • y₂') = a • (y₁ - y₁') + b • (y₂ - y₂') := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdot : lam ⬝ᵥ ((a • y₁ + b • y₂) - (a • y₁' + b • y₂')) =
      a * (lam ⬝ᵥ (y₁ - y₁')) + b * (lam ⬝ᵥ (y₂ - y₂')) := by
    rw [hsub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hconst : (a + b) * ℓ (ys, us) = ℓ (ys, us) := by rw [hab, one_mul]
  linarith

private lemma rotatedStage_strictConvex_lt
    (hℓ : StrictConvexOn ℝ Set.univ ℓ) (y₁ y₁' y₂ y₂' : Fin m → ℝ)
    (u₁ u₂ : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)
    (hne : (y₁, u₁) ≠ (y₂, u₂)) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ℓ (a • y₁ + b • y₂, a • u₁ + b • u₂) +
      lam ⬝ᵥ ((a • y₁ + b • y₂) - (a • y₁' + b • y₂')) - ℓ (ys, us) <
    a * (ℓ (y₁, u₁) + lam ⬝ᵥ (y₁ - y₁') - ℓ (ys, us)) +
    b * (ℓ (y₂, u₂) + lam ⬝ᵥ (y₂ - y₂') - ℓ (ys, us)) := by
  have hℓc := hℓ.2 (Set.mem_univ (y₁, u₁)) (Set.mem_univ (y₂, u₂)) hne ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hℓc
  have hsub : (a • y₁ + b • y₂) - (a • y₁' + b • y₂') = a • (y₁ - y₁') + b • (y₂ - y₂') := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdot : lam ⬝ᵥ ((a • y₁ + b • y₂) - (a • y₁' + b • y₂')) =
      a * (lam ⬝ᵥ (y₁ - y₁')) + b * (lam ⬝ᵥ (y₂ - y₂')) := by
    rw [hsub, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hconst : (a + b) * ℓ (ys, us) = ℓ (ys, us) := by rw [hab, one_mul]
  linarith

private lemma ray_convex_eq (σ ys : Fin m → ℝ) {a b α₁ α₂ : ℝ} (hab : a + b = 1) :
    ys + (a * α₁ + b * α₂) • (σ - ys) =
      a • (ys + α₁ • (σ - ys)) + b • (ys + α₂ • (σ - ys)) := by
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have : (a + b) * ys i = ys i := by rw [hab, one_mul]
  linarith

theorem convexOn_jointLyapunov (hℓ_conv : ConvexOn ℝ Set.univ ℓ) :
    ConvexOn ℝ Set.univ (jointLyapunov Y σ ℓ ys us lam γ ρ N) := by
  refine ⟨convex_univ, ?_⟩
  rintro ⟨y₁, u₁, uN₁, α₁⟩ _ ⟨y₂, u₂, uN₂, α₂⟩ _ a b ha hb hab
  simp only [jointLyapunov_def, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Pi.add_apply,
    Pi.smul_apply]
  have hstage :
      (∑ k : Fin N, (ℓ (a • y₁ k.castSucc + b • y₂ k.castSucc, a • u₁ k + b • u₂ k) +
          lam ⬝ᵥ ((a • y₁ k.castSucc + b • y₂ k.castSucc) -
            (a • y₁ k.succ + b • y₂ k.succ)) - ℓ (ys, us))) ≤
        a * (∑ k : Fin N, (ℓ (y₁ k.castSucc, u₁ k) +
            lam ⬝ᵥ (y₁ k.castSucc - y₁ k.succ) - ℓ (ys, us))) +
        b * (∑ k : Fin N, (ℓ (y₂ k.castSucc, u₂ k) +
            lam ⬝ᵥ (y₂ k.castSucc - y₂ k.succ) - ℓ (ys, us))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ rotatedStage_convex_le hℓ_conv _ _ _ _ _ _ ha hb hab
  have hterm := rotatedStage_convex_le (ys := ys) (us := us) (lam := lam) hℓ_conv
    (y₁ (Fin.last N)) (ys + α₁ • (σ - ys)) (y₂ (Fin.last N)) (ys + α₂ • (σ - ys)) uN₁ uN₂
    ha hb hab
  rw [← ray_convex_eq σ ys hab] at hterm
  have hpen : ρ * (a * α₁ + b * α₂) / (1 - γ) =
      a * (ρ * α₁ / (1 - γ)) + b * (ρ * α₂ / (1 - γ)) := by ring
  linarith

/-- Strict convexity of `jointLyapunov` whenever either the tube sequence `y`, the vertex control
sequence `u`, or the terminal control `uN` differs. -/
theorem jointLyapunov_strict_convex
    (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    {z₁ z₂ : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ}
    (hne : z₁.1 ≠ z₂.1 ∨ z₁.2.1 ≠ z₂.2.1 ∨ z₁.2.2.1 ≠ z₂.2.2.1)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    jointLyapunov Y σ ℓ ys us lam γ ρ N (a • z₁ + b • z₂) <
      a * jointLyapunov Y σ ℓ ys us lam γ ρ N z₁ +
      b * jointLyapunov Y σ ℓ ys us lam γ ρ N z₂ := by
  rcases z₁ with ⟨y₁, u₁, uN₁, α₁⟩
  rcases z₂ with ⟨y₂, u₂, uN₂, α₂⟩
  simp only [jointLyapunov_def, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Pi.add_apply,
    Pi.smul_apply]
  have hstage_le : ∀ k : Fin N,
      (ℓ (a • y₁ k.castSucc + b • y₂ k.castSucc, a • u₁ k + b • u₂ k) +
        lam ⬝ᵥ ((a • y₁ k.castSucc + b • y₂ k.castSucc) -
          (a • y₁ k.succ + b • y₂ k.succ)) - ℓ (ys, us)) ≤
      a * (ℓ (y₁ k.castSucc, u₁ k) + lam ⬝ᵥ (y₁ k.castSucc - y₁ k.succ) - ℓ (ys, us)) +
      b * (ℓ (y₂ k.castSucc, u₂ k) + lam ⬝ᵥ (y₂ k.castSucc - y₂ k.succ) - ℓ (ys, us)) := fun k ↦
    rotatedStage_convex_le hℓ_strict.convexOn _ _ _ _ _ _ ha.le hb.le hab
  have hterm_le := rotatedStage_convex_le (ys := ys) (us := us) (lam := lam) hℓ_strict.convexOn
    (y₁ (Fin.last N)) (ys + α₁ • (σ - ys)) (y₂ (Fin.last N)) (ys + α₂ • (σ - ys)) uN₁ uN₂
    ha.le hb.le hab
  rw [← ray_convex_eq σ ys hab] at hterm_le
  have hpen : ρ * (a * α₁ + b * α₂) / (1 - γ) =
      a * (ρ * α₁ / (1 - γ)) + b * (ρ * α₂ / (1 - γ)) := by ring
  have hdisj : (∃ k : Fin N, (y₁ k.castSucc, u₁ k) ≠ (y₂ k.castSucc, u₂ k)) ∨
      (y₁ (Fin.last N), uN₁) ≠ (y₂ (Fin.last N), uN₂) := by
    rcases hne with hy | hu | huN
    · have hex : ∃ j : Fin (N + 1), y₁ j ≠ y₂ j := by
        by_contra hall; push Not at hall; exact hy (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine Fin.lastCases (fun hlast ↦ Or.inr fun heq ↦ hlast (Prod.mk.inj heq).1)
        (fun k hk ↦ Or.inl ⟨k, fun heq ↦ hk (Prod.mk.inj heq).1⟩) j hj
    · have hex : ∃ k : Fin N, u₁ k ≠ u₂ k := by
        by_contra hall; push Not at hall; exact hu (funext hall)
      obtain ⟨k, hk⟩ := hex
      exact Or.inl ⟨k, fun heq ↦ hk (Prod.mk.inj heq).2⟩
    · exact Or.inr fun heq ↦ huN (Prod.mk.inj heq).2
  rcases hdisj with ⟨k₀, hk₀⟩ | hlast
  · have hsum_lt :
        (∑ k : Fin N, (ℓ (a • y₁ k.castSucc + b • y₂ k.castSucc, a • u₁ k + b • u₂ k) +
            lam ⬝ᵥ ((a • y₁ k.castSucc + b • y₂ k.castSucc) -
              (a • y₁ k.succ + b • y₂ k.succ)) - ℓ (ys, us))) <
        a * (∑ k : Fin N, (ℓ (y₁ k.castSucc, u₁ k) +
            lam ⬝ᵥ (y₁ k.castSucc - y₁ k.succ) - ℓ (ys, us))) +
        b * (∑ k : Fin N, (ℓ (y₂ k.castSucc, u₂ k) +
            lam ⬝ᵥ (y₂ k.castSucc - y₂ k.succ) - ℓ (ys, us))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_lt_sum (fun k _ ↦ hstage_le k)
        ⟨k₀, Finset.mem_univ k₀, rotatedStage_strictConvex_lt hℓ_strict _ _ _ _ _ _ hk₀ ha hb hab⟩
    linarith
  · have hsum_le :
        (∑ k : Fin N, (ℓ (a • y₁ k.castSucc + b • y₂ k.castSucc, a • u₁ k + b • u₂ k) +
            lam ⬝ᵥ ((a • y₁ k.castSucc + b • y₂ k.castSucc) -
              (a • y₁ k.succ + b • y₂ k.succ)) - ℓ (ys, us))) ≤
        a * (∑ k : Fin N, (ℓ (y₁ k.castSucc, u₁ k) +
            lam ⬝ᵥ (y₁ k.castSucc - y₁ k.succ) - ℓ (ys, us))) +
        b * (∑ k : Fin N, (ℓ (y₂ k.castSucc, u₂ k) +
            lam ⬝ᵥ (y₂ k.castSucc - y₂ k.succ) - ℓ (ys, us))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun k _ ↦ hstage_le k
    have hterm_lt := rotatedStage_strictConvex_lt (ys := ys) (us := us) (lam := lam) hℓ_strict
      (y₁ (Fin.last N)) (ys + α₁ • (σ - ys)) (y₂ (Fin.last N)) (ys + α₂ • (σ - ys)) uN₁ uN₂
      hlast ha hb hab
    rw [← ray_convex_eq σ ys hab] at hterm_lt
    linarith

theorem jointLyapunov_nonneg
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ)
    {z : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ}
    (hz : z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N) :
    0 ≤ jointLyapunov Y σ ℓ ys us lam γ ρ N z := by
  rw [jointLyapunov_def]
  have h1 : 0 ≤ ∑ k : Fin N,
      (ℓ (z.1 k.castSucc, z.2.1 k) + lam ⬝ᵥ (z.1 k.castSucc - z.1 k.succ) - ℓ (ys, us)) :=
    Finset.sum_nonneg fun k _ ↦ by linarith [hreg.strong_duality _ _ _ (hz.1 k)]
  have h2 : 0 ≤ ℓ (z.1 (Fin.last N), z.2.2.1) +
      lam ⬝ᵥ (z.1 (Fin.last N) - (ys + z.2.2.2 • (σ - ys))) - ℓ (ys, us) := by
    linarith [hreg.strong_duality _ _ _ hz.2.2]
  have h3 : 0 ≤ ρ * z.2.2.2 / (1 - γ) :=
    div_nonneg (mul_nonneg hρ0 hz.2.1.1) (sub_pos.mpr hγ1).le
  linarith

/-- Any feasible quadruple with `jointLyapunov z ≤ 0` has `y = fun _ ↦ ys`, `u = fun _ ↦ us`,
`uN = us`, and `α ∈ [0, 1]`. -/
theorem jointLyapunov_le_zero_imp
    (hXconv : Convex ℝ X) (hUconv : Convex ℝ U) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ)
    {z : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ}
    (hz : z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N)
    (hle : jointLyapunov Y σ ℓ ys us lam γ ρ N z ≤ 0) :
    z.1 = (fun _ ↦ ys) ∧ z.2.1 = (fun _ ↦ us) ∧ z.2.2.1 = us ∧ z.2.2.2 ∈ Set.Icc (0 : ℝ) 1 := by
  rw [jointLyapunov_def] at hle
  have h1_nn : ∀ k : Fin N, 0 ≤ ℓ (z.1 k.castSucc, z.2.1 k) +
      lam ⬝ᵥ (z.1 k.castSucc - z.1 k.succ) - ℓ (ys, us) := fun k ↦ by
    linarith [hreg.strong_duality _ _ _ (hz.1 k)]
  have hsum_nn : 0 ≤ ∑ k : Fin N, (ℓ (z.1 k.castSucc, z.2.1 k) +
      lam ⬝ᵥ (z.1 k.castSucc - z.1 k.succ) - ℓ (ys, us)) :=
    Finset.sum_nonneg fun k _ ↦ h1_nn k
  have hterm_nn : 0 ≤ ℓ (z.1 (Fin.last N), z.2.2.1) +
      lam ⬝ᵥ (z.1 (Fin.last N) - (ys + z.2.2.2 • (σ - ys))) - ℓ (ys, us) := by
    linarith [hreg.strong_duality _ _ _ hz.2.2]
  have hpen_nn : 0 ≤ ρ * z.2.2.2 / (1 - γ) :=
    div_nonneg (mul_nonneg hρ0 hz.2.1.1) (sub_pos.mpr hγ1).le
  have hsum_eq : (∑ k : Fin N, (ℓ (z.1 k.castSucc, z.2.1 k) +
      lam ⬝ᵥ (z.1 k.castSucc - z.1 k.succ) - ℓ (ys, us))) = 0 := by linarith
  have hterm_eq : ℓ (z.1 (Fin.last N), z.2.2.1) +
      lam ⬝ᵥ (z.1 (Fin.last N) - (ys + z.2.2.2 • (σ - ys))) - ℓ (ys, us) = 0 := by linarith
  have hk_eq := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ h1_nn k).mp hsum_eq
  have hstage : ∀ k : Fin N, z.1 k.castSucc = ys ∧ z.2.1 k = us := fun k ↦ by
    obtain ⟨hyk, huk, _⟩ := (rotatedStage_eq_zero_iff hXconv hUconv hℓ_strict hreg (hz.1 k)).mp
      (hk_eq k (Finset.mem_univ k))
    exact ⟨hyk, huk⟩
  obtain ⟨hlast_y, hlast_u, _⟩ :=
    (rotatedStage_eq_zero_iff hXconv hUconv hℓ_strict hreg hz.2.2).mp hterm_eq
  refine ⟨funext fun j ↦ Fin.lastCases hlast_y (fun k ↦ (hstage k).1) j,
    funext fun k ↦ (hstage k).2, hlast_u, hz.2.1⟩

/-- Sublevel compactness of `jointLyapunov` on the unanchored feasible set `jointFeasibleFree`:
every sublevel set `{z ∈ jointFeasibleFree | jointLyapunov z ≤ c}` is compact. -/
theorem isCompact_jointLyapunov_sublevel
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) (c : ℝ) :
    IsCompact {z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N |
      jointLyapunov Y σ ℓ ys us lam γ ρ N z ≤ c} := by
  have _ : Fintype {I // I ∈ vertexIndexSet Y σ} := Fintype.ofFinite _
  let z₀ : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ :=
    (fun _ ↦ ys, fun _ ↦ us, us, 0)
  have hz₀ : z₀ ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N := by
    refine ⟨fun _ ↦ hreg.feasible, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simpa [z₀] using hreg.feasible
  have hfz₀ : jointLyapunov Y σ ℓ ys us lam γ ρ N z₀ = 0 := by
    simp [jointLyapunov_def, z₀]
  have hbdd₀ : Bornology.IsBounded
      {z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N |
        jointLyapunov Y σ ℓ ys us lam γ ρ N z ≤ jointLyapunov Y σ ℓ ys us lam γ ρ N z₀} := by
    have hcomp_box : IsCompact
        (({fun _ : Fin (N + 1) ↦ ys} : Set (Fin (N + 1) → Fin m → ℝ)) ×ˢ
          ({fun _ : Fin N ↦ us} : Set (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) ×ˢ
          ({us} : Set ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ)) ×ˢ
          Set.Icc (0 : ℝ) 1) :=
      isCompact_singleton.prod (isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc))
    refine hcomp_box.isBounded.subset ?_
    rintro z ⟨hz, hle⟩
    rw [hfz₀] at hle
    obtain ⟨hy, hu, huN, hα⟩ :=
      jointLyapunov_le_zero_imp hXconv hUconv hℓ_strict hreg hγ1 hρ0 hz hle
    exact ⟨hy, hu, huN, hα⟩
  exact isCompact_sublevel_of_isCompact_min_sublevel
    (isClosed_jointFeasibleFree hXcl hUcl) (convex_jointFeasibleFree hXconv hUconv)
    (continuous_jointLyapunov hℓ_cont).continuousOn
    ((convexOn_jointLyapunov hℓ_strict.convexOn).subset (Set.subset_univ _)
      (convex_jointFeasibleFree hXconv hUconv))
    hz₀ hbdd₀ c

private lemma lyapunovTube_le_jointLyapunov
    {z : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ}
    (hz : z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N) :
    lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N z.1 ≤
      (jointLyapunov Y σ ℓ ys us lam γ ρ N z : EReal) := by
  rw [lyapunovTube_def, jointLyapunov_def, EReal.coe_add, EReal.coe_add, add_assoc]
  refine add_le_add ?_ ?_
  · rw [← ereal_finset_sum_coe]
    exact Finset.sum_le_sum fun k _ ↦ rotatedCost_le_of_mem (hz.1 k)
  · rw [← EReal.coe_add]
    exact terminalCost_le_of_feasible hz.2.1 hz.2.2

private lemma cctmpcObjective_le_jointLyapunov_add_const
    {z : (Fin (N + 1) → Fin m → ℝ) ×
      (Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) ×
      ({I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) × ℝ}
    (hz : z ∈ jointFeasibleFree Y σ Abar Bbar C X U W ys N) :
    cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N z.1 z.2.1 ≤
      (jointLyapunov Y σ ℓ ys us lam γ ρ N z : EReal) +
        (((N : ℝ) * ℓ (ys, us) : ℝ) : EReal) := by
  rw [cctmpcObjective_eq_rotated_add_const, jointLyapunov_def]
  have hterm := terminalCost_le_of_feasible (ℓ := ℓ) (ys := ys) (us := us) (lam := lam)
    (γ := γ) (ρ := ρ) hz.2.1 hz.2.2
  have hinner :
      ((∑ k : Fin N,
          (ℓ (z.1 k.castSucc, z.2.1 k) + lam ⬝ᵥ (z.1 k.castSucc - z.1 k.succ) - ℓ (ys, us)) : ℝ) :
          EReal) +
        terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (z.1 (Fin.last N)) ≤
      ((∑ k : Fin N,
          (ℓ (z.1 k.castSucc, z.2.1 k) + lam ⬝ᵥ (z.1 k.castSucc - z.1 k.succ) - ℓ (ys, us)) +
        (ℓ (z.1 (Fin.last N), z.2.2.1) +
          lam ⬝ᵥ (z.1 (Fin.last N) - (ys + z.2.2.2 • (σ - ys))) - ℓ (ys, us)) +
        ρ * z.2.2.2 / (1 - γ) : ℝ) : EReal) := by
    rw [add_assoc (∑ k : Fin N, _), EReal.coe_add]
    exact add_le_add le_rfl hterm
  exact add_le_add hinner le_rfl

/-- Every CCTMPC minimizer `(yStar, uStar)` admits terminal witnesses `(uNStar, αStar)` forming a
global minimizer of `jointLyapunov` on `jointFeasible`, and attains exact equality with the
rotated tube Lyapunov function $\mathcal{L}(y^\star)$. -/
theorem exists_joint_witness_of_isMinimizer
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) {xHat : Fin nx → ℝ}
    {yStar : Fin (N + 1) → Fin m → ℝ}
    {uStar : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hmin : IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N xHat yStar uStar) :
    ∃ (uNStar : {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ) (αStar : ℝ),
      (yStar, uStar, uNStar, αStar) ∈ jointFeasible Y σ Abar Bbar C X U W ys N xHat ∧
      IsMinOn (jointLyapunov Y σ ℓ ys us lam γ ρ N)
        (jointFeasible Y σ Abar Bbar C X U W ys N xHat) (yStar, uStar, uNStar, αStar) ∧
      lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar =
        (jointLyapunov Y σ ℓ ys us lam γ ρ N (yStar, uStar, uNStar, αStar) : EReal) ∧
      cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar uStar =
        lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar +
          (((N : ℝ) * ℓ (ys, us) : ℝ) : EReal) := by
  have hfin : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (yStar (Fin.last N)) < ⊤ :=
    (isFeasibleCCTMPC_iff_terminalCost_lt_top.mp hmin.1).2.2
  obtain ⟨αStar, hαStar, uNStar, huNStar, hM_eq, _⟩ :=
    terminalCost_attained hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0 hfin
  let zStar := (yStar, uStar, uNStar, αStar)
  have hzStar : zStar ∈ jointFeasible Y σ Abar Bbar C X U W ys N xHat :=
    ⟨⟨hmin.1.2.1, hαStar, huNStar⟩, hmin.1.1⟩
  have hobj_eq : cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar uStar =
      (jointLyapunov Y σ ℓ ys us lam γ ρ N zStar : EReal) +
        (((N : ℝ) * ℓ (ys, us) : ℝ) : EReal) := by
    rw [cctmpcObjective_eq_rotated_add_const, hM_eq, jointLyapunov_def, ← EReal.coe_add,
      add_assoc]
  have hmin_joint : IsMinOn (jointLyapunov Y σ ℓ ys us lam γ ρ N)
      (jointFeasible Y σ Abar Bbar C X U W ys N xHat) zStar := by
    intro z hz
    have hfeas_z : IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat z.1 z.2.1 :=
      ⟨hz.2, hz.1.1, z.2.2.2, hz.1.2.1, z.2.2.1, hz.1.2.2⟩
    have hle := (hmin.2 z.1 z.2.1 hfeas_z).trans
      (cctmpcObjective_le_jointLyapunov_add_const hz.1)
    rw [hobj_eq] at hle
    exact EReal.coe_le_coe_iff.mp (ereal_le_of_add_coe_le hle)
  have hL_eq : lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar =
      (jointLyapunov Y σ ℓ ys us lam γ ρ N zStar : EReal) := by
    refine le_antisymm (lyapunovTube_le_jointLyapunov hzStar.1) ?_
    choose uOpt huOpt hRopt using fun k : Fin N ↦
      rotatedCost_attained hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg ⟨uStar k, hmin.1.2.1 k⟩
    have hfeas_opt : IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat yStar uOpt :=
      ⟨hmin.1.1, huOpt, hmin.1.2.2⟩
    have hobj_opt : cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar uOpt =
        lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar +
          (((N : ℝ) * ℓ (ys, us) : ℝ) : EReal) := by
      rw [cctmpcObjective_eq_rotated_add_const, lyapunovTube_def, ← ereal_finset_sum_coe]
      congr 2; exact Finset.sum_congr rfl fun k _ ↦ (hRopt k).symm
    have hle := hmin.2 yStar uOpt hfeas_opt
    rw [hobj_eq, hobj_opt] at hle
    exact ereal_le_of_add_coe_le hle
  exact ⟨uNStar, αStar, hzStar, hmin_joint, hL_eq, hL_eq ▸ hobj_eq⟩

/-- Any CCTMPC minimizer `(yStar, uStar)` at `xHat` minimizes the rotated tube Lyapunov function
$\mathcal{L}(y)$ over all tubes enclosing `xHat`. -/
theorem lyapunovTube_le_of_isMinimizer
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) {xHat : Fin nx → ℝ}
    {yStar : Fin (N + 1) → Fin m → ℝ}
    {uStar : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (hmin : IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N xHat yStar uStar)
    {y : Fin (N + 1) → Fin m → ℝ} (hy0 : xHat ∈ Y.halfspacePolyhedron (y 0)) :
    lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N yStar ≤
      lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y := by
  by_cases htop : lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y = ⊤
  · rw [htop]; exact le_top
  have hlt : lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y < ⊤ :=
    lt_top_iff_ne_top.mpr htop
  rw [lyapunovTube_def] at hlt
  have hsum0 := ereal_finset_sum_nonneg (Finset.univ : Finset (Fin N)) fun k _ ↦
    rotatedCost_nonneg hreg (y k.castSucc) (y k.succ)
  have hterm0 := terminalCost_nonneg hreg hγ1 hρ0 (y (Fin.last N))
  have hsum_lt :
      (∑ k : Fin N, rotatedCost Y σ Abar Bbar C X U W ℓ ys us lam (y k.castSucc) (y k.succ)) < ⊤ :=
    lt_of_le_of_lt (by simpa using add_le_add (le_refl _) hterm0) hlt
  have hterm_lt : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (y (Fin.last N)) < ⊤ :=
    lt_of_le_of_lt (by simpa using add_le_add hsum0 (le_refl _)) hlt
  have hk_lt := (ereal_finset_sum_lt_top_iff (Finset.univ : Finset (Fin N)) fun k _ ↦
    rotatedCost_nonneg hreg (y k.castSucc) (y k.succ)).mp hsum_lt
  choose u hu hRu using fun k : Fin N ↦
    rotatedCost_attained hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg
      (rotatedCost_lt_top_iff_nonempty.mp (hk_lt k (Finset.mem_univ k)))
  have hfeas : IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u :=
    isFeasibleCCTMPC_iff_terminalCost_lt_top.mpr ⟨hy0, hu, hterm_lt⟩
  obtain ⟨_, _, _, _, _, hobj_star⟩ :=
    exists_joint_witness_of_isMinimizer hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0 hmin
  have hobj_y : cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y u =
      lyapunovTube Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y +
        (((N : ℝ) * ℓ (ys, us) : ℝ) : EReal) := by
    rw [cctmpcObjective_eq_rotated_add_const, lyapunovTube_def, ← ereal_finset_sum_coe]
    congr 2; exact Finset.sum_congr rfl fun k _ ↦ (hRu k).symm
  have hle := hmin.2 y u hfeas
  rw [hobj_star, hobj_y] at hle
  exact ereal_le_of_add_coe_le hle

/-- Existence of a minimizer `(yStar, uStar)` of the CCTMPC problem whenever it is feasible at
`xHat`. -/
theorem exists_cctmpcMinimizer
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) {xHat : Fin nx → ℝ}
    (hfeas : ∃ y u, IsFeasibleCCTMPC Y σ Abar Bbar C X U W ys N xHat y u) :
    ∃ yStar uStar, IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N xHat yStar uStar := by
  obtain ⟨y₀, u₀, hx₀, hu₀, α₀, hα₀, uN₀, huN₀⟩ := hfeas
  let z₀ := (y₀, u₀, uN₀, α₀)
  have hz₀ : z₀ ∈ jointFeasible Y σ Abar Bbar C X U W ys N xHat := ⟨⟨hu₀, hα₀, huN₀⟩, hx₀⟩
  have hK := isCompact_jointLyapunov_sublevel (N := N) hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict
    hreg hγ1 hρ0 (jointLyapunov Y σ ℓ ys us lam γ ρ N z₀)
  have hsub_comp : IsCompact {z ∈ jointFeasible Y σ Abar Bbar C X U W ys N xHat |
      jointLyapunov Y σ ℓ ys us lam γ ρ N z ≤ jointLyapunov Y σ ℓ ys us lam γ ρ N z₀} := by
    have hcl : IsClosed {z ∈ jointFeasible Y σ Abar Bbar C X U W ys N xHat |
        jointLyapunov Y σ ℓ ys us lam γ ρ N z ≤ jointLyapunov Y σ ℓ ys us lam γ ρ N z₀} :=
      (continuous_jointLyapunov hℓ_cont).continuousOn.preimage_isClosed_of_isClosed
        (isClosed_jointFeasible hXcl hUcl xHat) isClosed_Iic
    exact hK.of_isClosed_subset hcl fun z ⟨⟨hzf, _⟩, hle⟩ ↦ ⟨hzf, hle⟩
  obtain ⟨⟨yStar, uStar, uNStar, αStar⟩, hzStar, hmin_z⟩ := exists_isMinOn_of_isCompact_sublevel
    (continuous_jointLyapunov hℓ_cont).continuousOn hz₀ hsub_comp
  refine ⟨yStar, uStar, ⟨hzStar.2, hzStar.1.1, αStar, hzStar.1.2.1, uNStar, hzStar.1.2.2⟩,
    fun y u hyu ↦ ?_⟩
  have hfin : terminalCost Y σ Abar Bbar C X U W ℓ ys us lam γ ρ (y (Fin.last N)) < ⊤ :=
    (isFeasibleCCTMPC_iff_terminalCost_lt_top.mp hyu).2.2
  obtain ⟨α, hα, uN, huN, hM_eq, _⟩ :=
    terminalCost_attained hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0 hfin
  have hz_mem : (y, u, uN, α) ∈ jointFeasible Y σ Abar Bbar C X U W ys N xHat :=
    ⟨⟨hyu.2.1, hα, huN⟩, hyu.1⟩
  have hobj_y : cctmpcObjective Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N y u =
      (jointLyapunov Y σ ℓ ys us lam γ ρ N (y, u, uN, α) : EReal) +
        (((N : ℝ) * ℓ (ys, us) : ℝ) : EReal) := by
    rw [cctmpcObjective_eq_rotated_add_const, hM_eq, jointLyapunov_def, ← EReal.coe_add, add_assoc]
  rw [hobj_y]
  exact (cctmpcObjective_le_jointLyapunov_add_const hzStar.1).trans
    (add_le_add (EReal.coe_le_coe_iff.mpr (hmin_z hz_mem)) le_rfl)

/-- Uniqueness of the optimal tube parameter sequence and vertex control sequence `(yStar, uStar)`
solving the CCTMPC problem at `xHat`. -/
theorem isCCTMPCMinimizer_unique
    (hXconv : Convex ℝ X) (hXcl : IsClosed X) (hUconv : Convex ℝ U) (hUcl : IsClosed U)
    (hℓ_cont : Continuous ℓ) (hℓ_strict : StrictConvexOn ℝ Set.univ ℓ)
    (hreg : IsRegularSteadyState Y σ Abar Bbar C X U W ℓ ys us lam)
    (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ) {xHat : Fin nx → ℝ}
    {y₁ y₂ : Fin (N + 1) → Fin m → ℝ}
    {u₁ u₂ : Fin N → {I // I ∈ vertexIndexSet Y σ} → Fin nu → ℝ}
    (h₁ : IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N xHat y₁ u₁)
    (h₂ : IsCCTMPCMinimizer Y σ Abar Bbar C X U W ℓ ys us lam γ ρ N xHat y₂ u₂) :
    y₁ = y₂ ∧ u₁ = u₂ := by
  obtain ⟨uN₁, α₁, hz₁, hmin₁, _, _⟩ :=
    exists_joint_witness_of_isMinimizer hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0 h₁
  obtain ⟨uN₂, α₂, hz₂, hmin₂, _, _⟩ :=
    exists_joint_witness_of_isMinimizer hXconv hXcl hUconv hUcl hℓ_cont hℓ_strict hreg hγ1 hρ0 h₂
  by_contra hne
  have hne_or : y₁ ≠ y₂ ∨ u₁ ≠ u₂ ∨ uN₁ ≠ uN₂ := by
    by_cases hy : y₁ = y₂
    · right; left; exact fun hu ↦ hne ⟨hy, hu⟩
    · left; exact hy
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_sum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hmid := convex_jointFeasible hXconv hUconv xHat hz₁ hz₂ hhalf_pos.le hhalf_pos.le hhalf_sum
  have hlt := jointLyapunov_strict_convex (ys := ys) (us := us) (lam := lam) (γ := γ) (ρ := ρ)
    hℓ_strict (z₁ := (y₁, u₁, uN₁, α₁)) (z₂ := (y₂, u₂, uN₂, α₂)) hne_or hhalf_pos hhalf_pos
    hhalf_sum
  have heq_val : jointLyapunov Y σ ℓ ys us lam γ ρ N (y₁, u₁, uN₁, α₁) =
      jointLyapunov Y σ ℓ ys us lam γ ρ N (y₂, u₂, uN₂, α₂) :=
    le_antisymm (hmin₁ hz₂) (hmin₂ hz₁)
  have hle_mid : jointLyapunov Y σ ℓ ys us lam γ ρ N (y₁, u₁, uN₁, α₁) ≤
      jointLyapunov Y σ ℓ ys us lam γ ρ N
        ((1 / 2 : ℝ) • (y₁, u₁, uN₁, α₁) + (1 / 2 : ℝ) • (y₂, u₂, uN₂, α₂)) :=
    hmin₁ hmid
  linarith

end JointFormulationAndMinimizers

end Papers.arxiv_2208_12554
