module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.DirectedInformation
public import Papers.arxiv_2202_09933.Defs

/-!
# Directed Information Measures and Entropy-Drift Processes (`arXiv:2202.09933v1`, Sections III–IV)

Canonical Lean 4 definitions for causal stopping times, directed mutual information, directed
KL divergence, conditional message entropy $H_t$, crossing times $\tau_\epsilon, \tau^\epsilon$,
and the pruned drift test process $L_n = Z_{t_n} + S_{t_n}$ corresponding to
`main_arxiv.tex` (`arXiv:2202.09933v1`, Sections III–IV).

## Main declarations

- `IsCausalStopTime`, `IsCausalStopTime.lt_iff`: causal bounded stopping time $T \le N$ w.r.t.
  $\mathcal{F}_t = \sigma(Y^t)$.
- `condMutualInfoAtom`, `paperDirectedMI`, `paperStoppedDirectedMI`, `masseyDirectedMI`:
  single-letter, stopped, and Massey's
  multi-letter directed mutual information.
- `avgEffChannel`, `IsMAPSymbol`, `chooseMAPSymbol`, `condKLMaxStep`, `paperDirectedKL`:
  averaged effective channel $\bar{Q}_r$, MAP symbol $x_r^*$, step-wise KL radius $D_r$, and
  directed KL divergence.
- `condMsgEntropy`, `firstHitLE`, `lastExitGE`, `prunedTime`, `potentialZ`, `driftCompS`,
  `prunedProcessL`: posterior message entropy process $H_t$, crossing
  times $\tau_\epsilon$, $\tau^\epsilon$, pruned
  time $t_n$, and drift test process $L_n$.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Stopping times, directed mutual information, and directed KL divergence -/

section DirectedMeasures

/-- Causal bounded stopping time $T \le N$ with respect to the output filtration
$\mathcal{F}_t = \sigma(Y^t)$ on an $N$-letter trajectory space `Fin N → X × S × Y`. -/
def IsCausalStopTime {X Y S : Type*} (N : ℕ) (T : (Fin N → X × S × Y) → ℕ) : Prop :=
  (∀ z, T z ≤ N) ∧
  ∀ (t : ℕ) (ht : t ≤ N), ∀ z z',
    (∀ i : Fin t, (z ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩).2.2 =
      (z' ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩).2.2) →
    (T z = t ↔ T z' = t)

/-- Equivalence characterization of `IsCausalStopTime`. -/
@[simp, grind =]
lemma isCausalStopTime_iff {X Y S : Type*} (N : ℕ) (T : (Fin N → X × S × Y) → ℕ) :
    IsCausalStopTime N T ↔
      (∀ z, T z ≤ N) ∧
      ∀ (t : ℕ) (ht : t ≤ N), ∀ z z',
        (∀ i : Fin t, (z ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩).2.2 =
          (z' ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩).2.2) →
        (T z = t ↔ T z' = t) := Iff.rfl

/-- If `T` is a causal stopping time on `Fin N → X × S × Y` and `z, z'` agree on their length-`t`
output prefix (`t ≤ N`), then `t < T z ↔ t < T z'`. -/
lemma IsCausalStopTime.lt_iff {X Y S : Type*} {N : ℕ} {T : (Fin N → X × S × Y) → ℕ}
    (hT : IsCausalStopTime N T) {t : ℕ} (ht : t ≤ N) {z z' : Fin N → X × S × Y}
    (hz : ∀ i : Fin t, (z ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩).2.2 =
      (z' ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩).2.2) :
    t < T z ↔ t < T z' := by
  have hle : T z ≤ t ↔ T z' ≤ t := by
    have hs : ∀ s ≤ t, T z = s ↔ T z' = s := fun s hs ↦
      hT.2 s (hs.trans ht) z z' fun i ↦ hz ⟨i.1, i.2.trans_le hs⟩
    constructor <;> intro h
    · rw [(hs (T z) h).mp rfl]; exact h
    · rw [(hs (T z') h).mpr rfl]; exact h
  constructor <;> intro h <;> by_contra hn <;> simp only [not_lt] at hn
  · exact absurd (hle.2 hn) (not_le_of_gt h)
  · exact absurd (hle.1 hn) (not_le_of_gt h)

/-- Conditional mutual information $I(X_r; Y_r \mid Y^{r-1} = y^{r-1})$ under `P` on `yPrev`. -/
def condMutualInfoAtom {X Y S : Type*} {N : ℕ} (P : PMF (Fin N → X × S × Y)) (r : Fin N)
    (yPrev : Fin r.1 → Y) : ℝ :=
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Fin N → X × S × Y) := ⊤
  let _ : MeasurableSingletonClass (Fin N → X × S × Y) := ⟨fun _ ↦ trivial⟩
  let yPref := fun z : Fin N → X × S × Y ↦ takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)
  if h : P.map yPref yPrev ≠ 0 then
    (mutualInfoRV (fun z ↦ (z r).1) (fun z ↦ (z r).2.2)
      (P.fiberCond yPref yPrev h).toMeasure).toReal
  else 0

/-- Definitional unfolding of `condMutualInfoAtom`. -/
lemma condMutualInfoAtom_def {X Y S : Type*} {N : ℕ} (P : PMF (Fin N → X × S × Y)) (r : Fin N)
    (yPrev : Fin r.1 → Y) :
    condMutualInfoAtom P r yPrev =
      let _ : MeasurableSpace X := ⊤
      let _ : MeasurableSpace Y := ⊤
      let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
      let _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
      let _ : MeasurableSpace (Fin N → X × S × Y) := ⊤
      let _ : MeasurableSingletonClass (Fin N → X × S × Y) := ⟨fun _ ↦ trivial⟩
      let yPref := fun z : Fin N → X × S × Y ↦ takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)
      if h : P.map yPref yPrev ≠ 0 then
        (mutualInfoRV (fun z ↦ (z r).1) (fun z ↦ (z r).2.2)
          (P.fiberCond yPref yPrev h).toMeasure).toReal
      else 0 := by rfl

/-- `0 ≤ condMutualInfoAtom P r yPrev`. -/
lemma condMutualInfoAtom_nonneg {X Y S : Type*} {N : ℕ} (P : PMF (Fin N → X × S × Y)) (r : Fin N)
    (yPrev : Fin r.1 → Y) : 0 ≤ condMutualInfoAtom P r yPrev := by
  rw [condMutualInfoAtom_def]
  dsimp only
  split_ifs
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

/-- Paper's single-letter directed mutual information (`eq:directed MI`, `main_arxiv.tex:145`):
$\sum_{i=0}^{N-1} I(X_i; Y_i \mid Y^i)$. -/
def paperDirectedMI {X Y S : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] {N : ℕ} (P : PMF (Fin N → X × S × Y)) : ℝ :=
  let _ : MeasurableSpace (Fin N → X × S × Y) := ⊤
  ∑ r : Fin N,
    condMutualInfoRVReal (fun z ↦ (z r).1) (fun z ↦ (z r).2.2)
      (fun z ↦ takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)) P.toMeasure

/-- Definitional unfolding of `paperDirectedMI`. -/
lemma paperDirectedMI_def {X Y S : Type*} [Fintype X] [Fintype Y]
    [MeasurableSpace X] [MeasurableSpace Y] {N : ℕ} (P : PMF (Fin N → X × S × Y)) :
    paperDirectedMI P =
      let _ : MeasurableSpace (Fin N → X × S × Y) := ⊤
      ∑ r : Fin N,
        condMutualInfoRVReal (fun z ↦ (z r).1) (fun z ↦ (z r).2.2)
          (fun z ↦ takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)) P.toMeasure := by rfl

/-- Paper's stopped directed mutual information (`eq:directed MI T`, `main_arxiv.tex:149`):
$\mathbb{E}[\sum_{t=1}^T I(X_t; Y_t \parallel \mathcal{F}_{t-1})]$. -/
def paperStoppedDirectedMI {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    {N : ℕ} (P : PMF (Fin N → X × S × Y)) (T : (Fin N → X × S × Y) → ℕ) : ℝ :=
  ∑ z : Fin N → X × S × Y, (P z).toReal *
    ∑ r : Fin N, if r.1 < T z then
      condMutualInfoAtom P r (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2))
    else 0

/-- Definitional unfolding of `paperStoppedDirectedMI`. -/
lemma paperStoppedDirectedMI_def {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    {N : ℕ} (P : PMF (Fin N → X × S × Y)) (T : (Fin N → X × S × Y) → ℕ) :
    paperStoppedDirectedMI P T =
      ∑ z : Fin N → X × S × Y, (P z).toReal *
        ∑ r : Fin N, if r.1 < T z then
          condMutualInfoAtom P r (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2))
        else 0 := by rfl

/-- `0 ≤ paperStoppedDirectedMI P T`. -/
lemma paperStoppedDirectedMI_nonneg {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    {N : ℕ} (P : PMF (Fin N → X × S × Y)) (T : (Fin N → X × S × Y) → ℕ) :
    0 ≤ paperStoppedDirectedMI P T := by
  rw [paperStoppedDirectedMI_def]
  refine Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_
  refine Finset.sum_nonneg fun r _ ↦ ?_
  split_ifs
  · exact condMutualInfoAtom_nonneg P r _
  · exact le_rfl

/-- Massey's true multi-letter directed mutual information
$\sum_{i=0}^{N-1} I(X^{i+1}; Y_i \mid Y^i)$ via `directedInfoRVReal` from `PaperLib`. -/
def masseyDirectedMI {X Y S : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] {N : ℕ} (P : PMF (Fin N → X × S × Y)) : ℝ :=
  let _ : MeasurableSpace (Fin N → X × S × Y) := ⊤
  let Xproc : ℕ → (Fin N → X × S × Y) → X := fun t z ↦
    if h : t < N then (z ⟨t, h⟩).1 else Classical.arbitrary X
  let Yproc : ℕ → (Fin N → X × S × Y) → Y := fun t z ↦
    if h : t < N then (z ⟨t, h⟩).2.2 else Classical.arbitrary Y
  directedInfoRVReal Xproc Yproc N P.toMeasure

/-- Definitional unfolding of `masseyDirectedMI`. -/
lemma masseyDirectedMI_def {X Y S : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y] {N : ℕ} (P : PMF (Fin N → X × S × Y)) :
    masseyDirectedMI P =
      let _ : MeasurableSpace (Fin N → X × S × Y) := ⊤
      let Xproc : ℕ → (Fin N → X × S × Y) → X := fun t z ↦
        if h : t < N then (z ⟨t, h⟩).1 else Classical.arbitrary X
      let Yproc : ℕ → (Fin N → X × S × Y) → Y := fun t z ↦
        if h : t < N then (z ⟨t, h⟩).2.2 else Classical.arbitrary Y
      directedInfoRVReal Xproc Yproc N P.toMeasure := by rfl

/-- Averaged effective channel $\bar{Q}_r(\cdot \mid x, y^{r-1}) = P_{Y_r \mid X_r, Y^{r-1}}$. -/
def avgEffChannel {X Y S : Type*} [Fintype Y] [Nonempty Y]
    {N : ℕ} (P : PMF (Fin N → X × S × Y)) (r : Fin N) (yPrev : Fin r.1 → Y) (x : X) : PMF Y :=
  condPMF P (fun z ↦ (z r).2.2)
    (fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1)) (yPrev, x)

/-- Definitional unfolding of `avgEffChannel`. -/
lemma avgEffChannel_def {X Y S : Type*} [Fintype Y] [Nonempty Y]
    {N : ℕ} (P : PMF (Fin N → X × S × Y)) (r : Fin N) (yPrev : Fin r.1 → Y) (x : X) :
    avgEffChannel P r yPrev x =
      condPMF P (fun z ↦ (z r).2.2)
        (fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1)) (yPrev, x) := by rfl

/-- Predicate specifying that `xStar` is a MAP input symbol at time `r` given `yPrev`:
$x_r^* \in \arg\max_x \mathbb{P}(X_r = x \mid Y^{r-1} = y^{r-1})$. -/
def IsMAPSymbol {X Y S : Type*} {N : ℕ}
    (P : PMF (Fin N → X × S × Y)) (r : Fin N) (yPrev : Fin r.1 → Y) (xStar : X) : Prop :=
  ∀ x : X,
    (P.map (fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1)) (yPrev, x)).toReal ≤
    (P.map (fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1))
      (yPrev, xStar)).toReal

/-- Equivalence characterization of `IsMAPSymbol`. -/
lemma isMAPSymbol_iff {X Y S : Type*} {N : ℕ}
    (P : PMF (Fin N → X × S × Y)) (r : Fin N) (yPrev : Fin r.1 → Y) (xStar : X) :
    IsMAPSymbol P r yPrev xStar ↔
      ∀ x : X,
        (P.map (fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1)) (yPrev, x)).toReal ≤
        (P.map (fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1))
          (yPrev, xStar)).toReal := Iff.rfl

/-- Canonical deterministic choice of a MAP symbol maximizing conditional input probability. -/
def chooseMAPSymbol {X Y S : Type*} [Fintype X] [Nonempty X]
    {N : ℕ} (P : PMF (Fin N → X × S × Y)) (r : Fin N) (yPrev : Fin r.1 → Y) : X :=
  (Finset.exists_max_image Finset.univ
    (fun x : X ↦
      (P.map (fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1)) (yPrev, x)).toReal)
    Finset.univ_nonempty).choose

/-- `chooseMAPSymbol` always satisfies `IsMAPSymbol`. -/
lemma chooseMAPSymbol_isMAP {X Y S : Type*} [Fintype X] [Nonempty X]
    {N : ℕ} (P : PMF (Fin N → X × S × Y)) (r : Fin N) (yPrev : Fin r.1 → Y) :
    IsMAPSymbol P r yPrev (chooseMAPSymbol P r yPrev) := fun x ↦
  (Finset.exists_max_image Finset.univ
    (fun x' : X ↦
      (P.map (fun z ↦ (takePrefix r.1 r.2.le (fun i ↦ (z i).2.2), (z r).1)) (yPrev, x')).toReal)
    Finset.univ_nonempty).choose_spec.2 x (Finset.mem_univ x)

/-- Step-wise KL divergence radius $D_r(y^{r-1})$ (`eq:D_r definition`, `main_arxiv.tex:300`). -/
def condKLMaxStep {X Y S : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {N : ℕ} (P : PMF (Fin N → X × S × Y)) (r : Fin N) (yPrev : Fin r.1 → Y)
    (xStar : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun x : X ↦
    discreteKLDiv (fun y ↦ (avgEffChannel P r yPrev xStar y).toReal)
      (fun y ↦ (avgEffChannel P r yPrev x y).toReal)

/-- Definitional unfolding of `condKLMaxStep`. -/
lemma condKLMaxStep_def {X Y S : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {N : ℕ} (P : PMF (Fin N → X × S × Y)) (r : Fin N) (yPrev : Fin r.1 → Y)
    (xStar : X) :
    condKLMaxStep P r yPrev xStar =
      Finset.univ.sup' Finset.univ_nonempty fun x : X ↦
        discreteKLDiv (fun y ↦ (avgEffChannel P r yPrev xStar y).toReal)
          (fun y ↦ (avgEffChannel P r yPrev x y).toReal) := by rfl

/-- Directed KL divergence $D(X_{T_1+1}^T \to Y_{T_1+1}^T)$ (`main_arxiv.tex:190, 203`). -/
def paperDirectedKL {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [Nonempty X]
    [Nonempty Y] {N : ℕ} (P : PMF (Fin N → X × S × Y))
    (xStarFn : ∀ r : Fin N, (Fin r.1 → Y) → X)
    (T₁ T : (Fin N → X × S × Y) → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun xSeq : Fin N → X ↦
    ∑ z : Fin N → X × S × Y, (P z).toReal *
      ∑ r : Fin N, if T₁ z ≤ r.1 ∧ r.1 < T z then
        let yPrev := takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)
        discreteKLDiv (fun y ↦ (avgEffChannel P r yPrev (xStarFn r yPrev) y).toReal)
          (fun y ↦ (avgEffChannel P r yPrev (xSeq r) y).toReal)
      else 0

/-- Definitional unfolding of `paperDirectedKL`. -/
lemma paperDirectedKL_def {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] [Nonempty X]
    [Nonempty Y] {N : ℕ} (P : PMF (Fin N → X × S × Y))
    (xStarFn : ∀ r : Fin N, (Fin r.1 → Y) → X)
    (T₁ T : (Fin N → X × S × Y) → ℕ) :
    paperDirectedKL P xStarFn T₁ T =
      Finset.univ.sup' Finset.univ_nonempty fun xSeq : Fin N → X ↦
        ∑ z : Fin N → X × S × Y, (P z).toReal *
          ∑ r : Fin N, if T₁ z ≤ r.1 ∧ r.1 < T z then
            let yPrev := takePrefix r.1 r.2.le (fun i ↦ (z i).2.2)
            discreteKLDiv (fun y ↦ (avgEffChannel P r yPrev (xStarFn r yPrev) y).toReal)
              (fun y ↦ (avgEffChannel P r yPrev (xSeq r) y).toReal)
          else 0 := by rfl

end DirectedMeasures

/-! ### Conditional message entropy process $H_t$ and pruned drift process $L_n$ -/

section DriftProcesses

/-- Conditional message entropy $H_t(\omega) = H(W \mid Y^t = y^t(\omega))$ (`eq:H processes`,
`main_arxiv.tex:213`). -/
def condMsgEntropy {X Y S : Type*} {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (t : ℕ) (ω : Fin M × (Fin N → X × S × Y)) : ℝ :=
  let P := vlcJointPMF Q stateKernel vlc
  let yPref : Fin M × (Fin N → X × S × Y) → (Fin (min t N) → Y) :=
    fun ω' ↦ takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω'.2 i).2.2)
  pmfShannonEntropyReal (condPMF P Prod.fst yPref (yPref ω))

/-- Definitional unfolding of `condMsgEntropy`. -/
lemma condMsgEntropy_def {X Y S : Type*} {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (t : ℕ) (ω : Fin M × (Fin N → X × S × Y)) :
    condMsgEntropy Q stateKernel vlc t ω =
      let P := vlcJointPMF Q stateKernel vlc
      let yPref : Fin M × (Fin N → X × S × Y) → (Fin (min t N) → Y) :=
        fun ω' ↦ takePrefix (min t N) (min_le_right t N) (fun i ↦ (ω'.2 i).2.2)
      pmfShannonEntropyReal (condPMF P Prod.fst yPref (yPref ω)) := by rfl

/-- `0 ≤ condMsgEntropy Q stateKernel vlc t ω`. -/
lemma condMsgEntropy_nonneg {X Y S : Type*} {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (t : ℕ) (ω : Fin M × (Fin N → X × S × Y)) :
    0 ≤ condMsgEntropy Q stateKernel vlc t ω := by
  rw [condMsgEntropy_def]
  exact pmfShannonEntropyReal_nonneg _

/-- `condMsgEntropy Q stateKernel vlc t ω ≤ Real.log M`. -/
lemma condMsgEntropy_le_log {X Y S : Type*} {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (t : ℕ) (ω : Fin M × (Fin N → X × S × Y)) :
    condMsgEntropy Q stateKernel vlc t ω ≤ Real.log (M : ℝ) := by
  rw [condMsgEntropy_def]
  exact (pmfShannonEntropyReal_le_log_card _).trans_eq (by simp)

/-- At `t = 0`, `condMsgEntropy ... 0 ω = Real.log M`. -/
@[simp]
lemma condMsgEntropy_zero {X Y S : Type*} {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (ω : Fin M × (Fin N → X × S × Y)) :
    condMsgEntropy Q stateKernel vlc 0 ω = Real.log (M : ℝ) := by
  rw [condMsgEntropy_def]
  dsimp only
  set P : PMF (Fin M × (Fin N → X × S × Y)) := vlcJointPMF Q stateKernel vlc
  set yPref : Fin M × (Fin N → X × S × Y) → (Fin (min 0 N) → Y) :=
    fun ω' ↦ takePrefix (min 0 N) (min_le_right 0 N) (fun i ↦ (ω'.2 i).2.2)
  have hsub : Subsingleton (Fin (min 0 N) → Y) := by rw [Nat.zero_min]; infer_instance
  have hconst : ∀ ω', yPref ω = yPref ω' := fun ω' ↦ hsub.elim _ _
  have hmap : P.map yPref = PMF.pure (yPref ω) := by
    ext v
    rw [hsub.elim v (yPref ω), PMF.map_apply, PMF.pure_apply_self]
    exact (tsum_congr fun a ↦ by simp [hconst a]).trans P.tsum_coe
  have hmap_self : P.map yPref (yPref ω) = 1 := by rw [hmap, PMF.pure_apply_self]
  have hne : P.map yPref (yPref ω) ≠ 0 := by rw [hmap_self]; exact one_ne_zero
  have hcond : condPMF P Prod.fst yPref (yPref ω) = PMF.uniformFintype (Fin M) := by
    rw [condPMF_of_ne_zero _ _ _ hne]
    ext w
    rw [PMF.map_apply, ← map_fst_vlcJointPMF Q stateKernel vlc, PMF.map_apply]
    refine tsum_congr fun ω' ↦ ?_
    dsimp only [P]
    rw [PMF.fiberCond_apply, hmap_self]
    simp [(hconst ω').symm]
  rw [hcond]
  exact ((pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin M))).mpr rfl).trans
    (by simp)

/-- First hitting time $\tau_\epsilon = \inf\{t > 0 : H_t \le \epsilon\} \wedge N$ (`eq:Tleps`). -/
def firstHitLE {Ω : Type*} (H : ℕ → Ω → ℝ) (ε : ℝ) (N : ℕ) (ω : Ω) : ℕ :=
  let _ := Classical.propDecidable
  let s := (Finset.Icc 1 N).filter fun t ↦ H t ω ≤ ε
  if h : s.Nonempty then s.min' h else N

/-- Definitional unfolding of `firstHitLE`. -/
lemma firstHitLE_def {Ω : Type*} (H : ℕ → Ω → ℝ) (ε : ℝ) (N : ℕ) (ω : Ω) :
    firstHitLE H ε N ω =
      let _ := Classical.propDecidable
      let s := (Finset.Icc 1 N).filter fun t ↦ H t ω ≤ ε
      if h : s.Nonempty then s.min' h else N := by rfl

/-- `firstHitLE H ε N ω ≤ N`. -/
lemma firstHitLE_le {Ω : Type*} (H : ℕ → Ω → ℝ) (ε : ℝ) (N : ℕ) (ω : Ω) :
    firstHitLE H ε N ω ≤ N := by
  rw [firstHitLE_def]
  dsimp only
  split_ifs with h
  · exact ((Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2)
  · exact le_rfl

/-- Last exit time $\tau^\epsilon = \sup\{t > 0 : H_{t-1} \ge \epsilon\} \wedge N$ (`eq:Tueps`). -/
def lastExitGE {Ω : Type*} (H : ℕ → Ω → ℝ) (ε : ℝ) (N : ℕ) (ω : Ω) : ℕ :=
  let _ := Classical.propDecidable
  if ∃ t : ℕ, N < t ∧ ε ≤ H (t - 1) ω then N
  else
    let s := (Finset.Icc 1 N).filter fun t ↦ ε ≤ H (t - 1) ω
    if h : s.Nonempty then s.max' h else 0

/-- Definitional unfolding of `lastExitGE`. -/
lemma lastExitGE_def {Ω : Type*} (H : ℕ → Ω → ℝ) (ε : ℝ) (N : ℕ) (ω : Ω) :
    lastExitGE H ε N ω =
      let _ := Classical.propDecidable
      if ∃ t : ℕ, N < t ∧ ε ≤ H (t - 1) ω then N
      else
        let s := (Finset.Icc 1 N).filter fun t ↦ ε ≤ H (t - 1) ω
        if h : s.Nonempty then s.max' h else 0 := by rfl

/-- `lastExitGE H ε N ω ≤ N`. -/
lemma lastExitGE_le {Ω : Type*} (H : ℕ → Ω → ℝ) (ε : ℝ) (N : ℕ) (ω : Ω) :
    lastExitGE H ε N ω ≤ N := by
  rw [lastExitGE_def]
  dsimp only
  split_ifs with h1 h2
  · exact le_rfl
  · exact ((Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ h2)).1).2)
  · exact Nat.zero_le N

/-- Pruned time process $t_n$ (`eq:tn`, `main_arxiv.tex:237-241`). -/
def prunedTime {Ω : Type*} (H : ℕ → Ω → ℝ) (ε : ℝ) (N n : ℕ) (ω : Ω) : ℕ :=
  if n < firstHitLE H ε N ω then n
  else if n ≤ N then max n (lastExitGE H ε N ω) else N

/-- Definitional unfolding of `prunedTime`. -/
lemma prunedTime_def {Ω : Type*} (H : ℕ → Ω → ℝ) (ε : ℝ) (N n : ℕ) (ω : Ω) :
    prunedTime H ε N n ω =
      if n < firstHitLE H ε N ω then n
      else if n ≤ N then max n (lastExitGE H ε N ω) else N := by rfl

/-- `prunedTime H ε N n ω ≤ N` for all `n`. -/
lemma prunedTime_le {Ω : Type*} (H : ℕ → Ω → ℝ) (ε : ℝ) (N n : ℕ) (ω : Ω) :
    prunedTime H ε N n ω ≤ N := by
  rw [prunedTime_def]
  split_ifs with h1 h2
  · exact h1.le.trans (firstHitLE_le H ε N ω)
  · exact max_le h2 (lastExitGE_le H ε N ω)
  · exact le_rfl

/-- Drift test potential $Z_t$ (`main_arxiv.tex:260-262`). -/
def potentialZ {Ω : Type*} (H : ℕ → Ω → ℝ) (ε I D lam : ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  if ε ≤ H t ω then (H t ω - ε) / I
  else
    Real.log (H t ω / ε) / D + (1 - Real.exp (lam * Real.log (H t ω / ε))) / (lam * D)

/-- Definitional unfolding of `potentialZ`. -/
lemma potentialZ_def {Ω : Type*} (H : ℕ → Ω → ℝ) (ε I D lam : ℝ) (t : ℕ) (ω : Ω) :
    potentialZ H ε I D lam t ω =
      if ε ≤ H t ω then (H t ω - ε) / I
      else
        Real.log (H t ω / ε) / D + (1 - Real.exp (lam * Real.log (H t ω / ε))) / (lam * D) := by
  rfl

/-- Drift compensator $S_t$ (`main_arxiv.tex:264`). -/
def driftCompS {Ω : Type*} (H : ℕ → Ω → ℝ) (k₁ k₂ : ℕ → ℝ) (k₄ ε I D : ℝ) (N t : ℕ)
    (ω : Ω) : ℝ :=
  let _ := Classical.propDecidable
  let τ₁ := firstHitLE H ε N ω
  let τ₂ := lastExitGE H ε N ω
  (∑ r ∈ Finset.Icc 1 (min t τ₁), k₁ r / I) +
    (∑ r ∈ Finset.Icc (min t τ₁ + 1) (min t τ₂),
      if Real.sqrt ε ≤ H (r - 1) ω then k₄ / I else 0) +
    (∑ r ∈ Finset.Icc (min t τ₂ + 1) t, k₂ r / D) +
    (if τ₂ ≤ t then Real.sqrt ε * (N : ℝ) / I else 0)

/-- Definitional unfolding of `driftCompS`. -/
lemma driftCompS_def {Ω : Type*} (H : ℕ → Ω → ℝ) (k₁ k₂ : ℕ → ℝ) (k₄ ε I D : ℝ) (N t : ℕ)
    (ω : Ω) :
    driftCompS H k₁ k₂ k₄ ε I D N t ω =
      let _ := Classical.propDecidable
      let τ₁ := firstHitLE H ε N ω
      let τ₂ := lastExitGE H ε N ω
      (∑ r ∈ Finset.Icc 1 (min t τ₁), k₁ r / I) +
        (∑ r ∈ Finset.Icc (min t τ₁ + 1) (min t τ₂),
          if Real.sqrt ε ≤ H (r - 1) ω then k₄ / I else 0) +
        (∑ r ∈ Finset.Icc (min t τ₂ + 1) t, k₂ r / D) +
        (if τ₂ ≤ t then Real.sqrt ε * (N : ℝ) / I else 0) := by rfl

/-- Time-pruned test process $L_n = Z_{t_n} + S_{t_n}$ (`main_arxiv.tex:266`). -/
def prunedProcessL {Ω : Type*} (H : ℕ → Ω → ℝ) (k₁ k₂ : ℕ → ℝ) (k₄ ε I D lam : ℝ)
    (N n : ℕ) (ω : Ω) : ℝ :=
  potentialZ H ε I D lam (prunedTime H ε N n ω) ω +
    driftCompS H k₁ k₂ k₄ ε I D N (prunedTime H ε N n ω) ω

/-- Definitional unfolding of `prunedProcessL`. -/
lemma prunedProcessL_def {Ω : Type*} (H : ℕ → Ω → ℝ) (k₁ k₂ : ℕ → ℝ) (k₄ ε I D lam : ℝ)
    (N n : ℕ) (ω : Ω) :
    prunedProcessL H k₁ k₂ k₄ ε I D lam N n ω =
      potentialZ H ε I D lam (prunedTime H ε N n ω) ω +
        driftCompS H k₁ k₂ k₄ ε I D N (prunedTime H ε N n ω) ω := by rfl

end DriftProcesses

end Papers.arxiv_2202_09933

end
