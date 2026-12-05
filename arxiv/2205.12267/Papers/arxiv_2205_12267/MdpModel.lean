module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyang Pang, Wanchun Liu, Yonghui Li,
   Branka Vucetic, "DRL-based Resource Allocation in Remote State Estimation", arXiv:2205.12267
   (v1), https://arxiv.org/abs/2205.12267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12267.OmaNomaAccess
public import Papers.arxiv_2205_12267.IrcNomaAccess
public import Papers.arxiv_2205_12267.PlantDynamics
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.Kernel.PMF

/-!
# Unified Multiple-Access MDP Model and Markov Engine

Formalizes Sections II.D, III.A, and III.B of *DRL-based Resource Allocation in Remote State
Estimation* (`arXiv:2205.12267v1`) under standard Lean axioms: unified multiple-access
interface, MDP state/kernel/path law, MSE cost and mean-square stability, and backward Markov
failure bounds.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_12267
open MeasureTheory ProbabilityTheory
open scoped Matrix

/-! ### 1. Unified multiple-access interface -/
section AccessSchemeInterface
/-- Multiple-access scheme index: Scenario 1 (OMA), 2 (single-channel NOMA), or 3 (IRC-SIC). -/
inductive AccessScheme : Type
  /-- Scenario 1: orthogonal multiple access (OMA). -/ | oma
  /-- Scenario 2: multi-sensor single-channel NOMA with SIC. -/ | noma2
  /-- Scenario 3: multi-sensor multi-channel NOMA with multi-round IRC-SIC. -/ | noma3
  deriving DecidableEq
/-- Resource allocation action type indexed by `AccessScheme`. -/
abbrev SchemeAction (N M : ℕ) (Pmax : ℝ) : AccessScheme → Type
  | .oma => OmaAction N M | .noma2 => Noma2Action N M Pmax | .noma3 => Noma3Action N M Pmax

section FailProbDefs
variable {N M : ℕ} {Pmax : ℝ} {G : Type*} (gain : G → ℝ) (coeff : G → ℂ) (σSq b l : ℝ)
  (g : Fin N → Fin M → G)
/-- Packet decoding failure probability $\hat{\varepsilon}_n$ under scheme `s` and action `a`. -/
def schemeFailProb : (s : AccessScheme) → SchemeAction N M Pmax s → Fin N → ℝ
  | .oma, a => omaFailProb gain Pmax σSq b l g a
  | .noma2, a => noma2FailProb gain σSq b l g a
  | .noma3, a => noma3FailProb σSq b l a coeff g
theorem schemeFailProb_def (s : AccessScheme) (a : SchemeAction N M Pmax s) :
    schemeFailProb gain coeff σSq b l g s a = match s, a with
      | .oma, a => omaFailProb gain Pmax σSq b l g a | .noma2, a => noma2FailProb gain σSq b l g a
      | .noma3, a => noma3FailProb σSq b l a coeff g := by cases s <;> rfl
@[simp] theorem schemeFailProb_oma (a : OmaAction N M) : schemeFailProb (Pmax := Pmax) gain
    coeff σSq b l g .oma a = omaFailProb gain Pmax σSq b l g a := by rfl
@[simp] theorem schemeFailProb_noma2 (a : Noma2Action N M Pmax) :
    schemeFailProb gain coeff σSq b l g .noma2 a = noma2FailProb gain σSq b l g a := by rfl
@[simp] theorem schemeFailProb_noma3 (a : Noma3Action N M Pmax) :
    schemeFailProb gain coeff σSq b l g .noma3 a = noma3FailProb σSq b l a coeff g := by rfl
/-- Every unified decoding failure probability is strictly positive. -/
theorem schemeFailProb_pos (s : AccessScheme) (a : SchemeAction N M Pmax s) (n : Fin N) :
    0 < schemeFailProb gain coeff σSq b l g s a n := by
  cases s <;> [exact omaFailProb_pos ..; exact noma2FailProb_pos ..; exact noma3FailProb_pos ..]
/-- Every unified decoding failure probability is nonnegative. -/
theorem schemeFailProb_nonneg (s : AccessScheme) (a : SchemeAction N M Pmax s) (n : Fin N) :
    0 ≤ schemeFailProb gain coeff σSq b l g s a n := (schemeFailProb_pos ..).le
/-- Every unified decoding failure probability is at most `1`. -/
theorem schemeFailProb_le_one (s : AccessScheme) (a : SchemeAction N M Pmax s) (n : Fin N) :
    schemeFailProb gain coeff σSq b l g s a n ≤ 1 := by
  cases s <;>
    [exact omaFailProb_le_one ..; exact noma2FailProb_le_one ..; exact noma3FailProb_le_one ..]
end FailProbDefs

/-- Across all three schemes, every decoding failure probability is at least `psiEntry`. -/
theorem psiEntry_le_schemeFailProb {N M : ℕ} [NeZero M] {Pmax σSq b l : ℝ} {G : Type*}
    {gain : G → ℝ} {coeff : G → ℂ} (hb : 0 ≤ b) (hl : 0 < l) (hP : 0 ≤ Pmax) (hσ : 0 < σSq)
    (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u) (hgain : ∀ u, 0 ≤ gain u) (g : Fin N → Fin M → G)
    (s : AccessScheme) (a : SchemeAction N M Pmax s) (n : Fin N) :
    psiEntry gain Pmax σSq b l (g n) ≤ schemeFailProb gain coeff σSq b l g s a n := by
  cases s <;> [exact psiEntry_le_omaFailProb hgain hb hl hP hσ.le g _ n;
    exact psiEntry_le_noma2FailProb hgain hb hl hσ g _ n;
    exact psiEntry_le_noma3FailProb hb hl hP hσ hcoeff hgain _ g n]

/-- Under each scheme when `M ≤ N`, any target sensor `nStar` can achieve `psiEntry`. -/
theorem exists_schemeAction_failProb_eq_psi {N M : ℕ} {Pmax σSq b l : ℝ} {G : Type*}
    {gain : G → ℝ} {coeff : G → ℂ} (s : AccessScheme) (hMN : M ≤ N) [NeZero M]
    (hP : 0 < Pmax) (hσ : 0 < σSq) (hgain : ∀ u, 0 < gain u)
    (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u) (g : Fin N → Fin M → G) (nStar : Fin N) :
    ∃ a : SchemeAction N M Pmax s,
      schemeFailProb gain coeff σSq b l g s a nStar = psiEntry gain Pmax σSq b l (g nStar) :=
  match s with
  | .oma => ⟨_, omaPersistentAction_failProb_eq hMN gain Pmax σSq b l g nStar⟩
  | .noma2 => ⟨_, noma2FailProb_noma2SingleAction_self hP.le gain σSq b l g nStar⟩
  | .noma3 => ⟨_, noma3FailProb_noma3SingleAction hgain hP hσ b l hcoeff nStar g⟩
end AccessSchemeInterface

/-! ### 2. MDP state space, transition kernel, and path law -/
section MdpStateAndLaw
/-- Channel state matrix $\mathbf{G}(t) \in \mathcal{G}^{M \times N}$. -/
abbrev ChannelMatrixState (N M : ℕ) (G : Type*) := Fin N → Fin M → G
/-- Age-of-Information vector $\boldsymbol{\tau}(t) \in \mathbb{N}_+^N$. -/
abbrev AoIVec (N : ℕ) := Fin N → ℕ+
/-- MDP state $\mathbf{s}(t) = (\mathbf{G}(t), \boldsymbol{\tau}(t))$. -/
@[ext] structure MdpState (N M : ℕ) (G : Type*) where
  /-- Channel gain matrix $\mathbf{G}(t)$. -/ channel : ChannelMatrixState N M G
  /-- Age-of-Information vector $\boldsymbol{\tau}(t)$. -/ aoi : AoIVec N
instance instMeasurableSpaceMdpState (N M : ℕ) (G : Type*) : MeasurableSpace (MdpState N M G) := ⊤
instance instDiscreteMeasurableSpaceMdpState (N M : ℕ) (G : Type*) :
    DiscreteMeasurableSpace (MdpState N M G) := ⟨fun _ ↦ trivial⟩
instance instDecidableEqMdpState (N M : ℕ) (G : Type*) [DecidableEq G] :
    DecidableEq (MdpState N M G) := fun x y ↦ decidable_of_iff
  (x.channel = y.channel ∧ x.aoi = y.aoi) ⟨fun ⟨hc, ha⟩ ↦ MdpState.ext hc ha, (· ▸ ⟨rfl, rfl⟩)⟩
/-- Equivalence between `MdpState N M G` and `ChannelMatrixState N M G × AoIVec N`. -/
def mdpStateEquiv (N M : ℕ) (G : Type*) : MdpState N M G ≃ ChannelMatrixState N M G × AoIVec N :=
  ⟨fun st ↦ (st.channel, st.aoi), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem mdpStateEquiv_apply {N M : ℕ} {G : Type*} (st : MdpState N M G) :
    mdpStateEquiv N M G st = (st.channel, st.aoi) := by rfl
@[simp] theorem mdpStateEquiv_symm_apply {N M : ℕ} {G : Type*}
    (p : ChannelMatrixState N M G × AoIVec N) : (mdpStateEquiv N M G).symm p = ⟨p.1, p.2⟩ := by rfl
instance instCountableMdpState (N M : ℕ) (G : Type*) [Countable G] :
    Countable (MdpState N M G) := (mdpStateEquiv N M G).injective.countable
/-- Stationary deterministic policy $\pi : \mathcal{S} \to \mathcal{A}$ under scheme `s`. -/
abbrev StationaryPolicy (N M : ℕ) (G : Type*) (Pmax : ℝ) (s : AccessScheme) :=
  MdpState N M G → SchemeAction N M Pmax s

section JointChannelPMFDefs
variable {N M : ℕ} {G : Type*} [Fintype G]
  (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
  (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (g : Fin N → Fin M → G)
/-- Joint independent Markov channel transition PMF $\prod_{n=1}^N [\mathbf{M}_n]_{g_n, g'_n}$. -/
def jointChannelPMF : PMF (Fin N → Fin M → G) := PMF.ofFintype
  (fun g' ↦ ∏ n : Fin N, ENNReal.ofReal (Mmat n (g n) (g' n)))
  (by rw [← Fintype.prod_sum fun n (j : Fin M → G) ↦ ENNReal.ofReal (Mmat n (g n) j)]
      exact Finset.prod_eq_one fun n _ ↦ by
        simp [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hM_nn n (g n) j), hM_row])
theorem jointChannelPMF_def : jointChannelPMF Mmat hM_nn hM_row g = PMF.ofFintype
    (fun g' ↦ ∏ n : Fin N, ENNReal.ofReal (Mmat n (g n) (g' n)))
    (by rw [← Fintype.prod_sum fun n (j : Fin M → G) ↦ ENNReal.ofReal (Mmat n (g n) j)]
        exact Finset.prod_eq_one fun n _ ↦ by
          simp [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hM_nn n (g n) j), hM_row]) := by rfl
@[simp] theorem jointChannelPMF_apply (g' : Fin N → Fin M → G) :
    jointChannelPMF Mmat hM_nn hM_row g g' = ∏ n : Fin N, ENNReal.ofReal (Mmat n (g n) (g' n)) :=
  by rw [jointChannelPMF_def, PMF.ofFintype_apply]
end JointChannelPMFDefs

section JointSuccessPMFDefs
variable {N : ℕ} (ε : Fin N → ℝ) (hε₀ : ∀ n, 0 ≤ ε n) (hε₁ : ∀ n, ε n ≤ 1)
/-- Joint independent packet success indicator PMF given failure probabilities `ε`. -/
def jointSuccessPMF : PMF (Fin N → Bool) := PMF.ofFintype
  (fun b ↦ ∏ n : Fin N, ENNReal.ofReal (if b n then 1 - ε n else ε n))
  (by rw [← Fintype.prod_sum fun n (b : Bool) ↦ ENNReal.ofReal (if b then 1 - ε n else ε n)]
      exact Finset.prod_eq_one fun n _ ↦ by
        simp [← ENNReal.ofReal_add (sub_nonneg.mpr (hε₁ n)) (hε₀ n)])
theorem jointSuccessPMF_def : jointSuccessPMF ε hε₀ hε₁ = PMF.ofFintype
    (fun b ↦ ∏ n : Fin N, ENNReal.ofReal (if b n then 1 - ε n else ε n))
    (by rw [← Fintype.prod_sum fun n (b : Bool) ↦ ENNReal.ofReal (if b then 1 - ε n else ε n)]
        exact Finset.prod_eq_one fun n _ ↦ by
          simp [← ENNReal.ofReal_add (sub_nonneg.mpr (hε₁ n)) (hε₀ n)]) := by rfl
@[simp] theorem jointSuccessPMF_apply (b : Fin N → Bool) : jointSuccessPMF ε hε₀ hε₁ b =
    ∏ n : Fin N, ENNReal.ofReal (if b n then 1 - ε n else ε n) := by
  rw [jointSuccessPMF_def, PMF.ofFintype_apply]
end JointSuccessPMFDefs

section MdpChainDefs
variable {N M : ℕ} {Pmax : ℝ} {G : Type*} [Fintype G]
  (gain : G → ℝ) (coeff : G → ℂ) (σSq b l : ℝ)
  (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
  (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
/-- One-step MDP transition PMF from state `st` under stationary policy `π`. -/
def mdpStepPMF (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc) (st : MdpState N M G) :
    PMF (MdpState N M G) := (jointChannelPMF Mmat hM_nn hM_row st.channel).bind fun g' ↦
  (jointSuccessPMF (schemeFailProb gain coeff σSq b l st.channel sc (π st))
    (fun _ ↦ schemeFailProb_nonneg ..) (fun _ ↦ schemeFailProb_le_one ..)).map
    fun succ ↦ ⟨g', fun n ↦ if succ n then 1 else st.aoi n + 1⟩
theorem mdpStepPMF_def (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    (st : MdpState N M G) : mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st =
      (jointChannelPMF Mmat hM_nn hM_row st.channel).bind fun g' ↦
        (jointSuccessPMF (schemeFailProb gain coeff σSq b l st.channel sc (π st))
          (fun _ ↦ schemeFailProb_nonneg ..) (fun _ ↦ schemeFailProb_le_one ..)).map
          fun succ ↦ ⟨g', fun n ↦ if succ n then 1 else st.aoi n + 1⟩ := by rfl
private def stepPairPMF (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    (st : MdpState N M G) : PMF ((Fin N → Fin M → G) × (Fin N → Bool)) :=
  (jointChannelPMF Mmat hM_nn hM_row st.channel).bind fun g' ↦
    (jointSuccessPMF (schemeFailProb gain coeff σSq b l st.channel sc (π st))
      (fun _ ↦ schemeFailProb_nonneg ..) (fun _ ↦ schemeFailProb_le_one ..)).map (g', ·)
private lemma mdpStepPMF_eq_map (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    (st : MdpState N M G) : mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st =
      (stepPairPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st).map
        (fun z ↦ ⟨z.1, fun n ↦ if z.2 n then 1 else st.aoi n + 1⟩) := by
  rw [mdpStepPMF_def, stepPairPMF, PMF.map_bind]; simp only [PMF.map_comp]; rfl
/-- Any real function on `MdpState` is integrable wrt `(mdpStepPMF ...).toMeasure`. -/
theorem integrable_mdpStepPMF (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    (st : MdpState N M G) (f : MdpState N M G → ℝ) :
    Integrable f (mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st).toMeasure := by
  let _ : MeasurableSpace ((Fin N → Fin M → G) × (Fin N → Bool)) := ⊤
  have _ : DiscreteMeasurableSpace ((Fin N → Fin M → G) × (Fin N → Bool)) := ⟨fun _ ↦ trivial⟩
  let sMap : (Fin N → Fin M → G) × (Fin N → Bool) → MdpState N M G :=
    fun z ↦ ⟨z.1, fun n ↦ if z.2 n then 1 else st.aoi n + 1⟩
  rw [mdpStepPMF_eq_map, ← PMF.toMeasure_map sMap _ (measurable_of_countable sMap),
    integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
      (measurable_of_countable sMap).aemeasurable]
  exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (∑ a, ‖f (sMap a)‖)
    (Filter.Eventually.of_forall fun a ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a))
/-- Exact expectation formula over the one-step transition PMF `mdpStepPMF`. -/
theorem integral_mdpStepPMF (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    (st : MdpState N M G) (f : MdpState N M G → ℝ) :
    ∫ st', f st' ∂(mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st).toMeasure =
      ∑ g' : Fin N → Fin M → G, ∑ succ : Fin N → Bool,
        (∏ n : Fin N, Mmat n (st.channel n) (g' n)) * (∏ n : Fin N,
          if succ n then 1 - schemeFailProb gain coeff σSq b l st.channel sc (π st) n
          else schemeFailProb gain coeff σSq b l st.channel sc (π st) n) *
          f ⟨g', fun n ↦ if succ n then 1 else st.aoi n + 1⟩ := by
  let _ : MeasurableSpace ((Fin N → Fin M → G) × (Fin N → Bool)) := ⊤
  have _ : DiscreteMeasurableSpace ((Fin N → Fin M → G) × (Fin N → Bool)) := ⟨fun _ ↦ trivial⟩
  let pairP := stepPairPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st
  let sMap : (Fin N → Fin M → G) × (Fin N → Bool) → MdpState N M G :=
    fun z ↦ ⟨z.1, fun n ↦ if z.2 n then 1 else st.aoi n + 1⟩
  rw [mdpStepPMF_eq_map, ← PMF.toMeasure_map sMap pairP (measurable_of_countable sMap),
    integral_map (measurable_of_countable sMap).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable, PMF.integral_eq_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g' _ ↦ Finset.sum_congr rfl fun succ _ ↦ ?_
  have hpair : pairP (g', succ) = jointChannelPMF Mmat hM_nn hM_row st.channel g' *
      jointSuccessPMF (schemeFailProb gain coeff σSq b l st.channel sc (π st))
        (fun _ ↦ schemeFailProb_nonneg ..) (fun _ ↦ schemeFailProb_le_one ..) succ := by
    dsimp only [pairP, stepPairPMF]
    rw [PMF.bind_apply, tsum_eq_single g' fun a ha ↦ by simp [PMF.map_apply, ha.symm]]
    simp [PMF.map_apply]
  rw [smul_eq_mul, hpair, ENNReal.toReal_mul, jointChannelPMF_apply, jointSuccessPMF_apply,
    ENNReal.toReal_prod, ENNReal.toReal_prod,
    Finset.prod_congr rfl fun n _ ↦ ENNReal.toReal_ofReal (hM_nn n (st.channel n) (g' n)),
    Finset.prod_congr rfl fun n _ ↦ ENNReal.toReal_ofReal (by
      split_ifs; exacts [sub_nonneg.mpr (schemeFailProb_le_one ..), schemeFailProb_nonneg ..])]
/-- Almost surely under `mdpStepPMF`, each sensor's AoI resets to `1` or increments by `1`. -/
theorem ae_mdpStepPMF_aoi (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    (st : MdpState N M G) :
    ∀ᵐ st' ∂(mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st).toMeasure,
      ∀ n : Fin N, st'.aoi n = 1 ∨ st'.aoi n = st.aoi n + 1 := by
  let p := mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st
  have hsupp : ∀ᵐ st' ∂p.toMeasure, st' ∈ p.support := by
    rw [Filter.eventually_iff, mem_ae_iff]
    exact (p.toMeasure_apply_eq_zero_iff (s := {x | x ∈ p.support}ᶜ)
      (Set.Countable.measurableSet (Set.to_countable _))).mpr disjoint_compl_right
  filter_upwards [hsupp] with st' hmem
  change st' ∈ (mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st).support at hmem
  rw [mdpStepPMF_def, PMF.mem_support_bind_iff] at hmem; obtain ⟨g', _, hmem'⟩ := hmem
  rw [PMF.mem_support_map_iff] at hmem'; obtain ⟨succ, _, rfl⟩ := hmem'
  intro n; cases h : succ n <;> simp [h]
/-- Markov transition kernel of the remote estimation MDP under policy `π`. -/
def mdpKernel (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc) :
    Kernel (MdpState N M G) (MdpState N M G) := Kernel.ofFunOfCountable
  (fun st ↦ (mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st).toMeasure)
theorem mdpKernel_def (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc) :
    mdpKernel gain coeff σSq b l Mmat hM_nn hM_row sc π = Kernel.ofFunOfCountable
      (fun st ↦ (mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st).toMeasure) := by rfl
@[simp] theorem mdpKernel_apply (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    (st : MdpState N M G) : mdpKernel gain coeff σSq b l Mmat hM_nn hM_row sc π st =
      (mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π st).toMeasure := by rfl
instance instIsMarkovKernelMdpKernel (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc) :
    IsMarkovKernel (mdpKernel gain coeff σSq b l Mmat hM_nn hM_row sc π) :=
  ⟨fun _ ↦ by rw [mdpKernel_apply]; infer_instance⟩
/-- Ionescu–Tulcea path law of the MDP started from initial law `ν₀` under policy `π`. -/
def mdpPathLaw (ν₀ : Measure (MdpState N M G)) (sc : AccessScheme)
    (π : StationaryPolicy N M G Pmax sc) : Measure (ℕ → MdpState N M G) :=
  TauCeti.Probability.markovChainLaw ν₀ (mdpKernel gain coeff σSq b l Mmat hM_nn hM_row sc π)
theorem mdpPathLaw_def (ν₀ : Measure (MdpState N M G)) (sc : AccessScheme)
    (π : StationaryPolicy N M G Pmax sc) : mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π =
      TauCeti.Probability.markovChainLaw ν₀
        (mdpKernel gain coeff σSq b l Mmat hM_nn hM_row sc π) := by rfl
instance instIsProbabilityMeasureMdpPathLaw (ν₀ : Measure (MdpState N M G))
    [IsProbabilityMeasure ν₀] (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc) :
    IsProbabilityMeasure (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  rw [mdpPathLaw_def]; infer_instance
instance instIsFiniteMeasureMdpPathLaw (ν₀ : Measure (MdpState N M G)) [IsFiniteMeasure ν₀]
    (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc) :
    IsFiniteMeasure (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  rw [mdpPathLaw_def]; infer_instance
instance instSFiniteMdpPathLaw (ν₀ : Measure (MdpState N M G)) [SFinite ν₀]
    (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc) :
    SFinite (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  rw [mdpPathLaw_def]; infer_instance
end MdpChainDefs
end MdpStateAndLaw

/-! ### 3. Cost function and Definition 1 (mean-square stability) -/
section CostAndStability
section StageCost
variable {N M : ℕ} {G : Type*} {lx : Fin N → Type*} [∀ n, Fintype (lx n)]
  [∀ n, DecidableEq (lx n)] (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ)
/-- Total remote estimation MSE cost $\sum_{n=1}^N J_n(t)$ at state `st`. -/
def totalPlantCost (st : MdpState N M G) : ℝ :=
  ∑ n : Fin N, plantCost (A n) (W n) (Pbar n) (st.aoi n)
theorem totalPlantCost_def : totalPlantCost (M := M) (G := G) A W Pbar =
    fun st ↦ ∑ n : Fin N, plantCost (A n) (W n) (Pbar n) (st.aoi n) := by rfl
@[simp] theorem totalPlantCost_apply (st : MdpState N M G) :
    totalPlantCost A W Pbar st = ∑ n : Fin N, plantCost (A n) (W n) (Pbar n) (st.aoi n) := by rfl
/-- MDP stage reward $r(t) = -J(t) = -\sum_{n=1}^N J_n(t)$. -/
def mdpReward (st : MdpState N M G) : ℝ := -totalPlantCost A W Pbar st
theorem mdpReward_def :
    mdpReward (M := M) (G := G) A W Pbar = fun st ↦ -totalPlantCost A W Pbar st := by rfl
@[simp] theorem mdpReward_apply (st : MdpState N M G) :
    mdpReward A W Pbar st = -totalPlantCost A W Pbar st := by rfl
/-- `totalPlantCost` is nonnegative when all steady-state and noise covariances are PSD. -/
theorem totalPlantCost_nonneg {W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ}
    (hP : ∀ n, (Pbar n).PosSemidef) (hW : ∀ n, (W n).PosSemidef) (st : MdpState N M G) :
    0 ≤ totalPlantCost A W Pbar st :=
  Finset.sum_nonneg fun n _ ↦ plantCost_nonneg (A n) (hP n) (hW n) (st.aoi n)
end StageCost

section ExpectedCost
variable {N M : ℕ} {Pmax : ℝ} {G : Type*} [Fintype G]
  {lx : Fin N → Type*} [∀ n, Fintype (lx n)] [∀ n, DecidableEq (lx n)]
  (gain : G → ℝ) (coeff : G → ℂ) (σSq b l : ℝ)
  (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
  (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ)
  (ν₀ : Measure (MdpState N M G)) (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
/-- Expected total estimation MSE cost $\mathbb{E}[\sum_{n=1}^N J_n(t)]$ at time `t`. -/
def expectedTotalCost (t : ℕ) : ℝ :=
  ∫ ω, totalPlantCost A W Pbar (ω t) ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π)
theorem expectedTotalCost_def : expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar
    ν₀ sc π = fun t ↦ ∫ ω, totalPlantCost A W Pbar (ω t)
      ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by rfl
@[simp] theorem expectedTotalCost_apply (t : ℕ) : expectedTotalCost gain coeff σSq b l Mmat hM_nn
    hM_row A W Pbar ν₀ sc π t = ∫ ω, totalPlantCost A W Pbar (ω t)
      ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by rfl
/-- `expectedTotalCost` is nonnegative when all steady-state and noise covariances are PSD. -/
theorem expectedTotalCost_nonneg (hP : ∀ n, (Pbar n).PosSemidef) (hW : ∀ n, (W n).PosSemidef)
    (t : ℕ) : 0 ≤ expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t := by
  rw [expectedTotalCost_apply]; exact integral_nonneg fun ω ↦ totalPlantCost_nonneg A hP hW (ω t)
/-- Average mean-square stability: `limsup` of time-averaged expected total MSE cost is finite. -/
def IsMeanSquareStable : Prop :=
  Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
    expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t)) Filter.atTop < ⊤
theorem isMeanSquareStable_def : IsMeanSquareStable gain coeff σSq b l Mmat hM_nn hM_row A W Pbar
    ν₀ sc π ↔ Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t))
      Filter.atTop < ⊤ := Iff.rfl
private lemma limsup_ofReal_lt_top_iff {a : ℕ → ℝ} (ha : ∀ t, 0 ≤ a t) :
    Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (a T)) Filter.atTop < ⊤ ↔
      ∃ B : ℝ, ∀ T : ℕ, 0 < T → a T ≤ B := by
  refine ⟨fun hlim ↦ ?_, fun ⟨B, hB⟩ ↦ (Filter.limsup_le_of_le (by isBoundedDefault)
    (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ENNReal.ofReal_le_ofReal (hB T hT)⟩)).trans_lt
      ENNReal.ofReal_lt_top⟩
  let c := Filter.limsup (fun T : ℕ ↦ ENNReal.ofReal (a T)) Filter.atTop + 1
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp (by
    by_contra h; exact (ENNReal.lt_add_right hlim.ne one_ne_zero).not_ge
      (Filter.le_limsup_of_frequently_le ((Filter.not_eventually.mp h).mono fun _ u ↦
        (not_le.mp u).le)) : ∀ᶠ T in Filter.atTop, ENNReal.ofReal (a T) ≤ c)
  refine ⟨c.toReal + ∑ t ∈ Finset.range T₀, a t, fun T _ ↦ ?_⟩
  by_cases hle : T₀ ≤ T
  · have := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_lt_top.mpr
      ⟨hlim, ENNReal.one_lt_top⟩).ne).mp (hT₀ T hle)
    linarith [Finset.sum_nonneg (s := Finset.range T₀) fun t _ ↦ ha t]
  · linarith [Finset.single_le_sum (fun t _ ↦ ha t) (Finset.mem_range.mpr (Nat.lt_of_not_ge hle)),
      ENNReal.toReal_nonneg (a := c)]
/-- Average mean-square stability is equivalent to uniform boundedness of finite-horizon
Cesàro averages when stage costs are nonnegative. -/
theorem isMeanSquareStable_iff_exists_bound
    (hnn : ∀ t, 0 ≤ expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t) :
    IsMeanSquareStable gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π ↔
      ∃ B : ℝ, ∀ T : ℕ, 0 < T → (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t ≤ B := by
  rw [isMeanSquareStable_def]; exact limsup_ofReal_lt_top_iff fun T ↦
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (Finset.sum_nonneg fun t _ ↦ hnn t)
/-- Infinite-horizon `β`-discounted expected total estimation MSE objective in `ENNReal`, avoiding
divergent-series truncation defaults. -/
def discountedExpectedCost (β : ℝ) : ENNReal :=
  ∑' t : ℕ, ENNReal.ofReal (β ^ t *
    expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t)
/-- Definitional unfolding of `discountedExpectedCost`. -/
theorem discountedExpectedCost_def (β : ℝ) :
    discountedExpectedCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π β =
      ∑' t : ℕ, ENNReal.ofReal (β ^ t *
        expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t) := by rfl
/-- If expected stage cost is uniformly bounded by `B` and `0 ≤ β < 1`, then the infinite-horizon
`β`-discounted expected MSE objective is finite (at most `B / (1 - β)`). -/
theorem discountedExpectedCost_le_of_bound {β B : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (hB : 0 ≤ B)
    (hle : ∀ t : ℕ,
      expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t ≤ B) :
    discountedExpectedCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π β ≤
      ENNReal.ofReal (B / (1 - β)) := by
  rw [discountedExpectedCost_def]
  calc ∑' t : ℕ, ENNReal.ofReal (β ^ t *
          expectedTotalCost gain coeff σSq b l Mmat hM_nn hM_row A W Pbar ν₀ sc π t)
      ≤ ∑' t : ℕ, ENNReal.ofReal B * (ENNReal.ofReal β) ^ t := by
        refine tsum_le_tsum fun t ↦ ?_
        rw [← ENNReal.ofReal_pow hβ₀, ← ENNReal.ofReal_mul hB, mul_comm B (β ^ t)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hle t) (pow_nonneg hβ₀ t))
    _ = ENNReal.ofReal B * (1 - ENNReal.ofReal β)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (B / (1 - β)) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hB, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub 1 hβ₀, ENNReal.ofReal_inv_of_pos (sub_pos.mpr hβ₁)]
end ExpectedCost
end CostAndStability

/-! ### 4. Finite-horizon integrability, prefix marginalization, and Markov bounds -/
section MarkovEngine
private lemma prefix_norm_le_of_aoi_le {N M : ℕ} {G : Type*} [Finite G] (t K : ℕ)
    (F : (Fin (t + 1) → MdpState N M G) → ℝ) : ∃ C : ℝ, ∀ w : Fin (t + 1) → MdpState N M G,
      (∀ i n, ((w i).aoi n).val ≤ K) → ‖F w‖ ≤ C := by
  let _ := Fintype.ofFinite G
  let clamp (w : Fin (t + 1) → MdpState N M G) (i : Fin (t + 1)) := ((w i).channel,
    fun n ↦ (⟨min ((w i).aoi n).val K, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (K + 1)))
  let unclamp (b : Fin (t + 1) → ChannelMatrixState N M G × (Fin N → Fin (K + 1)))
      (i : Fin (t + 1)) : MdpState N M G :=
    ⟨(b i).1, fun n ↦ ⟨max ((b i).2 n).val 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _)⟩⟩
  refine ⟨∑ b, ‖F (unclamp b)‖, fun w hw ↦ ?_⟩
  rw [← show unclamp (clamp w) = w by
    ext i n
    · rfl
    · apply PNat.eq; change max (min ((w i).aoi n).val K) 1 = ((w i).aoi n).val
      have := hw i n; have := ((w i).aoi n).pos; omega]
  exact Finset.single_le_sum (f := fun b ↦ ‖F (unclamp b)‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (clamp w))

section PrefixAndMarginal
variable {N M : ℕ} {Pmax : ℝ} {G : Type*} [Fintype G]
  (gain : G → ℝ) (coeff : G → ℂ) (σSq b l : ℝ)
  (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
  (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
  (ν₀ : Measure (MdpState N M G)) (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
/-- Along almost every trajectory, each step resets AoI to `1` or increments it by `1`. -/
theorem ae_aoi_step_or [SFinite ν₀] (r : ℕ) :
    ∀ᵐ ω ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π),
      ∀ n : Fin N, (ω (r + 1)).aoi n = 1 ∨ (ω (r + 1)).aoi n = (ω r).aoi n + 1 := by
  have hQ : MeasurableSet {p : MdpState N M G × MdpState N M G |
      ∀ n, p.2.aoi n = 1 ∨ p.2.aoi n = p.1.aoi n + 1} :=
    Set.Countable.measurableSet (Set.to_countable _)
  let φ : (ℕ → MdpState N M G) → MdpState N M G × MdpState N M G := fun ω ↦ (ω r, ω (r + 1))
  have hφ : Measurable φ := (measurable_pi_apply r).prodMk (measurable_pi_apply (r + 1))
  rw [mdpPathLaw_def]; refine (ae_map_iff hφ.aemeasurable hQ).mp ?_
  rw [TauCeti.Probability.markovChainLaw_map_pair_succ]
  exact Measure.ae_compProd_of_ae_ae hQ <| Filter.Eventually.of_forall fun st ↦ by
    rw [mdpKernel_apply]; exact ae_mdpStepPMF_aoi gain coeff σSq b l Mmat hM_nn hM_row sc π st
/-- If initial AoI is a.e. bounded by `K₀`, then a.e. at time `t`, AoI is bounded by
`K₀.val + t`. -/
theorem ae_aoi_le_add_of_ae_le [SFinite ν₀] {K₀ : ℕ+}
    (hinit : ∀ᵐ st ∂ν₀, ∀ n : Fin N, st.aoi n ≤ K₀) (t : ℕ) :
    ∀ᵐ ω ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π),
      ∀ n : Fin N, ((ω t).aoi n).val ≤ K₀.val + t := by
  induction t with
  | zero =>
    have hlaw : HasLaw (fun ω : ℕ → MdpState N M G ↦ ω 0) ν₀
        (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) :=
      ⟨(measurable_pi_apply 0).aemeasurable, by
        rw [mdpPathLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero]⟩
    filter_upwards [(hlaw.ae_iff (measurable_of_countable _)).mpr hinit] with ω hω n
    exact show ((ω 0).aoi n).val ≤ K₀.val + 0 from hω n
  | succ t ih =>
    filter_upwards [ih, ae_aoi_step_or gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π t]
      with ω hω_t hω_s n
    rcases hω_s n with h1 | hinc
    · rw [h1, PNat.val_ofNat]; have := K₀.pos; omega
    · have := hω_t n; rw [hinc]; change ((ω t).aoi n).val + 1 ≤ _; omega
/-- Every real function of a finite prefix `(ω 0, ..., ω t)` is integrable when `ν₀` is a
probability measure with a.e. bounded initial AoI. -/
theorem integrable_prefix_of_ae_aoi_le [IsProbabilityMeasure ν₀] {K₀ : ℕ+}
    (hinit : ∀ᵐ st ∂ν₀, ∀ n : Fin N, st.aoi n ≤ K₀) (t : ℕ)
    (F : (Fin (t + 1) → MdpState N M G) → ℝ) : Integrable (fun ω ↦ F (fun i ↦ ω i.1))
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  obtain ⟨C, hC⟩ := prefix_norm_le_of_aoi_le t (K₀.val + t) F
  have hfin : ∀ i : Fin (t + 1), ∀ᵐ ω ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π),
      ∀ n : Fin N, ((ω i.1).aoi n).val ≤ K₀.val + t := fun i ↦
    (ae_aoi_le_add_of_ae_le gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π hinit i.1).mono
      fun ω hω n ↦ (hω n).trans (Nat.add_le_add_left (Nat.le_of_lt_succ i.isLt) _)
  exact Integrable.of_bound ((measurable_of_countable F).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)).aestronglyMeasurable C
    ((Filter.eventually_all.mpr hfin).mono fun ω hω ↦ hC (fun i ↦ ω i.1) hω)
/-- Under a probability initial law with a.e. bounded initial AoI, `totalPlantCost A W Pbar (ω t)`
is integrable at every time `t`. -/
theorem integrable_totalPlantCost {lx : Fin N → Type*} [∀ n, Fintype (lx n)]
    [∀ n, DecidableEq (lx n)] (A W Pbar : ∀ n : Fin N, Matrix (lx n) (lx n) ℝ)
    [IsProbabilityMeasure ν₀] {K₀ : ℕ+} (hinit : ∀ᵐ st ∂ν₀, ∀ n : Fin N, st.aoi n ≤ K₀)
    (t : ℕ) : Integrable (fun ω ↦ totalPlantCost A W Pbar (ω t))
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) :=
  integrable_prefix_of_ae_aoi_le gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π hinit t
    (fun w ↦ totalPlantCost A W Pbar (w (Fin.last t)))
/-- One-step Markov conditional expectation over `(ω 0, ..., ω t, ω (t + 1))`. -/
theorem integral_prefix_succ_eq [SFinite ν₀] (t : ℕ)
    (F : (Fin (t + 1) → MdpState N M G) → MdpState N M G → ℝ)
    (hInt : Integrable (fun ω ↦ F (fun i ↦ ω i.1) (ω (t + 1)))
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π)) :
    ∫ ω, F (fun i ↦ ω i.1) (ω (t + 1))
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) =
      ∫ ω, (∑ g' : Fin N → Fin M → G, ∑ succ : Fin N → Bool,
          (∏ n : Fin N, Mmat n ((ω t).channel n) (g' n)) * (∏ n : Fin N,
            if succ n then 1 - schemeFailProb gain coeff σSq b l (ω t).channel sc (π (ω t)) n
            else schemeFailProb gain coeff σSq b l (ω t).channel sc (π (ω t)) n) *
          F (fun i ↦ ω i.1) ⟨g', fun n ↦ if succ n then 1 else (ω t).aoi n + 1⟩)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  let P := mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π
  let κ := mdpKernel gain coeff σSq b l Mmat hM_nn hM_row sc π
  let pre : (ℕ → MdpState N M G) → (Fin (t + 1) → MdpState N M G) := fun ω i ↦ ω i.1
  let φ := fun ω : ℕ → MdpState N M G ↦ (pre ω, ω (t + 1))
  have hpre : Measurable pre := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  have hφ : Measurable φ := hpre.prodMk (measurable_pi_apply (t + 1))
  have hcomp : P.map φ = (P.map pre) ⊗ₘ κ.comap (fun w : Fin (t + 1) → MdpState N M G ↦
      w (Fin.last t)) (measurable_pi_apply (Fin.last t)) := by
    simpa [P, κ, φ, pre, mdpPathLaw_def] using
      TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd ν₀ κ t
  have h1 : ∫ ω, F (pre ω) (ω (t + 1)) ∂P = ∫ p, F p.1 p.2 ∂(P.map φ) :=
    (integral_map hφ.aemeasurable (measurable_of_countable F.uncurry).aestronglyMeasurable).symm
  rw [h1, hcomp, Measure.integral_compProd (hcomp ▸ (integrable_map_measure
    (measurable_of_countable F.uncurry).aestronglyMeasurable hφ.aemeasurable).mpr hInt)]
  change ∫ w, (∫ st', F w st' ∂(κ (w (Fin.last t)))) ∂(P.map pre) = _
  rw [integral_map hpre.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [κ]; rw [mdpKernel_apply]
    exact integral_mdpStepPMF gain coeff σSq b l Mmat hM_nn hM_row sc π (ω t) (F (pre ω)))
end PrefixAndMarginal

private abbrev blkCond {N M : ℕ} {G : Type*} (s m : ℕ) (n₀ : Fin N)
    (cond : MdpState N M G → Prop) (w : Fin (s + m + 1) → MdpState N M G) : Prop :=
  ∀ r : Fin m, cond (w ⟨s + r.1, by omega⟩) ∧
    (w ⟨s + r.1 + 1, by omega⟩).aoi n₀ = (w ⟨s + r.1, by omega⟩).aoi n₀ + 1
private lemma blkCond_iff {N M : ℕ} {G : Type*} (s m : ℕ) (n₀ : Fin N)
    (cond : MdpState N M G → Prop) (ω : ℕ → MdpState N M G) : blkCond s m n₀ cond (fun i ↦ ω i.1) ↔
      ∀ r < m, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1 :=
  ⟨fun h r hr ↦ h ⟨r, hr⟩, fun h r ↦ h r.1 r.2⟩
private lemma ite_iff_congr {P R : Prop} [Decidable P] [Decidable R] (h : P ↔ R) (a b : ℝ) :
    (if P then a else b) = if R then a else b := ite_congr (propext h) (fun _ ↦ rfl) (fun _ ↦ rfl)

section PrivateIntegrableHelpers
variable {N M : ℕ} {G : Type*} [Finite G] {P : Measure (ℕ → MdpState N M G)}
private lemma integrable_prefix_mul {s t : ℕ} (H_pre : (Fin (s + 1) → MdpState N M G) → ℝ)
    (hH_int : Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1)) P)
    (K : (Fin (t + 1) → MdpState N M G) → ℝ) (C : ℝ) (hK : ∀ w, ‖K w‖ ≤ C) :
    Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1) * K (fun i ↦ ω i.1)) P :=
  (hH_int.norm.const_mul C).mono' (hH_int.aestronglyMeasurable.mul ((measurable_of_countable K).comp
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [norm_mul, mul_comm C]; exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _))
private lemma integrable_blk (s m : ℕ) (n₀ : Fin N) (H_pre : (Fin (s + 1) → MdpState N M G) → ℝ)
    (hH_int : Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1)) P) (cond : MdpState N M G → Prop)
    [DecidablePred cond] (f : MdpState N M G → ℝ) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ st, ‖f st‖ ≤ C) :
    Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1) * (if ∀ r < m, cond (ω (s + r)) ∧
      (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1 then f (ω (s + m)) else 0)) P := by
  let K : (Fin (s + m + 1) → MdpState N M G) → ℝ :=
    fun w ↦ if blkCond s m n₀ cond w then f (w (Fin.last (s + m))) else 0
  exact (integrable_prefix_mul H_pre hH_int K C fun w ↦ by
    dsimp only [K]; split_ifs <;> [exact hf _; rwa [norm_zero]]).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [K]; congr 1; exact ite_iff_congr (blkCond_iff s m n₀ cond ω) _ _)
private lemma integrable_blk_eval (s m : ℕ) (n₀ : Fin N)
    (H_pre : (Fin (s + 1) → MdpState N M G) → ℝ)
    (hH_int : Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1)) P) (cond : MdpState N M G → Prop)
    [DecidablePred cond] (h' : (Fin M → G) → ℝ) :
    Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1) * (if ∀ r < m, cond (ω (s + r)) ∧
      (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1 then h' ((ω (s + m)).channel n₀)
      else 0)) P := by
  let _ := Fintype.ofFinite G
  exact integrable_blk s m n₀ H_pre hH_int cond (fun st ↦ h' (st.channel n₀)) (∑ u, ‖h' u‖)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    fun _ ↦ Finset.single_le_sum (fun u _ ↦ norm_nonneg (h' u)) (Finset.mem_univ _)
end PrivateIntegrableHelpers

private lemma sum_pi_prod_mul_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] (w : ∀ i, α i → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (i₀ : ι) (φ : α i₀ → ℝ) :
    ∑ x : (∀ i, α i), (∏ i, w i (x i)) * φ (x i₀) = ∑ a : α i₀, w i₀ a * φ a := by
  refine (Fintype.sum_equiv (Equiv.piSplitAt i₀ α) _
    (fun p ↦ (w i₀ p.1 * ∏ j : {j // j ≠ i₀}, w j.1 (p.2 j)) * φ p.1) fun x ↦ ?_).trans ?_
  · have hp : ∏ i : ι, w i (x i) = w i₀ (x i₀) * ∏ j : {j // j ≠ i₀}, w j.1 (x j.1) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ w i (x i)) (Finset.mem_univ i₀),
        ← Finset.prod_subtype (Finset.univ.erase i₀) (fun _ ↦ by simp) (fun i ↦ w i (x i))]
    rw [hp]; rfl
  · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hr : ∑ y : (∀ j : {j // j ≠ i₀}, α j.1), ∏ j, w j.1 (y j) = 1 := by
      rw [← Fintype.prod_sum fun (j : {j // j ≠ i₀}) (u : α j.1) ↦ w j.1 u]
      exact Finset.prod_eq_one fun j _ ↦ hw j.1
    rw [← mul_one (w i₀ a * φ a), ← hr, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma sum_step_marginal_single {N M : ℕ} {G : Type*} [Fintype G]
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
    (g : Fin N → Fin M → G) (ε : Fin N → ℝ) (n₀ : Fin N) (h : (Fin M → G) → Bool → ℝ) :
    ∑ g' : Fin N → Fin M → G, ∑ succ : Fin N → Bool, (∏ n : Fin N, Mmat n (g n) (g' n)) *
        (∏ n : Fin N, if succ n then 1 - ε n else ε n) * h (g' n₀) (succ n₀) =
      ∑ u : Fin M → G, Mmat n₀ (g n₀) u * ((1 - ε n₀) * h u true + ε n₀ * h u false) := by
  have hinner (g' : Fin N → Fin M → G) : ∑ succ : Fin N → Bool, (∏ n, Mmat n (g n) (g' n)) *
      (∏ n, if succ n then 1 - ε n else ε n) * h (g' n₀) (succ n₀) = (∏ n, Mmat n (g n) (g' n)) *
        ((1 - ε n₀) * h (g' n₀) true + ε n₀ * h (g' n₀) false) := by
    simp_rw [mul_assoc]; rw [← Finset.mul_sum, sum_pi_prod_mul_eval
      (fun (n : Fin N) (b : Bool) ↦ if b then 1 - ε n else ε n)
      (fun n ↦ by rw [Fintype.sum_bool]; simp) n₀ (h (g' n₀)), Fintype.sum_bool]; simp
  simp_rw [hinner]; exact sum_pi_prod_mul_eval (fun n u ↦ Mmat n (g n) u)
    (fun n ↦ hM_row n (g n)) n₀ (fun u ↦ (1 - ε n₀) * h u true + ε n₀ * h u false)
/-- One-step marginal expectation over sensor `n₀`'s channel and AoI at time `t + 1`. -/
theorem integral_succ_single_sensor {N M : ℕ} {Pmax : ℝ} {G : Type*} [Fintype G]
    (gain : G → ℝ) (coeff : G → ℂ) (σSq b l : ℝ)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
    (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (ν₀ : Measure (MdpState N M G)) [SFinite ν₀]
    (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc) (t : ℕ) (n₀ : Fin N)
    (F : (Fin M → G) → ℕ+ → ℝ)
    (hInt : Integrable (fun ω ↦ F ((ω (t + 1)).channel n₀) ((ω (t + 1)).aoi n₀))
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π)) :
    ∫ ω, F ((ω (t + 1)).channel n₀) ((ω (t + 1)).aoi n₀)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) =
      ∫ ω, ∑ u : Fin M → G, Mmat n₀ ((ω t).channel n₀) u *
          ((1 - schemeFailProb gain coeff σSq b l (ω t).channel sc (π (ω t)) n₀) * F u 1 +
            schemeFailProb gain coeff σSq b l (ω t).channel sc (π (ω t)) n₀ *
              F u ((ω t).aoi n₀ + 1))
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  refine (integral_prefix_succ_eq gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π t
    (fun _ st' ↦ F (st'.channel n₀) (st'.aoi n₀)) hInt).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
  simpa using sum_step_marginal_single Mmat hM_row (ω t).channel
    (schemeFailProb gain coeff σSq b l (ω t).channel sc (π (ω t))) n₀
    fun u b' ↦ F u (if b' then 1 else (ω t).aoi n₀ + 1)
private lemma integrable_blk_stepSum {N M : ℕ} {Pmax : ℝ} {G : Type*} [Fintype G]
    (gain : G → ℝ) (coeff : G → ℂ) (σSq b l : ℝ)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
    (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (sc : AccessScheme)
    (π : StationaryPolicy N M G Pmax sc) {P : Measure (ℕ → MdpState N M G)} (s m : ℕ)
    (n₀ : Fin N) (H_pre : (Fin (s + 1) → MdpState N M G) → ℝ)
    (hH_int : Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1)) P) (cond : MdpState N M G → Prop)
    [DecidablePred cond] (h : (Fin M → G) → ℝ) (hh : ∀ u, 0 ≤ h u) :
    Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1) *
      (if ∀ r < m, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1 then
        (if cond (ω (s + m)) then schemeFailProb gain coeff σSq b l (ω (s + m)).channel sc
          (π (ω (s + m))) n₀ * ∑ u : Fin M → G, Mmat n₀ ((ω (s + m)).channel n₀) u * h u else 0)
      else 0)) P :=
  integrable_blk s m n₀ H_pre hH_int cond (fun st ↦ if cond st then schemeFailProb gain coeff
      σSq b l st.channel sc (π st) n₀ * ∑ u : Fin M → G, Mmat n₀ (st.channel n₀) u * h u else 0)
    (∑ u, h u) (Finset.sum_nonneg fun u _ ↦ hh u) fun st ↦ by
      split_ifs
      · have hs : 0 ≤ ∑ u, Mmat n₀ (st.channel n₀) u * h u :=
          Finset.sum_nonneg fun u _ ↦ mul_nonneg (hM_nn n₀ _ u) (hh u)
        rw [Real.norm_of_nonneg (mul_nonneg (schemeFailProb_nonneg ..) hs)]
        refine (mul_le_of_le_one_left hs (schemeFailProb_le_one ..)).trans
          (Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_left (hh u) ?_)
        exact (Finset.single_le_sum (fun j _ ↦ hM_nn n₀ _ j) (Finset.mem_univ u)).trans
          (hM_row n₀ _).le
      · rw [norm_zero]; exact Finset.sum_nonneg fun u _ ↦ hh u

section PrivateMarkovHelpers
variable {N M : ℕ} {Pmax : ℝ} {G : Type*} [Fintype G]
  {gain : G → ℝ} {coeff : G → ℂ} {σSq b l : ℝ}
  {Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ}
  {hM_nn : ∀ n i j, 0 ≤ Mmat n i j} {hM_row : ∀ n i, ∑ j, Mmat n i j = 1}
  {ν₀ : Measure (MdpState N M G)} {sc : AccessScheme} {π : StationaryPolicy N M G Pmax sc}
private lemma integral_prefix_succ_fail_single [SFinite ν₀] (t : ℕ) (n₀ : Fin N)
    (W_pre : (Fin (t + 1) → MdpState N M G) → ℝ)
    (hW_int : Integrable (fun ω ↦ W_pre (fun i ↦ ω i.1))
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π)) (h : (Fin M → G) → ℝ) :
    ∫ ω, W_pre (fun i ↦ ω i.1) *
        (if (ω (t + 1)).aoi n₀ = (ω t).aoi n₀ + 1 then h ((ω (t + 1)).channel n₀) else 0)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) =
      ∫ ω, W_pre (fun i ↦ ω i.1) *
        (schemeFailProb gain coeff σSq b l (ω t).channel sc (π (ω t)) n₀ *
          ∑ u : Fin M → G, Mmat n₀ ((ω t).channel n₀) u * h u)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  let F : (Fin (t + 1) → MdpState N M G) → MdpState N M G → ℝ := fun w st' ↦
    W_pre w * (if st'.aoi n₀ = (w (Fin.last t)).aoi n₀ + 1 then h (st'.channel n₀) else 0)
  refine (integral_prefix_succ_eq gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π t F
    (integrable_prefix_mul W_pre hW_int (fun (w : Fin (t + 2) → MdpState N M G) ↦
      if (w (Fin.last (t + 1))).aoi n₀ = (w ⟨t, by omega⟩).aoi n₀ + 1
      then h ((w (Fin.last (t + 1))).channel n₀) else 0) (∑ u, ‖h u‖) fun w ↦ by
        split_ifs; · exact Finset.single_le_sum (fun u _ ↦ norm_nonneg (h u)) (Finset.mem_univ _)
        · simpa only [norm_zero] using Finset.sum_nonneg fun u _ ↦ norm_nonneg (h u))).trans
    (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
  let ε := schemeFailProb gain coeff σSq b l (ω t).channel sc (π (ω t))
  have hne (k : ℕ+) : (1 : ℕ+) ≠ k + 1 := fun h₀ ↦ by
    have := k.pos; have : (1 : ℕ) = k.val + 1 := congrArg PNat.val h₀; omega
  have hterm (g' : Fin N → Fin M → G) (succ : Fin N → Bool) :
      (∏ n, Mmat n ((ω t).channel n) (g' n)) * (∏ n, if succ n then 1 - ε n else ε n) *
        F (fun i ↦ ω i.1) ⟨g', fun n ↦ if succ n then 1 else (ω t).aoi n + 1⟩ =
      W_pre (fun i ↦ ω i.1) * ((∏ n, Mmat n ((ω t).channel n) (g' n)) *
        (∏ n, if succ n then 1 - ε n else ε n) * (if succ n₀ = false then h (g' n₀) else 0)) := by
    dsimp only [F]; simp only [Fin.val_last]
    by_cases hsn : succ n₀ = true <;> simp [hne, hsn]; ring
  dsimp only
  rw [Finset.sum_congr rfl fun g' _ ↦ Finset.sum_congr rfl fun succ _ ↦ hterm g' succ]
  simp_rw [← Finset.mul_sum]; congr 1
  rw [sum_step_marginal_single Mmat hM_row (ω t).channel ε n₀
    (fun u b ↦ if b = false then h u else 0)]
  simp only [Bool.true_eq_false, ↓reduceIte, mul_zero, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by ring
private lemma integral_prefix_block_step_eq [SFinite ν₀] (s m : ℕ) (n₀ : Fin N)
    (H_pre : (Fin (s + 1) → MdpState N M G) → ℝ)
    (hH_int : Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1))
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π))
    (cond : MdpState N M G → Prop) [DecidablePred cond] (h : (Fin M → G) → ℝ) :
    ∫ ω, H_pre (fun i ↦ ω i.1) *
        (if ∀ r < m + 1, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1
          then h ((ω (s + (m + 1))).channel n₀) else 0)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) =
      ∫ ω, H_pre (fun i ↦ ω i.1) *
        (if ∀ r < m, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1 then
          (if cond (ω (s + m)) then schemeFailProb gain coeff σSq b l (ω (s + m)).channel sc
            (π (ω (s + m))) n₀ * ∑ u : Fin M → G, Mmat n₀ ((ω (s + m)).channel n₀) u * h u else 0)
        else 0) ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  let K : (Fin (s + m + 1) → MdpState N M G) → ℝ :=
    fun w ↦ if blkCond s m n₀ cond w ∧ cond (w (Fin.last (s + m))) then 1 else 0
  let W_pre : (Fin (s + m + 1) → MdpState N M G) → ℝ :=
    fun w ↦ H_pre (fun i ↦ w (Fin.castLE (by omega) i)) * K w
  have hW_eq (ω : ℕ → MdpState N M G) : W_pre (fun i ↦ ω i.1) = H_pre (fun i ↦ ω i.1) *
      (if (∀ r < m, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1) ∧
          cond (ω (s + m)) then 1 else 0) := by
    dsimp only [W_pre, K]; congr 1; exact ite_iff_congr (and_congr_left fun _ ↦ blkCond_iff ..) _ _
  refine (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans
    ((integral_prefix_succ_fail_single (s + m) n₀ W_pre
      (integrable_prefix_mul H_pre hH_int K 1 fun w ↦ by dsimp only [K]; split_ifs <;> simp)
      h).trans (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)))
  · rw [hW_eq ω, mul_assoc]
    simp_rw [← Nat.add_assoc]
    have hiff : (∀ r < m + 1, cond (ω (s + r)) ∧
        (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1) ↔
        ((∀ r < m, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1) ∧
          cond (ω (s + m))) ∧ (ω (s + m + 1)).aoi n₀ = (ω (s + m)).aoi n₀ + 1 :=
      ⟨fun hr ↦ ⟨⟨fun r hlt ↦ hr r (Nat.lt_succ_of_lt hlt), (hr m (Nat.lt_succ_self m)).1⟩,
        (hr m (Nat.lt_succ_self m)).2⟩,
       fun ⟨⟨h1, hc⟩, h2⟩ r hr ↦ (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (h1 r) (· ▸ ⟨hc, h2⟩)⟩
    congr 1; rw [ite_iff_congr hiff _ _]
    by_cases h12 : (∀ r < m, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1) ∧
        cond (ω (s + m))
    · by_cases h2 : (ω (s + m + 1)).aoi n₀ = (ω (s + m)).aoi n₀ + 1 <;> simp [h12, h2]
    · simp [h12]
  · dsimp only; rw [hW_eq ω, mul_assoc]; congr 1
    by_cases h1 : ∀ r < m, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1
    · by_cases h2 : cond (ω (s + m))
      · simp [h2]
      · simp [h2]
    · simp [h1]
end PrivateMarkovHelpers

section FailureBounds
variable {N M : ℕ} [NeZero M] {Pmax : ℝ} {G : Type*} [Fintype G] [DecidableEq G]
  (gain : G → ℝ) (coeff : G → ℂ) (σSq b l : ℝ)
  (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ)
  (hM_nn : ∀ n i j, 0 ≤ Mmat n i j) (hM_row : ∀ n i, ∑ j, Mmat n i j = 1)
  (ν₀ : Measure (MdpState N M G)) [SFinite ν₀]
  (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
private lemma weightedChannelMatrix_mulVec_apply (M0 : Matrix (Fin M → G) (Fin M → G) ℝ)
    (h : (Fin M → G) → ℝ) (u : Fin M → G) : (weightedChannelMatrix gain Pmax σSq b l M0 *ᵥ h) u =
      psiEntry gain Pmax σSq b l u * ∑ v : Fin M → G, M0 u v * h v := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [weightedChannelMatrix_apply, mul_assoc]
private lemma weightedChannelMatrix_mulVec_nonneg (M0 : Matrix (Fin M → G) (Fin M → G) ℝ)
    (hM0 : ∀ i j, 0 ≤ M0 i j) {h : (Fin M → G) → ℝ} (hh : ∀ u, 0 ≤ h u) (u : Fin M → G) :
    0 ≤ (weightedChannelMatrix gain Pmax σSq b l M0 *ᵥ h) u := Finset.sum_nonneg fun v _ ↦
  mul_nonneg (weightedChannelMatrix_nonneg gain Pmax σSq b l hM0 u v) (hh v)
/-- Generalized backward Markov lower bound on consecutive failures with prefix weight `H_pre`. -/
theorem integral_prefix_consec_fail_ge (s m : ℕ) (n₀ : Fin N)
    (hfail : ∀ (g : Fin N → Fin M → G) (a : SchemeAction N M Pmax sc),
      psiEntry gain Pmax σSq b l (g n₀) ≤ schemeFailProb gain coeff σSq b l g sc a n₀)
    (H_pre : (Fin (s + 1) → MdpState N M G) → ℝ) (hH_nn : ∀ w, 0 ≤ H_pre w)
    (hH_int : Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1))
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π)) (h : (Fin M → G) → ℝ)
    (hh : ∀ u, 0 ≤ h u) :
    ∫ ω, H_pre (fun i ↦ ω i.1) * ((weightedChannelMatrix gain Pmax σSq b l (Mmat n₀) ^ m) *ᵥ h)
        ((ω s).channel n₀) ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) ≤
      ∫ ω, H_pre (fun i ↦ ω i.1) * (if ∀ r < m, (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1
        then h ((ω (s + m)).channel n₀) else 0)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  let B := weightedChannelMatrix gain Pmax σSq b l (Mmat n₀)
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    let h' : (Fin M → G) → ℝ := B *ᵥ h
    have hh' := weightedChannelMatrix_mulVec_nonneg (Pmax := Pmax) gain σSq b l
      (Mmat n₀) (hM_nn n₀) hh
    have hst := integral_prefix_block_step_eq s m n₀ H_pre hH_int (fun _ ↦ True) h
    simp only [true_and, ↓reduceIte] at hst
    rw [show (B ^ (m + 1)) *ᵥ h = (B ^ m) *ᵥ h' by rw [Matrix.mulVec_mulVec, ← pow_succ], hst]
    refine (ih h' hh').trans ?_
    simpa only [true_and, ↓reduceIte] using integral_mono
      (integrable_blk_eval s m n₀ H_pre hH_int (fun _ ↦ True) h')
      (integrable_blk_stepSum gain coeff σSq b l Mmat hM_nn hM_row sc π s m n₀ H_pre
        hH_int (fun _ ↦ True) h hh) fun ω ↦ mul_le_mul_of_nonneg_left (by
          split_ifs
          · rw [show h' ((ω (s + m)).channel n₀) = _ from
              weightedChannelMatrix_mulVec_apply gain σSq b l (Mmat n₀) h _]
            exact mul_le_mul_of_nonneg_right (hfail _ _)
              (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hM_nn n₀ _ u) (hh u))
          · exact le_rfl) (hH_nn _)
/-- Generalized backward Markov upper bound on `m` consecutive targeted failures with
nonnegative prefix weight `H_pre` and vector `h`. -/
theorem integral_prefix_targeted_fail_mulVec_le (s m : ℕ) (n₀ : Fin N)
    (H_pre : (Fin (s + 1) → MdpState N M G) → ℝ) (hH_nn : ∀ w, 0 ≤ H_pre w)
    (hH_int : Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1))
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π))
    (cond : MdpState N M G → Prop) [DecidablePred cond]
    (hcond : ∀ st, cond st → schemeFailProb gain coeff σSq b l st.channel sc (π st) n₀ ≤
      psiEntry gain Pmax σSq b l (st.channel n₀)) (h : (Fin M → G) → ℝ) (hh : ∀ u, 0 ≤ h u) :
    ∫ ω, H_pre (fun i ↦ ω i.1) *
        (if ∀ r < m, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1
          then h ((ω (s + m)).channel n₀) else 0)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) ≤
      ∫ ω, H_pre (fun i ↦ ω i.1) * ((weightedChannelMatrix gain Pmax σSq b l (Mmat n₀) ^ m) *ᵥ h)
        ((ω s).channel n₀) ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  let B := weightedChannelMatrix gain Pmax σSq b l (Mmat n₀)
  induction m generalizing h with
  | zero => simp
  | succ m ih =>
    let h' : (Fin M → G) → ℝ := B *ᵥ h
    have hh' := weightedChannelMatrix_mulVec_nonneg (Pmax := Pmax) gain σSq b l
      (Mmat n₀) (hM_nn n₀) hh
    rw [show (B ^ (m + 1)) *ᵥ h = (B ^ m) *ᵥ h' by rw [Matrix.mulVec_mulVec, ← pow_succ]]
    refine (integral_prefix_block_step_eq s m n₀ H_pre hH_int cond h).trans_le
      (le_trans (integral_mono (integrable_blk_stepSum gain coeff σSq b l Mmat hM_nn hM_row sc π
        s m n₀ H_pre hH_int cond h hh) (integrable_blk_eval s m n₀ H_pre hH_int cond h')
        fun ω ↦ mul_le_mul_of_nonneg_left (by
          split_ifs with h1 hc
          · rw [show h' ((ω (s + m)).channel n₀) = _ from
              weightedChannelMatrix_mulVec_apply gain σSq b l (Mmat n₀) h _]
            exact mul_le_mul_of_nonneg_right (hcond (ω (s + m)) hc)
              (Finset.sum_nonneg fun u _ ↦ mul_nonneg (hM_nn n₀ _ u) (hh u))
          · exact hh' _
          · exact le_rfl) (hH_nn _)) (ih h' hh'))
/-- Backward Markov upper bound on `m` consecutive targeted failures conditioned on `H_pre`. -/
theorem integral_prefix_targeted_fail_le [Nonempty G] (s m : ℕ) (n₀ : Fin N)
    (H_pre : (Fin (s + 1) → MdpState N M G) → ℝ) (hH_nn : ∀ w, 0 ≤ H_pre w)
    (hH_int : Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1))
      (mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π))
    (cond : MdpState N M G → Prop) [DecidablePred cond]
    (hcond : ∀ st, cond st → schemeFailProb gain coeff σSq b l st.channel sc (π st) n₀ ≤
      psiEntry gain Pmax σSq b l (st.channel n₀)) :
    ∫ ω, H_pre (fun i ↦ ω i.1) *
        (if ∀ r < m, cond (ω (s + r)) ∧ (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1
          then (1 : ℝ) else 0)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) ≤
      (Finset.univ.sup' Finset.univ_nonempty fun g₀ ↦
        ∑ g₁, (weightedChannelMatrix gain Pmax σSq b l (Mmat n₀) ^ m) g₀ g₁) *
      ∫ ω, H_pre (fun i ↦ ω i.1) ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  let P := mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π
  let B := weightedChannelMatrix gain Pmax σSq b l (Mmat n₀)
  let S : ℝ := Finset.univ.sup' Finset.univ_nonempty fun g₀ ↦ ∑ g₁, (B ^ m) g₀ g₁
  have h1 := integral_prefix_targeted_fail_mulVec_le gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π
    s m n₀ H_pre hH_nn hH_int cond hcond (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  have hrow (g₀) : ((B ^ m) *ᵥ (fun _ ↦ 1)) g₀ ≤ S ∧ 0 ≤ ((B ^ m) *ᵥ (fun _ ↦ 1)) g₀ := by
    rw [show ((B ^ m) *ᵥ (fun _ ↦ 1)) g₀ = ∑ g₁, (B ^ m) g₀ g₁ by simp [Matrix.mulVec, dotProduct]]
    exact ⟨Finset.le_sup' (fun u ↦ ∑ g₁, (B ^ m) u g₁) (Finset.mem_univ _), Finset.sum_nonneg
      fun g₁ _ ↦ pow_weightedChannelMatrix_nonneg gain Pmax σSq b l (hM_nn n₀) m g₀ g₁⟩
  have h2_int : Integrable (fun ω ↦ H_pre (fun i ↦ ω i.1) *
      ((B ^ m) *ᵥ (fun _ ↦ 1)) ((ω s).channel n₀)) P :=
    integrable_prefix_mul H_pre hH_int (fun w ↦
      ((B ^ m) *ᵥ (fun _ ↦ 1)) ((w (Fin.last s)).channel n₀)) S fun w ↦ by
        rw [Real.norm_of_nonneg (hrow _).2]; exact (hrow _).1
  exact (h1.trans (integral_mono h2_int (hH_int.const_mul S) fun ω ↦ by
    rw [mul_comm S _]; exact mul_le_mul_of_nonneg_left (hrow _).1 (hH_nn _))).trans_eq
      (integral_const_mul S _)
end FailureBounds
/-- Backward Markov lower bound on `m` consecutive failures starting at time `s`, holding for
every stationary policy across all three multiple-access schemes. -/
theorem integral_consec_fail_ge {N M : ℕ} [NeZero M] {Pmax σSq b l : ℝ} {G : Type*} [Fintype G]
    [DecidableEq G] {gain : G → ℝ} {coeff : G → ℂ} (hb : 0 ≤ b) (hl : 0 < l) (hP : 0 ≤ Pmax)
    (hσ : 0 < σSq) (hcoeff : ∀ u, ‖coeff u‖ ^ 2 = gain u) (hgain : ∀ u, 0 ≤ gain u)
    (Mmat : Fin N → Matrix (Fin M → G) (Fin M → G) ℝ) (hM_nn : ∀ n i j, 0 ≤ Mmat n i j)
    (hM_row : ∀ n i, ∑ j, Mmat n i j = 1) (ν₀ : Measure (MdpState N M G))
    [IsProbabilityMeasure ν₀] (sc : AccessScheme) (π : StationaryPolicy N M G Pmax sc)
    (s m : ℕ) (n₀ : Fin N) (h : (Fin M → G) → ℝ) (hh : ∀ u, 0 ≤ h u) :
    ∫ ω, ((weightedChannelMatrix gain Pmax σSq b l (Mmat n₀) ^ m) *ᵥ h) ((ω s).channel n₀)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) ≤
      ∫ ω, (if ∀ r < m, (ω (s + r + 1)).aoi n₀ = (ω (s + r)).aoi n₀ + 1
        then h ((ω (s + m)).channel n₀) else 0)
        ∂(mdpPathLaw gain coeff σSq b l Mmat hM_nn hM_row ν₀ sc π) := by
  simpa only [one_mul] using integral_prefix_consec_fail_ge gain coeff σSq b l Mmat hM_nn hM_row
    ν₀ sc π s m n₀ (fun g a ↦ psiEntry_le_schemeFailProb hb hl hP hσ hcoeff hgain g sc a n₀)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (integrable_const 1) h hh
end MarkovEngine
end Papers.arxiv_2205_12267
end
end
