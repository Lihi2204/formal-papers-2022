module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
   Xiaohe He, "Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method", arXiv:2211.06135,
   https://arxiv.org/abs/2211.06135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06135.ApproximateBQP
public import Papers.arxiv_2211_06135.PowerFlow

import Mathlib.Tactic.LinearCombination

/-!
# AC Microgrid Optimal Demand Shut-offs: MBNLP and MPCC Formulations

Generator input space, steady-state AC microgrid demand shut-off problem (MBNLP), mathematical
program with complementarity constraints (MPCC) reformulation, and exact feasible-set and global
optimality equivalence from Section 2 and Section 3 of Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
and Xiaohe He, *Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method*
(`arXiv:2211.06135`, `ifacconf.tex`).

## Main declarations

- **Generator input space**:
  - `Papers.«arxiv-2211.06135».GenInput`,
    `Papers.«arxiv-2211.06135».genInputHomeomorph`,
    `Papers.«arxiv-2211.06135».isCompact_genInputBox`,
    `Papers.«arxiv-2211.06135».genInputEquiv`,
    `Papers.«arxiv-2211.06135».card_genInputIndex`.
- **AC microgrid model, bus supply $S_k(u, y)$, and MBNLP**:
  - `Papers.«arxiv-2211.06135».ACMicrogrid`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.HasPositiveRanks`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsLimitedSupply`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.HasNonnegDemands`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.HasValidBounds`.
  - `Papers.«arxiv-2211.06135».ACMicrogrid.netActiveSupply`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.netReactiveSupply`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.netPowerSupply`,
    `Papers.«arxiv-2211.06135».sum_netActiveSupply_eq`,
    `Papers.«arxiv-2211.06135».sum_netReactiveSupply_eq`.
  - `Papers.«arxiv-2211.06135».ACMicrogrid.IsPowerBalance`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.mbnlpObj`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsMBNLPFeasible`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsMBNLPOpt`,
    `Papers.«arxiv-2211.06135».ne_one_of_isMBNLPFeasible_of_isLimitedSupply`.
- **MPCC reformulation and MBNLP–MPCC equivalence**:
  - `Papers.«arxiv-2211.06135».ACMicrogrid.mpccObj`,
    `Papers.«arxiv-2211.06135».PhysConstraintIdx`,
    `Papers.«arxiv-2211.06135».card_physConstraintIdx`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.physConstraintVec`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsMPCCFeasible`,
    `Papers.«arxiv-2211.06135».ACMicrogrid.IsMPCCOpt`.
  - `Papers.«arxiv-2211.06135».physConstraintVec_nonpos_iff`,
    `Papers.«arxiv-2211.06135».isMPCCFeasible_iff_isMBNLPFeasible`,
    `Papers.«arxiv-2211.06135».mpccObj_eq_mbnlpObj_of_isMBNLPFeasible`,
    `Papers.«arxiv-2211.06135».isMPCCOpt_iff_isMBNLPOpt`.

## Source correspondence

Anchored to `ifacconf.tex` (`arXiv:2211.06135`):

- Section 2 (`\label{sec: power system}`, lines 229–239): generator active and reactive power
  input vector $u = [p_k^g, q_k^g]_{k \in \mathcal{G}}^\top \in \mathbb{R}^{2|\mathcal{G}|}$
  (`GenInput`, `genInputEquiv`, `card_genInputIndex`).
- Section 3 (`\label{sec:model}`, lines 306–355, `\label{eq::powerEq}`, `\label{eq:power supply}`,
  `\label{eq: original obj}`): limited-supply inequality, net nodal power supply $S_k(u, y)$,
  AC power-flow balance $P(x) = S(u, y)$, and MBNLP demand shut-off problem (`ACMicrogrid`,
  `ACMicrogrid.netPowerSupply`, `ACMicrogrid.IsPowerBalance`, `ACMicrogrid.mbnlpObj`,
  `ACMicrogrid.IsMBNLPFeasible`, `ne_one_of_isMBNLPFeasible_of_isLimitedSupply`).
- Section 3 (`\label{sec:model}`, lines 362–387, `\label{eq:object2}`, `\label{eq:object}`,
  `\label{eq:all equaltity}`, `\label{eq: MPCC}`, `\label{eq::physical constyraints}`): MPCC
  objective $E(x, u, y)$, $(8|\mathcal{N}| + 4|\mathcal{G}|)$-dimensional physical constraint
  vector $C(x, u, y)$, and MBNLP–MPCC equivalence (`ACMicrogrid.mpccObj`, `PhysConstraintIdx`,
  `ACMicrogrid.physConstraintVec`, `isMPCCFeasible_iff_isMBNLPFeasible`,
  `mpccObj_eq_mbnlpObj_of_isMBNLPFeasible`, `isMPCCOpt_iff_isMBNLPOpt`).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Topology

namespace Papers.arxiv_2211_06135

open Optimization Complementarity UnitCommitment

/-! ### 1. Generator Input Vector Space -/

/-- Generator active and reactive power input vector $u = (p^g, q^g)$ over generator index type
`G`. -/
@[ext]
structure GenInput (G : Type*) where
  /-- Active power generation $p_k^g$ at generator bus $k$. -/
  pGen : G → ℝ
  /-- Reactive power generation $q_k^g$ at generator bus $k$. -/
  qGen : G → ℝ

section GenInputSpace

instance instZeroGenInput (G : Type*) : Zero (GenInput G) := ⟨⟨0, 0⟩⟩
instance instAddGenInput (G : Type*) : Add (GenInput G) :=
  ⟨fun u w ↦ ⟨u.pGen + w.pGen, u.qGen + w.qGen⟩⟩
instance instNegGenInput (G : Type*) : Neg (GenInput G) := ⟨fun u ↦ ⟨-u.pGen, -u.qGen⟩⟩
instance instSubGenInput (G : Type*) : Sub (GenInput G) :=
  ⟨fun u w ↦ ⟨u.pGen - w.pGen, u.qGen - w.qGen⟩⟩
instance instSMulRealGenInput (G : Type*) : SMul ℝ (GenInput G) :=
  ⟨fun c u ↦ ⟨c • u.pGen, c • u.qGen⟩⟩
instance instSMulNatGenInput (G : Type*) : SMul ℕ (GenInput G) :=
  ⟨fun n u ↦ ⟨n • u.pGen, n • u.qGen⟩⟩
instance instSMulIntGenInput (G : Type*) : SMul ℤ (GenInput G) :=
  ⟨fun z u ↦ ⟨z • u.pGen, z • u.qGen⟩⟩

@[simp] lemma pGen_zero {G : Type*} : (0 : GenInput G).pGen = 0 := rfl
@[simp] lemma qGen_zero {G : Type*} : (0 : GenInput G).qGen = 0 := rfl
@[simp] lemma pGen_add {G : Type*} (u w : GenInput G) : (u + w).pGen = u.pGen + w.pGen := rfl
@[simp] lemma qGen_add {G : Type*} (u w : GenInput G) : (u + w).qGen = u.qGen + w.qGen := rfl
@[simp] lemma pGen_neg {G : Type*} (u : GenInput G) : (-u).pGen = -u.pGen := rfl
@[simp] lemma qGen_neg {G : Type*} (u : GenInput G) : (-u).qGen = -u.qGen := rfl
@[simp] lemma pGen_sub {G : Type*} (u w : GenInput G) : (u - w).pGen = u.pGen - w.pGen := rfl
@[simp] lemma qGen_sub {G : Type*} (u w : GenInput G) : (u - w).qGen = u.qGen - w.qGen := rfl
@[simp] lemma pGen_smul {G : Type*} (c : ℝ) (u : GenInput G) : (c • u).pGen = c • u.pGen := rfl
@[simp] lemma qGen_smul {G : Type*} (c : ℝ) (u : GenInput G) : (c • u).qGen = c • u.qGen := rfl

instance instAddCommGroupGenInput (G : Type*) : AddCommGroup (GenInput G) where
  add_assoc u v w := by ext <;> exact add_assoc _ _ _
  zero_add u := by ext <;> exact zero_add _
  add_zero u := by ext <;> exact add_zero _
  nsmul n u := n • u
  nsmul_zero u := by ext <;> exact zero_nsmul _
  nsmul_succ n u := by ext <;> exact succ_nsmul _ _
  neg_add_cancel u := by ext <;> exact neg_add_cancel _
  sub_eq_add_neg u w := by ext <;> exact sub_eq_add_neg _ _
  zsmul z u := z • u
  zsmul_zero' u := by ext <;> exact zero_zsmul _
  zsmul_succ' n u := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n u := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  add_comm u w := by ext <;> exact add_comm _ _

instance instModuleRealGenInput (G : Type*) : Module ℝ (GenInput G) where
  one_smul u := by ext <;> exact one_smul ℝ _
  mul_smul a b u := by ext <;> exact mul_smul a b _
  smul_zero a := by ext <;> exact smul_zero a
  smul_add a u w := by ext <;> exact smul_add a _ _
  add_smul a b u := by ext <;> exact add_smul a b _
  zero_smul u := by ext <;> exact zero_smul ℝ _

/-- Componentwise order $u \le w \iff (\forall k, p_k^g \le p_k^{\prime g}) \wedge
(\forall k, q_k^g \le q_k^{\prime g})$ on `GenInput G`. -/
instance instLEGenInput (G : Type*) : LE (GenInput G) where
  le u w := (∀ k, u.pGen k ≤ w.pGen k) ∧ (∀ k, u.qGen k ≤ w.qGen k)

@[simp, grind =]
lemma genInput_le_iff {G : Type*} (u w : GenInput G) :
    u ≤ w ↔ (∀ k, u.pGen k ≤ w.pGen k) ∧ (∀ k, u.qGen k ≤ w.qGen k) := Iff.rfl

instance instPartialOrderGenInput (G : Type*) : PartialOrder (GenInput G) where
  le_refl _ := ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  le_trans _ _ _ huw hwz :=
    ⟨fun k ↦ (huw.1 k).trans (hwz.1 k), fun k ↦ (huw.2 k).trans (hwz.2 k)⟩
  le_antisymm u w huw hwu := by
    ext k
    · exact le_antisymm (huw.1 k) (hwu.1 k)
    · exact le_antisymm (huw.2 k) (hwu.2 k)

instance instTopologicalSpaceGenInput (G : Type*) : TopologicalSpace (GenInput G) :=
  TopologicalSpace.induced (fun u : GenInput G ↦ (u.pGen, u.qGen)) inferInstance

/-- Canonical homeomorphism between `GenInput G` and `(G → ℝ) × (G → ℝ)`. -/
def genInputHomeomorph (G : Type*) : GenInput G ≃ₜ ((G → ℝ) × (G → ℝ)) where
  toFun u := (u.pGen, u.qGen)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =]
lemma genInputHomeomorph_apply {G : Type*} (u : GenInput G) :
    genInputHomeomorph G u = (u.pGen, u.qGen) := rfl

@[simp, grind =]
lemma genInputHomeomorph_symm_apply {G : Type*} (p : (G → ℝ) × (G → ℝ)) :
    (genInputHomeomorph G).symm p = ⟨p.1, p.2⟩ := rfl

/-- Evaluation of active power generation at generator `k` is continuous on `GenInput G`. -/
theorem continuous_pGen_apply {G : Type*} (k : G) :
    Continuous fun u : GenInput G ↦ u.pGen k :=
  (continuous_apply k).comp (continuous_fst.comp (genInputHomeomorph G).continuous)

/-- Evaluation of reactive power generation at generator `k` is continuous on `GenInput G`. -/
theorem continuous_qGen_apply {G : Type*} (k : G) :
    Continuous fun u : GenInput G ↦ u.qGen k :=
  (continuous_apply k).comp (continuous_snd.comp (genInputHomeomorph G).continuous)

/-- Any order-interval box `{u : GenInput G | uLo ≤ u ∧ u ≤ uHi}` is compact. -/
theorem isCompact_genInputBox {G : Type*} (uLo uHi : GenInput G) :
    IsCompact {u : GenInput G | uLo ≤ u ∧ u ≤ uHi} := by
  have hEq :
      {u : GenInput G | uLo ≤ u ∧ u ≤ uHi} =
        (genInputHomeomorph G).symm ''
          ((Set.univ.pi fun k ↦ Set.Icc (uLo.pGen k) (uHi.pGen k)) ×ˢ
            (Set.univ.pi fun k ↦ Set.Icc (uLo.qGen k) (uHi.qGen k))) := by
    ext u
    constructor
    · rintro ⟨hLo, hHi⟩
      exact ⟨(u.pGen, u.qGen),
        ⟨fun k _ ↦ ⟨hLo.1 k, hHi.1 k⟩, fun k _ ↦ ⟨hLo.2 k, hHi.2 k⟩⟩, rfl⟩
    · rintro ⟨⟨p, q⟩, ⟨hp, hq⟩, rfl⟩
      exact ⟨⟨fun k ↦ (hp k (Set.mem_univ k)).1, fun k ↦ (hq k (Set.mem_univ k)).1⟩,
        ⟨fun k ↦ (hp k (Set.mem_univ k)).2, fun k ↦ (hq k (Set.mem_univ k)).2⟩⟩
  rw [hEq]
  exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).image (genInputHomeomorph G).symm.continuous

/-- Linear equivalence flattening `GenInput G` into a coordinate vector `G × Fin 2 → ℝ`. -/
def genInputEquiv (G : Type*) : GenInput G ≃ₗ[ℝ] (G × Fin 2 → ℝ) where
  toFun u p := if p.2 = 0 then u.pGen p.1 else u.qGen p.1
  map_add' _ _ := by ext ⟨_, i⟩; fin_cases i <;> rfl
  map_smul' _ _ := by ext ⟨_, i⟩; fin_cases i <;> rfl
  invFun y := ⟨fun k ↦ y (k, 0), fun k ↦ y (k, 1)⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext ⟨_, i⟩; fin_cases i <;> rfl

@[simp, grind =]
lemma genInputEquiv_apply {G : Type*} (u : GenInput G) (p : G × Fin 2) :
    genInputEquiv G u p = if p.2 = 0 then u.pGen p.1 else u.qGen p.1 := rfl

@[simp, grind =]
lemma genInputEquiv_symm_apply {G : Type*} (y : G × Fin 2 → ℝ) :
    (genInputEquiv G).symm y = ⟨fun k ↦ y (k, 0), fun k ↦ y (k, 1)⟩ := rfl

/-- The flattened generator-input index type `G × Fin 2` has cardinality $2|G|$. -/
theorem card_genInputIndex {G : Type*} [Fintype G] :
    Fintype.card (G × Fin 2) = 2 * Fintype.card G := by
  simp [Nat.mul_comm]

end GenInputSpace

/-! ### 2. AC Microgrid Model, Nodal Supply S_k(u, y), and MBNLP -/

/-- Steady-state AC microgrid demand shut-off problem over bus index type `V`, bundling the AC
power network, nominal active/reactive demands $(p_k^d, q_k^d)$, consumer priority ranks $r_k$,
and state/input box bounds $(\underline{x}, \overline{x})$ and $(\underline{u}, \overline{u})$. -/
@[ext]
structure ACMicrogrid (V : Type*) where
  /-- Underlying steady-state AC power network. -/
  net : ACPowerNetwork V
  /-- Active power demand $p_k^d$ at demand bus $k \in \mathcal{D}$. -/
  pDem : net.demBuses → ℝ
  /-- Reactive power demand $q_k^d$ at demand bus $k \in \mathcal{D}$. -/
  qDem : net.demBuses → ℝ
  /-- Priority rank $r_k$ of demand bus $k \in \mathcal{D}$. -/
  rank : net.demBuses → ℝ
  /-- Lower state bound $\underline{x}$ on bus voltage magnitudes and angles. -/
  xLo : ACBusState V
  /-- Upper state bound $\overline{x}$ on bus voltage magnitudes and angles. -/
  xHi : ACBusState V
  /-- Lower generator input bound $\underline{u}$. -/
  uLo : GenInput net.genBuses
  /-- Upper generator input bound $\overline{u}$. -/
  uHi : GenInput net.genBuses

section MicrogridMBNLP

variable {V : Type*}

/-- Positivity of consumer priority ranks $r_k > 0$ for all $k \in \mathcal{D}$. -/
def ACMicrogrid.HasPositiveRanks (mg : ACMicrogrid V) : Prop :=
  ∀ k, 0 < mg.rank k

lemma hasPositiveRanks_def (mg : ACMicrogrid V) :
    mg.HasPositiveRanks = ∀ k, 0 < mg.rank k := rfl

@[simp, grind =]
lemma hasPositiveRanks_iff (mg : ACMicrogrid V) :
    mg.HasPositiveRanks ↔ ∀ k, 0 < mg.rank k := Iff.rfl

/-- Limited-supply condition $\sum_{k \in \mathcal{G}} \overline{p_k^g} <
\sum_{k \in \mathcal{D}} p_k^d$ under which total available generation cannot meet all demands. -/
def ACMicrogrid.IsLimitedSupply (mg : ACMicrogrid V) : Prop :=
  ∑ k : mg.net.genBuses, mg.uHi.pGen k < ∑ k : mg.net.demBuses, mg.pDem k

lemma isLimitedSupply_def (mg : ACMicrogrid V) :
    mg.IsLimitedSupply =
      (∑ k : mg.net.genBuses, mg.uHi.pGen k < ∑ k : mg.net.demBuses, mg.pDem k) := rfl

@[simp, grind =]
lemma isLimitedSupply_iff (mg : ACMicrogrid V) :
    mg.IsLimitedSupply ↔
      ∑ k : mg.net.genBuses, mg.uHi.pGen k < ∑ k : mg.net.demBuses, mg.pDem k := Iff.rfl

/-- Nonnegativity of active power demands $p_k^d \ge 0$ for all $k \in \mathcal{D}$. -/
def ACMicrogrid.HasNonnegDemands (mg : ACMicrogrid V) : Prop :=
  ∀ k, 0 ≤ mg.pDem k

lemma hasNonnegDemands_def (mg : ACMicrogrid V) :
    mg.HasNonnegDemands = ∀ k, 0 ≤ mg.pDem k := rfl

@[simp, grind =]
lemma hasNonnegDemands_iff (mg : ACMicrogrid V) :
    mg.HasNonnegDemands ↔ ∀ k, 0 ≤ mg.pDem k := Iff.rfl

/-- Box-bound consistency $\underline{x} \le \overline{x}$ and
$\underline{u} \le \overline{u}$. -/
def ACMicrogrid.HasValidBounds (mg : ACMicrogrid V) : Prop :=
  mg.xLo ≤ mg.xHi ∧ mg.uLo ≤ mg.uHi

lemma hasValidBounds_def (mg : ACMicrogrid V) :
    mg.HasValidBounds = (mg.xLo ≤ mg.xHi ∧ mg.uLo ≤ mg.uHi) := rfl

@[simp, grind =]
lemma hasValidBounds_iff (mg : ACMicrogrid V) :
    mg.HasValidBounds ↔ mg.xLo ≤ mg.xHi ∧ mg.uLo ≤ mg.uHi := Iff.rfl

/-- Active power generation at bus `k`, zero-extended outside `mg.net.genBuses`. -/
def ACMicrogrid.pGenAtBus (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (k : V) : ℝ :=
  if hk : k ∈ mg.net.genBuses then u.pGen ⟨k, hk⟩ else 0

lemma pGenAtBus_def (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (k : V) :
    mg.pGenAtBus u k = if hk : k ∈ mg.net.genBuses then u.pGen ⟨k, hk⟩ else 0 := rfl

/-- Reactive power generation at bus `k`, zero-extended outside `mg.net.genBuses`. -/
def ACMicrogrid.qGenAtBus (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (k : V) : ℝ :=
  if hk : k ∈ mg.net.genBuses then u.qGen ⟨k, hk⟩ else 0

lemma qGenAtBus_def (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (k : V) :
    mg.qGenAtBus u k = if hk : k ∈ mg.net.genBuses then u.qGen ⟨k, hk⟩ else 0 := rfl

/-- Switched active power demand $y_k^2 p_k^d$ at bus `k`, zero-extended outside
`mg.net.demBuses`. -/
def ACMicrogrid.pDemAtBus (mg : ACMicrogrid V) [DecidableEq V]
    (y : mg.net.demBuses → ℝ) (k : V) : ℝ :=
  if hk : k ∈ mg.net.demBuses then y ⟨k, hk⟩ ^ 2 * mg.pDem ⟨k, hk⟩ else 0

lemma pDemAtBus_def (mg : ACMicrogrid V) [DecidableEq V]
    (y : mg.net.demBuses → ℝ) (k : V) :
    mg.pDemAtBus y k = if hk : k ∈ mg.net.demBuses then y ⟨k, hk⟩ ^ 2 * mg.pDem ⟨k, hk⟩ else 0 :=
  rfl

/-- Switched reactive power demand $y_k^2 q_k^d$ at bus `k`, zero-extended outside
`mg.net.demBuses`. -/
def ACMicrogrid.qDemAtBus (mg : ACMicrogrid V) [DecidableEq V]
    (y : mg.net.demBuses → ℝ) (k : V) : ℝ :=
  if hk : k ∈ mg.net.demBuses then y ⟨k, hk⟩ ^ 2 * mg.qDem ⟨k, hk⟩ else 0

lemma qDemAtBus_def (mg : ACMicrogrid V) [DecidableEq V]
    (y : mg.net.demBuses → ℝ) (k : V) :
    mg.qDemAtBus y k = if hk : k ∈ mg.net.demBuses then y ⟨k, hk⟩ ^ 2 * mg.qDem ⟨k, hk⟩ else 0 :=
  rfl

/-- Net active power supply $S_k^{(p)}(u, y)$ at bus $k$. -/
def ACMicrogrid.netActiveSupply (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) (k : V) : ℝ :=
  mg.pGenAtBus u k - mg.pDemAtBus y k

lemma netActiveSupply_def (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) (k : V) :
    mg.netActiveSupply u y k = mg.pGenAtBus u k - mg.pDemAtBus y k := rfl

/-- Net reactive power supply $S_k^{(q)}(u, y)$ at bus $k$. -/
def ACMicrogrid.netReactiveSupply (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) (k : V) : ℝ :=
  mg.qGenAtBus u k - mg.qDemAtBus y k

lemma netReactiveSupply_def (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) (k : V) :
    mg.netReactiveSupply u y k = mg.qGenAtBus u k - mg.qDemAtBus y k := rfl

/-- Two-component net power supply vector $S_k(u, y) \in \mathbb{R}^2$ at bus $k$. -/
def ACMicrogrid.netPowerSupply (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) (k : V) : Fin 2 → ℝ :=
  ![mg.netActiveSupply u y k, mg.netReactiveSupply u y k]

lemma netPowerSupply_def (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) (k : V) :
    mg.netPowerSupply u y k = ![mg.netActiveSupply u y k, mg.netReactiveSupply u y k] := rfl

@[simp, grind =]
lemma netPowerSupply_apply_zero (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) (k : V) :
    mg.netPowerSupply u y k 0 = mg.netActiveSupply u y k := rfl

@[simp, grind =]
lemma netPowerSupply_apply_one (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) (k : V) :
    mg.netPowerSupply u y k 1 = mg.netReactiveSupply u y k := rfl

/-- Case 1 ($k \in \mathcal{D} \cap \mathcal{G}$): $S_k(u, y) = [p_k^g, q_k^g]^\top -
y_k^2 [p_k^d, q_k^d]^\top$. -/
theorem netPowerSupply_of_mem_gen_mem_dem (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) {k : V}
    (hkG : k ∈ mg.net.genBuses) (hkD : k ∈ mg.net.demBuses) :
    mg.netPowerSupply u y k =
      ![u.pGen ⟨k, hkG⟩ - y ⟨k, hkD⟩ ^ 2 * mg.pDem ⟨k, hkD⟩,
        u.qGen ⟨k, hkG⟩ - y ⟨k, hkD⟩ ^ 2 * mg.qDem ⟨k, hkD⟩] := by
  simp [netPowerSupply_def, netActiveSupply_def, netReactiveSupply_def,
    pGenAtBus_def, qGenAtBus_def, pDemAtBus_def, qDemAtBus_def, hkG, hkD]

/-- Case 2 ($k \notin \mathcal{D}, k \in \mathcal{G}$): $S_k(u, y) = [p_k^g, q_k^g]^\top$. -/
theorem netPowerSupply_of_mem_gen_not_mem_dem (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) {k : V}
    (hkG : k ∈ mg.net.genBuses) (hkD : k ∉ mg.net.demBuses) :
    mg.netPowerSupply u y k = ![u.pGen ⟨k, hkG⟩, u.qGen ⟨k, hkG⟩] := by
  simp [netPowerSupply_def, netActiveSupply_def, netReactiveSupply_def,
    pGenAtBus_def, qGenAtBus_def, pDemAtBus_def, qDemAtBus_def, hkG, hkD]

/-- Case 3 ($k \in \mathcal{D}, k \notin \mathcal{G}$): $S_k(u, y) = -y_k^2 [p_k^d, q_k^d]^\top$. -/
theorem netPowerSupply_of_not_mem_gen_mem_dem (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) {k : V}
    (hkG : k ∉ mg.net.genBuses) (hkD : k ∈ mg.net.demBuses) :
    mg.netPowerSupply u y k =
      ![-(y ⟨k, hkD⟩ ^ 2 * mg.pDem ⟨k, hkD⟩), -(y ⟨k, hkD⟩ ^ 2 * mg.qDem ⟨k, hkD⟩)] := by
  simp [netPowerSupply_def, netActiveSupply_def, netReactiveSupply_def,
    pGenAtBus_def, qGenAtBus_def, pDemAtBus_def, qDemAtBus_def, hkG, hkD]

/-- Case 4 ($k \notin \mathcal{D}, k \notin \mathcal{G}$): transit bus has $S_k(u, y) = 0$. -/
theorem netPowerSupply_of_not_mem_gen_not_mem_dem (mg : ACMicrogrid V) [DecidableEq V]
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) {k : V}
    (hkG : k ∉ mg.net.genBuses) (hkD : k ∉ mg.net.demBuses) :
    mg.netPowerSupply u y k = 0 := by
  simp only [netPowerSupply_def]
  ext i; fin_cases i <;>
    simp [netActiveSupply_def, netReactiveSupply_def,
      pGenAtBus_def, qGenAtBus_def, pDemAtBus_def, qDemAtBus_def, hkG, hkD]

lemma sum_dite_mem_eq_sum_coe [Fintype V] [DecidableEq V]
    (s : Finset V) (f : s → ℝ) :
    (∑ k : V, if hk : k ∈ s then f ⟨k, hk⟩ else 0) = ∑ k : s, f k := by
  rw [← Finset.sum_subset (Finset.subset_univ s) (fun k _ hk ↦ by simp only [hk, ↓reduceDIte])]
  refine (Finset.sum_bij (fun (k : s) _ ↦ k.1) (fun k _ ↦ k.2)
    (fun a _ b _ h ↦ Subtype.ext h) (fun k hk ↦ ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
    (fun k _ ↦ by simp only [k.2, ↓reduceDIte])).symm

/-- Total active power supply summed over all buses equals total generation minus switched active
demand: $\sum_{k \in V} S_k^{(p)}(u, y) = \sum_{k \in \mathcal{G}} p_k^g -
\sum_{k \in \mathcal{D}} y_k^2 p_k^d$. -/
theorem sum_netActiveSupply_eq [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    ∑ k : V, mg.netActiveSupply u y k =
      (∑ k : mg.net.genBuses, u.pGen k) - ∑ k : mg.net.demBuses, y k ^ 2 * mg.pDem k := by
  simp only [netActiveSupply_def, pGenAtBus_def, pDemAtBus_def, Finset.sum_sub_distrib]
  rw [sum_dite_mem_eq_sum_coe mg.net.genBuses u.pGen,
    sum_dite_mem_eq_sum_coe mg.net.demBuses fun k ↦ y k ^ 2 * mg.pDem k]

/-- Total reactive power supply summed over all buses equals total reactive generation minus
switched reactive demand: $\sum_{k \in V} S_k^{(q)}(u, y) = \sum_{k \in \mathcal{G}} q_k^g -
\sum_{k \in \mathcal{D}} y_k^2 q_k^d$. -/
theorem sum_netReactiveSupply_eq [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    ∑ k : V, mg.netReactiveSupply u y k =
      (∑ k : mg.net.genBuses, u.qGen k) - ∑ k : mg.net.demBuses, y k ^ 2 * mg.qDem k := by
  simp only [netReactiveSupply_def, qGenAtBus_def, qDemAtBus_def, Finset.sum_sub_distrib]
  rw [sum_dite_mem_eq_sum_coe mg.net.genBuses u.qGen,
    sum_dite_mem_eq_sum_coe mg.net.demBuses fun k ↦ y k ^ 2 * mg.qDem k]

/-- AC power-flow balance equation $P(x) = S(u, y)$ across all buses $k \in V$. -/
def ACMicrogrid.IsPowerBalance (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  ∀ k : V, mg.net.nodalPowerFlow x k = mg.netPowerSupply u y k

lemma isPowerBalance_def (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsPowerBalance x u y = (∀ k : V, mg.net.nodalPowerFlow x k = mg.netPowerSupply u y k) :=
  rfl

@[simp, grind =]
lemma isPowerBalance_iff (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsPowerBalance x u y ↔ ∀ k : V, mg.net.nodalPowerFlow x k = mg.netPowerSupply u y k :=
  Iff.rfl

/-- MBNLP weighted demand-delivery objective $f(x, u, y) = \sum_{k \in \mathcal{D}} y_k r_k p_k^d$.
-/
def ACMicrogrid.mbnlpObj (mg : ACMicrogrid V) (y : mg.net.demBuses → ℝ) : ℝ :=
  ∑ k : mg.net.demBuses, y k * mg.rank k * mg.pDem k

lemma mbnlpObj_def (mg : ACMicrogrid V) (y : mg.net.demBuses → ℝ) :
    mg.mbnlpObj y = ∑ k : mg.net.demBuses, y k * mg.rank k * mg.pDem k := rfl

@[simp]
lemma mbnlpObj_zero (mg : ACMicrogrid V) : mg.mbnlpObj 0 = 0 := by simp [mbnlpObj_def]

/-- Feasibility predicate for the original MBNLP optimal demand shut-off problem:
$P(x) - S(u, y) = 0$, $\underline{x} \le x \le \overline{x}$,
$\underline{u} \le u \le \overline{u}$, and $y \in \{0, 1\}^{\mathcal{D}}$. -/
def ACMicrogrid.IsMBNLPFeasible (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  mg.IsPowerBalance x u y ∧ (mg.xLo ≤ x ∧ x ≤ mg.xHi) ∧
    (mg.uLo ≤ u ∧ u ≤ mg.uHi) ∧ UnitCommitment.IsBinaryVec y

lemma isMBNLPFeasible_def (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMBNLPFeasible x u y =
      (mg.IsPowerBalance x u y ∧ (mg.xLo ≤ x ∧ x ≤ mg.xHi) ∧
        (mg.uLo ≤ u ∧ u ≤ mg.uHi) ∧ UnitCommitment.IsBinaryVec y) := rfl

@[simp, grind =]
lemma isMBNLPFeasible_iff (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMBNLPFeasible x u y ↔
      mg.IsPowerBalance x u y ∧ (mg.xLo ≤ x ∧ x ≤ mg.xHi) ∧
        (mg.uLo ≤ u ∧ u ≤ mg.uHi) ∧ UnitCommitment.IsBinaryVec y := Iff.rfl

/-- Global optimality predicate for the MBNLP optimal demand shut-off problem. -/
def ACMicrogrid.IsMBNLPOpt (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  mg.IsMBNLPFeasible x u y ∧
    ∀ x' u' y', mg.IsMBNLPFeasible x' u' y' → mg.mbnlpObj y' ≤ mg.mbnlpObj y

lemma isMBNLPOpt_def (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMBNLPOpt x u y =
      (mg.IsMBNLPFeasible x u y ∧
        ∀ x' u' y', mg.IsMBNLPFeasible x' u' y' → mg.mbnlpObj y' ≤ mg.mbnlpObj y) := rfl

@[simp, grind =]
lemma isMBNLPOpt_iff (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMBNLPOpt x u y ↔
      mg.IsMBNLPFeasible x u y ∧
        ∀ x' u' y', mg.IsMBNLPFeasible x' u' y' → mg.mbnlpObj y' ≤ mg.mbnlpObj y := Iff.rfl

/-- Under limited supply (`mg.IsLimitedSupply`), symmetric network topology, and nonnegative
branch conductances, no MBNLP-feasible solution can supply every demand simultaneously
($y \neq \mathbf{1}$). -/
theorem ne_one_of_isMBNLPFeasible_of_isLimitedSupply [Fintype V] [DecidableEq V]
    {mg : ACMicrogrid V} (hSymm : mg.net.IsSymmetricNetwork)
    (hCond : ∀ k l, 0 ≤ mg.net.cond k l) (hLim : mg.IsLimitedSupply)
    {x : ACBusState V} {u : GenInput mg.net.genBuses} {y : mg.net.demBuses → ℝ}
    (hfeas : mg.IsMBNLPFeasible x u y) : y ≠ 1 := by
  intro hy1
  have hloss : 0 ≤ ∑ k : V, mg.net.nodalActiveFlow x k :=
    sum_nodalActiveFlow_nonneg hSymm hCond x
  have hbal : ∑ k : V, mg.net.nodalActiveFlow x k = ∑ k : V, mg.netActiveSupply u y k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congrFun (hfeas.1 k) 0
    simpa using hk
  rw [hbal, sum_netActiveSupply_eq, hy1] at hloss
  have hsum1 : ∑ k : mg.net.demBuses, ((1 : mg.net.demBuses → ℝ) k) ^ 2 * mg.pDem k =
      ∑ k : mg.net.demBuses, mg.pDem k := by simp
  have hgen_le : ∑ k : mg.net.genBuses, u.pGen k ≤ ∑ k : mg.net.genBuses, mg.uHi.pGen k :=
    Finset.sum_le_sum fun k _ ↦ hfeas.2.2.1.2.1 k
  rw [hsum1] at hloss
  linarith [isLimitedSupply_iff mg |>.mp hLim]

end MicrogridMBNLP

/-! ### 3. MPCC Reformulation and MBNLP–MPCC Equivalence -/

/-- Six-block index type for the $(8|\mathcal{N}| + 4|\mathcal{G}|)$-dimensional physical
constraint vector $C(x, u, y) = [P(x)-S(u,y);\, S(u,y)-P(x);\, \underline{x}-x;\,
x-\overline{x};\, \underline{u}-u;\, u-\overline{u}]$. -/
abbrev PhysConstraintIdx (V G : Type*) :=
  (V × Fin 2) ⊕ (V × Fin 2) ⊕ (V × Fin 2) ⊕ (V × Fin 2) ⊕ (G × Fin 2) ⊕ (G × Fin 2)

/-- The physical constraint index type has cardinality $8|V| + 4|G|$. -/
theorem card_physConstraintIdx (V G : Type*) [Fintype V] [Fintype G] :
    Fintype.card (PhysConstraintIdx V G) = 8 * Fintype.card V + 4 * Fintype.card G := by
  simp only [PhysConstraintIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

section MicrogridMPCC

variable {V : Type*}

/-- Reformulated MPCC objective
$E(x, u, y) = \sum_{k \in \mathcal{D}} y_k r_k (p_k^g - v_k \sum_{l \in \mathcal{N}} v_l
(G_{k,l} \cos \theta_{k,l} + B_{k,l} \sin \theta_{k,l}))$. -/
noncomputable def ACMicrogrid.mpccObj (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : ℝ :=
  ∑ k : mg.net.demBuses,
    y k * mg.rank k *
      (mg.pGenAtBus u k.1 -
        x.volt k.1 * ∑ l : V, x.volt l *
          (mg.net.condLaplacian k.1 l * Real.cos (x.angleDiff k.1 l) +
            mg.net.suscLaplacian k.1 l * Real.sin (x.angleDiff k.1 l)))

lemma mpccObj_def (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.mpccObj x u y =
      ∑ k : mg.net.demBuses,
        y k * mg.rank k *
          (mg.pGenAtBus u k.1 -
            x.volt k.1 * ∑ l : V, x.volt l *
              (mg.net.condLaplacian k.1 l * Real.cos (x.angleDiff k.1 l) +
                mg.net.suscLaplacian k.1 l * Real.sin (x.angleDiff k.1 l))) := rfl

/-- Physical constraint vector $C(x, u, y) \in \mathbb{R}^{8|\mathcal{N}| + 4|\mathcal{G}|}$
whose nonpositivity $C(x, u, y) \le 0$ encodes $P(x) = S(u, y)$, $\underline{x} \le x \le
\overline{x}$, and $\underline{u} \le u \le \overline{u}$. -/
noncomputable def ACMicrogrid.physConstraintVec (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    PhysConstraintIdx V mg.net.genBuses → ℝ
  | Sum.inl p => mg.net.nodalPowerFlow x p.1 p.2 - mg.netPowerSupply u y p.1 p.2
  | Sum.inr (Sum.inl p) => mg.netPowerSupply u y p.1 p.2 - mg.net.nodalPowerFlow x p.1 p.2
  | Sum.inr (Sum.inr (Sum.inl p)) => acBusStateEquiv V (mg.xLo - x) p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => acBusStateEquiv V (x - mg.xHi) p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) =>
      genInputEquiv mg.net.genBuses (mg.uLo - u) p
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p)))) =>
      genInputEquiv mg.net.genBuses (u - mg.uHi) p

@[simp]
lemma physConstraintVec_inl [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (p : V × Fin 2) :
    mg.physConstraintVec x u y (Sum.inl p) =
      mg.net.nodalPowerFlow x p.1 p.2 - mg.netPowerSupply u y p.1 p.2 := rfl

@[simp]
lemma physConstraintVec_inr_inl [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (p : V × Fin 2) :
    mg.physConstraintVec x u y (Sum.inr (Sum.inl p)) =
      mg.netPowerSupply u y p.1 p.2 - mg.net.nodalPowerFlow x p.1 p.2 := rfl

@[simp]
lemma physConstraintVec_box_xLo [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (p : V × Fin 2) :
    mg.physConstraintVec x u y (Sum.inr (Sum.inr (Sum.inl p))) =
      acBusStateEquiv V (mg.xLo - x) p := rfl

@[simp]
lemma physConstraintVec_box_xHi [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (p : V × Fin 2) :
    mg.physConstraintVec x u y (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) =
      acBusStateEquiv V (x - mg.xHi) p := rfl

@[simp]
lemma physConstraintVec_box_uLo [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (p : mg.net.genBuses × Fin 2) :
    mg.physConstraintVec x u y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) =
      genInputEquiv mg.net.genBuses (mg.uLo - u) p := rfl

@[simp]
lemma physConstraintVec_box_uHi [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ)
    (p : mg.net.genBuses × Fin 2) :
    mg.physConstraintVec x u y (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) =
      genInputEquiv mg.net.genBuses (u - mg.uHi) p := rfl

/-- Nonpositivity $C(x, u, y) \le 0$ of the physical constraint vector is equivalent to AC power
balance together with state and generator-input box bounds. -/
theorem physConstraintVec_nonpos_iff [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    (∀ idx, mg.physConstraintVec x u y idx ≤ 0) ↔
      mg.IsPowerBalance x u y ∧ (mg.xLo ≤ x ∧ x ≤ mg.xHi) ∧ (mg.uLo ≤ u ∧ u ≤ mg.uHi) := by
  constructor
  · intro hC
    refine ⟨fun k ↦ ?_, ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩,
      ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩⟩
    · ext i
      have h1 := hC (Sum.inl (k, i))
      have h2 := hC (Sum.inr (Sum.inl (k, i)))
      simp only [physConstraintVec_inl, physConstraintVec_inr_inl] at h1 h2
      linarith
    · have h := hC (Sum.inr (Sum.inr (Sum.inl (k, 0))))
      simp only [physConstraintVec_box_xLo, acBusStateEquiv_apply, ↓reduceIte, volt_sub,
        Pi.sub_apply] at h
      linarith
    · have h := hC (Sum.inr (Sum.inr (Sum.inl (k, 1))))
      simp only [physConstraintVec_box_xLo, acBusStateEquiv_apply, one_ne_zero, ↓reduceIte,
        angle_sub, Pi.sub_apply] at h
      linarith
    · have h := hC (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, 0)))))
      simp only [physConstraintVec_box_xHi, acBusStateEquiv_apply, ↓reduceIte, volt_sub,
        Pi.sub_apply] at h
      linarith
    · have h := hC (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, 1)))))
      simp only [physConstraintVec_box_xHi, acBusStateEquiv_apply, one_ne_zero, ↓reduceIte,
        angle_sub, Pi.sub_apply] at h
      linarith
    · have h := hC (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, 0))))))
      simp only [physConstraintVec_box_uLo, genInputEquiv_apply, ↓reduceIte, pGen_sub,
        Pi.sub_apply] at h
      linarith
    · have h := hC (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, 1))))))
      simp only [physConstraintVec_box_uLo, genInputEquiv_apply, one_ne_zero, ↓reduceIte,
        qGen_sub, Pi.sub_apply] at h
      linarith
    · have h := hC (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, 0))))))
      simp only [physConstraintVec_box_uHi, genInputEquiv_apply, ↓reduceIte, pGen_sub,
        Pi.sub_apply] at h
      linarith
    · have h := hC (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, 1))))))
      simp only [physConstraintVec_box_uHi, genInputEquiv_apply, one_ne_zero, ↓reduceIte,
        qGen_sub, Pi.sub_apply] at h
      linarith
  · rintro ⟨hbal, ⟨hxLo, hxHi⟩, ⟨huLo, huHi⟩⟩ idx
    rcases idx with ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i⟩ | ⟨k, i⟩
    · simp only [physConstraintVec_inl]; rw [hbal k]; simp
    · simp only [physConstraintVec_inr_inl]; rw [hbal k]; simp
    · simp only [physConstraintVec_box_xLo, acBusStateEquiv_apply, volt_sub, angle_sub]
      fin_cases i <;> [exact sub_nonpos.mpr (hxLo.1 k); exact sub_nonpos.mpr (hxLo.2 k)]
    · simp only [physConstraintVec_box_xHi, acBusStateEquiv_apply, volt_sub, angle_sub]
      fin_cases i <;> [exact sub_nonpos.mpr (hxHi.1 k); exact sub_nonpos.mpr (hxHi.2 k)]
    · simp only [physConstraintVec_box_uLo, genInputEquiv_apply, pGen_sub, qGen_sub]
      fin_cases i <;> [exact sub_nonpos.mpr (huLo.1 k); exact sub_nonpos.mpr (huLo.2 k)]
    · simp only [physConstraintVec_box_uHi, genInputEquiv_apply, pGen_sub, qGen_sub]
      fin_cases i <;> [exact sub_nonpos.mpr (huHi.1 k); exact sub_nonpos.mpr (huHi.2 k)]

/-- Feasibility predicate for the reformulated MPCC problem: $C(x, u, y) \le 0$ and
$0 \le y_k \perp (1 - y_k) \ge 0$. -/
def ACMicrogrid.IsMPCCFeasible (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  (∀ idx, mg.physConstraintVec x u y idx ≤ 0) ∧ IsUnitComplementarity y

lemma isMPCCFeasible_def (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMPCCFeasible x u y =
      ((∀ idx, mg.physConstraintVec x u y idx ≤ 0) ∧ IsUnitComplementarity y) := rfl

@[simp, grind =]
lemma isMPCCFeasible_iff (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMPCCFeasible x u y ↔
      (∀ idx, mg.physConstraintVec x u y idx ≤ 0) ∧ IsUnitComplementarity y := Iff.rfl

/-- Global optimality predicate for the reformulated MPCC problem. -/
def ACMicrogrid.IsMPCCOpt (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) : Prop :=
  mg.IsMPCCFeasible x u y ∧
    ∀ x' u' y', mg.IsMPCCFeasible x' u' y' → mg.mpccObj x' u' y' ≤ mg.mpccObj x u y

lemma isMPCCOpt_def (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMPCCOpt x u y =
      (mg.IsMPCCFeasible x u y ∧
        ∀ x' u' y', mg.IsMPCCFeasible x' u' y' → mg.mpccObj x' u' y' ≤ mg.mpccObj x u y) := rfl

@[simp, grind =]
lemma isMPCCOpt_iff (mg : ACMicrogrid V) [Fintype V] [DecidableEq V]
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMPCCOpt x u y ↔
      mg.IsMPCCFeasible x u y ∧
        ∀ x' u' y', mg.IsMPCCFeasible x' u' y' → mg.mpccObj x' u' y' ≤ mg.mpccObj x u y := Iff.rfl

/-- Exact feasible-set equivalence between the MPCC and MBNLP formulations. -/
theorem isMPCCFeasible_iff_isMBNLPFeasible [Fintype V] [DecidableEq V] (mg : ACMicrogrid V)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMPCCFeasible x u y ↔ mg.IsMBNLPFeasible x u y := by
  rw [isMPCCFeasible_iff, physConstraintVec_nonpos_iff,
    isUnitComplementarity_iff_isBinaryVec, isMBNLPFeasible_iff]
  tauto

/-- Under `mg.net.IsLineSupported`, the reformulated MPCC objective $E(x, u, y)$ equals the
original MBNLP objective $f(x, u, y)$ at every feasible point $(x, u, y)$. -/
theorem mpccObj_eq_mbnlpObj_of_isMBNLPFeasible [Fintype V] [DecidableEq V]
    {mg : ACMicrogrid V} (hSup : mg.net.IsLineSupported)
    {x : ACBusState V} {u : GenInput mg.net.genBuses} {y : mg.net.demBuses → ℝ}
    (hfeas : mg.IsMBNLPFeasible x u y) :
    mg.mpccObj x u y = mg.mbnlpObj y := by
  rw [mpccObj_def, mbnlpObj_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlap := (nodalActiveFlow_eq_laplacian_sum hSup x k.1).symm
  have hbal : mg.net.nodalActiveFlow x k.1 = mg.netActiveSupply u y k.1 := by
    have hk := congrFun (hfeas.1 k.1) 0
    simpa using hk
  have hdem : mg.pDemAtBus y k.1 = y k ^ 2 * mg.pDem k := by
    simp [pDemAtBus_def, k.2]
  have hy3 : y k * mg.rank k * (y k ^ 2 * mg.pDem k) = (y k ^ 3) * (mg.rank k * mg.pDem k) := by
    ring
  have hbin : y k ^ 3 = y k := by
    rcases (UnitCommitment.isBinaryVec_iff y).mp hfeas.2.2.2 k with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hlap, hbal, netActiveSupply_def, hdem, sub_sub_cancel, hy3, hbin]
  ring

/-- Under `mg.net.IsLineSupported`, global optimizers of the MPCC and MBNLP formulations coincide
identically. -/
theorem isMPCCOpt_iff_isMBNLPOpt [Fintype V] [DecidableEq V]
    {mg : ACMicrogrid V} (hSup : mg.net.IsLineSupported)
    (x : ACBusState V) (u : GenInput mg.net.genBuses) (y : mg.net.demBuses → ℝ) :
    mg.IsMPCCOpt x u y ↔ mg.IsMBNLPOpt x u y := by
  rw [isMPCCOpt_iff, isMBNLPOpt_iff, isMPCCFeasible_iff_isMBNLPFeasible]
  refine and_congr_right fun hfeas ↦ ⟨fun hopt x' u' y' hfeas' ↦ ?_, fun hopt x' u' y' hfeas' ↦ ?_⟩
  · have h1 := hopt x' u' y' ((isMPCCFeasible_iff_isMBNLPFeasible mg x' u' y').mpr hfeas')
    rwa [mpccObj_eq_mbnlpObj_of_isMBNLPFeasible hSup hfeas',
      mpccObj_eq_mbnlpObj_of_isMBNLPFeasible hSup hfeas] at h1
  · have hfeas'_mbnlp := (isMPCCFeasible_iff_isMBNLPFeasible mg x' u' y').mp hfeas'
    rw [mpccObj_eq_mbnlpObj_of_isMBNLPFeasible hSup hfeas'_mbnlp,
      mpccObj_eq_mbnlpObj_of_isMBNLPFeasible hSup hfeas]
    exact hopt x' u' y' hfeas'_mbnlp

end MicrogridMPCC

end Papers.arxiv_2211_06135
