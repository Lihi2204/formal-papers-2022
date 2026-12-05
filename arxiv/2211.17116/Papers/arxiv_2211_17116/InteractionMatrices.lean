module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhou Zhang, Guannan Qu, Pan Xu, Yiheng
   Lin, Zaiwei Chen, Adam Wierman, "Global Convergence of Localized Policy Iteration in
   Networked Multi-Agent Reinforcement Learning", arXiv:2211.17116 (v1),
   https://arxiv.org/abs/2211.17116. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17116.SpatialDecay

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Policy, Value, Q-Function, and Transition Interaction Matrices

This module formalizes the interaction matrices of policies (`policyInterMat`), local $Q$-functions
(`qInterMat`), local value functions (`valueInterMat`), network transition kernels
(`NetworkMDP.transTVMat`), and general product Markov chains (`chainInterMat`), together with
$\kappa$-hop policies, $\Delta_{\nu,\mu,\sigma}$, truncated local $Q$-function error bounds,
Dobrushin-type product Markov chain sensitivity bounds, and $C^z \le Z^\zeta + C$.

## Main declarations

* `Papers.arxiv_2211_17116.policyInterMat`, `Papers.arxiv_2211_17116.IsPolicyDecay`,
  `Papers.arxiv_2211_17116.IsPolicySigmaRegular`, `Papers.arxiv_2211_17116.DeltaDecayPolicy`,
  `Papers.arxiv_2211_17116.IsKappaHopPolicy`: policy interaction matrix $Z^\zeta$, decay and
  $\sigma$-regular policy classes $\Delta_{\nu,\mu,\sigma}$, and $\kappa$-hop localized policies.
* `Papers.arxiv_2211_17116.qInterMat`, `Papers.arxiv_2211_17116.IsQDecay`,
  `Papers.arxiv_2211_17116.valueInterMat`, `Papers.arxiv_2211_17116.truncatedQ`,
  `Papers.arxiv_2211_17116.truncatedQ_error`: $Q$-function and value interaction matrices
  $Z^{\mathbf{Q}}, Z^{\mathbf{V}}$, $\beta$-hop truncated $Q$-functions $\hat{Q}_i$, and the
  truncation error bound $\nu / (\beta + 1)^\mu$.
* `Papers.arxiv_2211_17116.NetworkMDP.transTVMat`, `Papers.arxiv_2211_17116.chainInterMat`,
  `Papers.arxiv_2211_17116.abs_expect_markovChain_sub_le`,
  `Papers.arxiv_2211_17116.pmfTvDist_markovChain_map_le`,
  `Papers.arxiv_2211_17116.NetworkMDP.inducedTransInterMat_le`: transition interaction matrix $C$,
  product Markov chain matrix $C^z$, multi-step sensitivity inequalities, and $C^z \le Z^\zeta + C$.

## Source correspondence

Corresponds to `0-main.tex` (`arXiv:2211.17116v1`):

* Section 2.3: `policyInterMat`, `DeltaDecayPolicy`, `qInterMat`,
  `truncatedQ` (`\eqref{eq:truncated_q_def}`),
  `truncatedQ_error`.
* Section 3: `IsKappaHopPolicy`,
  `NetworkMDP.transTVMat` (`\eqref{def:C_mat_tv}`).
* Appendix C: `pmfTvDist_markovChain_map_le`,
  `abs_expect_markovChain_sub_le`,
  `NetworkMDP.inducedTransInterMat_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Matrix
open Finset ProbabilityTheory

namespace Papers.arxiv_2211_17116

section PoliciesAndQDecay

/-- Policy interaction matrix $Z^\zeta_{ij} = \max_{s_{-j}} \max_{s_j, s_j'}
\mathrm{TV}(\zeta_i(\cdot \mid s_j, s_{-j}), \zeta_i(\cdot \mid s'_j, s_{-j}))$
(`def:mu_decay_policy`). -/
noncomputable def policyInterMat {V : Type*} {S A : V → Type*} [∀ i, Fintype (A i)]
    (ζ : Policy V S A) : Matrix V V ℝ := fun i j ↦
  sSup {r : ℝ | ∃ s s' : JointState S, (∀ k, k ≠ j → s k = s' k) ∧
    r = pmfTvDist (ζ i s) (ζ i s')}

lemma policyInterMat_def {V : Type*} {S A : V → Type*} [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (i j : V) :
    policyInterMat ζ i j = sSup {r : ℝ | ∃ s s' : JointState S,
      (∀ k, k ≠ j → s k = s' k) ∧ r = pmfTvDist (ζ i s) (ζ i s')} :=
  rfl

lemma policyInterMat_nonneg {V : Type*} {S A : V → Type*} [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (i j : V) : 0 ≤ policyInterMat ζ i j :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ pmfTvDist_nonneg _ _

lemma policyInterMat_le_one {V : Type*} {S A : V → Type*} [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (i j : V) : policyInterMat ζ i j ≤ 1 :=
  Real.sSup_le (fun _ ⟨s, s', _, hr⟩ ↦ hr ▸ pmfTvDist_le_one (ζ i s) (ζ i s')) zero_le_one

lemma pmfTvDist_le_policyInterMat {V : Type*} {S A : V → Type*} [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (i j : V) {s s' : JointState S} (heq : ∀ k, k ≠ j → s k = s' k) :
    pmfTvDist (ζ i s) (ζ i s') ≤ policyInterMat ζ i j :=
  le_csSup ⟨1, fun _ ⟨t, t', _, hr⟩ ↦ hr ▸ pmfTvDist_le_one (ζ i t) (ζ i t')⟩
    ⟨s, s', heq, rfl⟩

lemma policyInterMat_le_of_forall {V : Type*} {S A : V → Type*} [∀ i, Fintype (A i)]
    (ζ : Policy V S A) (i j : V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s s' : JointState S, (∀ k, k ≠ j → s k = s' k) → pmfTvDist (ζ i s) (ζ i s') ≤ b) :
    policyInterMat ζ i j ≤ b :=
  Real.sSup_le (fun _ ⟨s, s', heq, hr⟩ ↦ hr ▸ h s s' heq) hb

/-- A policy $\zeta$ is $(\nu, \mu)$-decay if its interaction matrix `policyInterMat ζ` is a
$(\nu, \mu)$-decay matrix with respect to `G`. -/
def IsPolicyDecay {V : Type*} (G : SimpleGraph V) [Fintype V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (ν μ : ℝ) (ζ : Policy V S A) : Prop :=
  IsDecayMatrix G ν μ (policyInterMat ζ)

lemma isPolicyDecay_def {V : Type*} (G : SimpleGraph V) [Fintype V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (ν μ : ℝ) (ζ : Policy V S A) :
    IsPolicyDecay G ν μ ζ = IsDecayMatrix G ν μ (policyInterMat ζ) :=
  rfl

/-- A joint policy $\zeta$ is $\sigma$-regular if each local distribution $\zeta_i(\cdot \mid s)$
is $\sigma$-regular (`def:sigma_regular`). -/
def IsPolicySigmaRegular {V : Type*} {S A : V → Type*} (σ : ℝ) (ζ : Policy V S A) : Prop :=
  ∀ i : V, ∀ s : JointState S, IsSigmaRegular σ (ζ i s)

lemma isPolicySigmaRegular_def {V : Type*} {S A : V → Type*} (σ : ℝ) (ζ : Policy V S A) :
    IsPolicySigmaRegular σ ζ = ∀ i : V, ∀ s : JointState S, IsSigmaRegular σ (ζ i s) :=
  rfl

lemma IsPolicySigmaRegular.mono {V : Type*} {S A : V → Type*} {σ σ' : ℝ} {ζ : Policy V S A}
    (hσ : σ ≤ σ') (hζ : IsPolicySigmaRegular σ ζ) : IsPolicySigmaRegular σ' ζ :=
  fun i s ↦ (hζ i s).mono hσ

/-- The policy class $\Delta_{\nu, \mu, \sigma}$ of $(\nu, \mu)$-decay and $\sigma$-regular
joint policies. -/
def DeltaDecayPolicy {V : Type*} (G : SimpleGraph V) [Fintype V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (ν μ σ : ℝ) (ζ : Policy V S A) : Prop :=
  IsPolicyDecay G ν μ ζ ∧ IsPolicySigmaRegular σ ζ

lemma deltaDecayPolicy_def {V : Type*} (G : SimpleGraph V) [Fintype V] {S A : V → Type*}
    [∀ i, Fintype (A i)] (ν μ σ : ℝ) (ζ : Policy V S A) :
    DeltaDecayPolicy G ν μ σ ζ = (IsPolicyDecay G ν μ ζ ∧ IsPolicySigmaRegular σ ζ) :=
  rfl

/-- $\kappa$-hop localized policy (`def:kappa-hop`): $\zeta_i(\cdot \mid s)$ depends only on
$s_{\mathcal{N}_i^\kappa}$. -/
def IsKappaHopPolicy {V : Type*} (G : SimpleGraph V) {S A : V → Type*}
    (κ : ℕ) (ζ : Policy V S A) : Prop :=
  ∀ i : V, ∀ s s' : JointState S, (∀ j ∈ hopNhd G κ i, s j = s' j) → ζ i s = ζ i s'

lemma isKappaHopPolicy_def {V : Type*} (G : SimpleGraph V) {S A : V → Type*}
    (κ : ℕ) (ζ : Policy V S A) :
    IsKappaHopPolicy G κ ζ =
      ∀ i : V, ∀ s s' : JointState S, (∀ j ∈ hopNhd G κ i, s j = s' j) → ζ i s = ζ i s' :=
  rfl

lemma IsKappaHopPolicy.policyInterMat_eq_zero {V : Type*} {G : SimpleGraph V} {S A : V → Type*}
    [∀ i, Fintype (A i)] {κ : ℕ} {ζ : Policy V S A} (hζ : IsKappaHopPolicy G κ ζ)
    {i j : V} (hj : j ∉ hopNhd G κ i) : policyInterMat ζ i j = 0 := by
  refine le_antisymm ?_ (policyInterMat_nonneg ζ i j)
  refine policyInterMat_le_of_forall ζ i j le_rfl fun s s' heq ↦ ?_
  have hloc : ζ i s = ζ i s' := hζ i s s' fun k hk ↦ heq k (fun hkj ↦ hj (hkj ▸ hk))
  rw [hloc, pmfTvDist_self]

lemma IsKappaHopPolicy.isDecayMatrix_policyInterMat {V : Type*} {G : SimpleGraph V} [Fintype V]
    {S A : V → Type*} [∀ i, Fintype (A i)] {κ : ℕ} {ζ : Policy V S A}
    (hζ : IsKappaHopPolicy G κ ζ) {μ : ℝ} (hμ : 0 < μ) :
    IsDecayMatrix G ((Fintype.card V : ℝ) * ((κ : ℝ) + 1) ^ μ) μ (policyInterMat ζ) := by
  refine ⟨by positivity, hμ, policyInterMat_nonneg ζ, fun i j hnr ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · exact hζ.policyInterMat_eq_zero fun hj ↦ hnr (reachable_of_mem_hopNhd hj)
  · refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    by_cases hj : j ∈ hopNhd G κ i
    · have hd : (G.dist i j : ℝ) + 1 ≤ (κ : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (dist_le_of_mem_hopNhd hj)
      calc policyInterMat ζ i j * ((G.dist i j : ℝ) + 1) ^ μ
          ≤ 1 * ((κ : ℝ) + 1) ^ μ :=
            mul_le_mul (policyInterMat_le_one ζ i j)
              (Real.rpow_le_rpow (by positivity) hd hμ.le)
              (Real.rpow_nonneg (by positivity) _) zero_le_one
        _ = ((κ : ℝ) + 1) ^ μ := one_mul _
    · rw [hζ.policyInterMat_eq_zero hj, zero_mul]
      positivity
  · refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    by_cases hj : j ∈ hopNhd G κ i
    · have hd : (G.dist i j : ℝ) + 1 ≤ (κ : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (dist_le_of_mem_hopNhd hj)
      calc policyInterMat ζ i j * ((G.dist i j : ℝ) + 1) ^ μ
          ≤ 1 * ((κ : ℝ) + 1) ^ μ :=
            mul_le_mul (policyInterMat_le_one ζ i j)
              (Real.rpow_le_rpow (by positivity) hd hμ.le)
              (Real.rpow_nonneg (by positivity) _) zero_le_one
        _ = ((κ : ℝ) + 1) ^ μ := one_mul _
    · rw [hζ.policyInterMat_eq_zero hj, zero_mul]
      positivity

/-- Local $Q$-function interaction matrix (`def:Z_Q`):
$Z^{\mathbf{Q}}_{ij} = \max_{s_{-j}, a_{-j}} \max_{s_j, a_j, s'_j, a'_j}
|Q_i(s_j, a_j, s_{-j}, a_{-j}) - Q_i(s'_j, a'_j, s_{-j}, a_{-j})|$. -/
noncomputable def qInterMat {V : Type*} {S A : V → Type*}
    (Q : V → JointState S → JointAction A → ℝ) : Matrix V V ℝ := fun i j ↦
  sSup {r : ℝ | ∃ (s s' : JointState S) (a a' : JointAction A),
    (∀ k, k ≠ j → s k = s' k ∧ a k = a' k) ∧ r = |Q i s a - Q i s' a'|}

lemma qInterMat_def {V : Type*} {S A : V → Type*}
    (Q : V → JointState S → JointAction A → ℝ) (i j : V) :
    qInterMat Q i j = sSup {r : ℝ | ∃ (s s' : JointState S) (a a' : JointAction A),
      (∀ k, k ≠ j → s k = s' k ∧ a k = a' k) ∧ r = |Q i s a - Q i s' a'|} :=
  rfl

lemma qInterMat_nonneg {V : Type*} {S A : V → Type*}
    (Q : V → JointState S → JointAction A → ℝ) (i j : V) :
    0 ≤ qInterMat Q i j :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

lemma abs_sub_le_qInterMat {V : Type*} [Finite V] {S A : V → Type*}
    [∀ i, Finite (S i)] [∀ i, Finite (A i)]
    (Q : V → JointState S → JointAction A → ℝ) (i j : V)
    {s s' : JointState S} {a a' : JointAction A}
    (heq : ∀ k, k ≠ j → s k = s' k ∧ a k = a' k) :
    |Q i s a - Q i s' a'| ≤ qInterMat Q i j := by
  have hfin : {r : ℝ | ∃ (s s' : JointState S) (a a' : JointAction A),
      (∀ k, k ≠ j → s k = s' k ∧ a k = a' k) ∧ r = |Q i s a - Q i s' a'|}.Finite := by
    refine Set.Finite.subset (Set.finite_range fun x :
        (JointState S × JointState S) × (JointAction A × JointAction A) ↦
        |Q i x.1.1 x.2.1 - Q i x.1.2 x.2.2|) ?_
    rintro _ ⟨t, t', b, b', _, rfl⟩
    exact ⟨((t, t'), (b, b')), rfl⟩
  exact le_csSup hfin.bddAbove ⟨s, s', a, a', heq, rfl⟩

lemma qInterMat_le_of_forall {V : Type*} {S A : V → Type*}
    (Q : V → JointState S → JointAction A → ℝ) (i j : V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (s s' : JointState S) (a a' : JointAction A),
      (∀ k, k ≠ j → s k = s' k ∧ a k = a' k) → |Q i s a - Q i s' a'| ≤ b) :
    qInterMat Q i j ≤ b :=
  Real.sSup_le (fun _ ⟨s, s', a, a', heq, hr⟩ ↦ hr ▸ h s s' a a' heq) hb

/-- A tuple of local $Q$-functions $\mathbf{Q} = \{Q_i\}_{i \in V}$ is $(\nu, \mu)$-decay if
`qInterMat Q` is a $(\nu, \mu)$-decay matrix with respect to `G`. -/
def IsQDecay {V : Type*} (G : SimpleGraph V) [Fintype V] {S A : V → Type*}
    (ν μ : ℝ) (Q : V → JointState S → JointAction A → ℝ) : Prop :=
  IsDecayMatrix G ν μ (qInterMat Q)

lemma isQDecay_def {V : Type*} (G : SimpleGraph V) [Fintype V] {S A : V → Type*}
    (ν μ : ℝ) (Q : V → JointState S → JointAction A → ℝ) :
    IsQDecay G ν μ Q = IsDecayMatrix G ν μ (qInterMat Q) :=
  rfl

/-- Local value-function interaction matrix (`eq:interact_V_proof_pi_Q`):
$Z^{\mathbf{V}}_{ij} = \sup_{s_{-j}} \sup_{s_j, s'_j}
|V_i(s_j, s_{-j}) - V_i(s'_j, s_{-j})|$. -/
noncomputable def valueInterMat {V : Type*} {S : V → Type*}
    (v : V → JointState S → ℝ) : Matrix V V ℝ := fun i j ↦
  sSup {r : ℝ | ∃ s s' : JointState S, (∀ k, k ≠ j → s k = s' k) ∧ r = |v i s - v i s'|}

lemma valueInterMat_def {V : Type*} {S : V → Type*}
    (v : V → JointState S → ℝ) (i j : V) :
    valueInterMat v i j = sSup {r : ℝ | ∃ s s' : JointState S,
      (∀ k, k ≠ j → s k = s' k) ∧ r = |v i s - v i s'|} :=
  rfl

lemma valueInterMat_nonneg {V : Type*} {S : V → Type*}
    (v : V → JointState S → ℝ) (i j : V) : 0 ≤ valueInterMat v i j :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

lemma abs_sub_le_valueInterMat {V : Type*} [Finite V] {S : V → Type*} [∀ i, Finite (S i)]
    (v : V → JointState S → ℝ) (i j : V) {s s' : JointState S}
    (heq : ∀ k, k ≠ j → s k = s' k) : |v i s - v i s'| ≤ valueInterMat v i j := by
  have hfin : {r : ℝ | ∃ s s' : JointState S,
      (∀ k, k ≠ j → s k = s' k) ∧ r = |v i s - v i s'|}.Finite := by
    refine Set.Finite.subset (Set.finite_range fun x : JointState S × JointState S ↦
      |v i x.1 - v i x.2|) ?_
    rintro _ ⟨t, t', _, rfl⟩
    exact ⟨(t, t'), rfl⟩
  exact le_csSup hfin.bddAbove ⟨s, s', heq, rfl⟩

lemma valueInterMat_le_of_forall {V : Type*} {S : V → Type*}
    (v : V → JointState S → ℝ) (i j : V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ s s' : JointState S, (∀ k, k ≠ j → s k = s' k) → |v i s - v i s'| ≤ b) :
    valueInterMat v i j ≤ b :=
  Real.sSup_le (fun _ ⟨s, s', heq, hr⟩ ↦ hr ▸ h s s' heq) hb

/-- Telescoping bound across sites outside a subset `J : Finset V` for a local $Q$-function:
if `(s, a)` and `(s', a')` agree on `J`, then $|Q_i(s, a) - Q_i(s', a')| \le \sum_{j \notin J}
Z^{\mathbf{Q}}_{ij}$. -/
lemma abs_sub_q_le_sum_notMem {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Finite (S i)] [∀ i, Finite (A i)]
    (Q : V → JointState S → JointAction A → ℝ) (i : V)
    {J : Finset V} {s s' : JointState S} {a a' : JointAction A}
    (hagree : ∀ k ∈ J, s k = s' k ∧ a k = a' k) :
    |Q i s a - Q i s' a'| ≤ ∑ j ∈ Jᶜ, qInterMat Q i j := by
  let g : (∀ k : V, S k × A k) → ℝ := fun z ↦ Q i (fun k ↦ (z k).1) (fun k ↦ (z k).2)
  let z : ∀ k : V, S k × A k := fun k ↦ (s k, a k)
  let z' : ∀ k : V, S k × A k := fun k ↦ (s' k, a' k)
  have hsp : spliceConfig Jᶜ z z' = z := by
    refine funext fun k ↦ ?_
    by_cases hk : k ∈ Jᶜ
    · rw [spliceConfig_of_mem hk]
    · have hkJ : k ∈ J := Finset.notMem_compl.mp hk
      rw [spliceConfig_of_notMem hk]
      exact Prod.ext (hagree k hkJ).1.symm (hagree k hkJ).2.symm
  have hsite := abs_spliceConfig_sub_le_sum_of_single_site
    (g := g) (b := fun j ↦ qInterMat Q i j) (fun j w w' hne ↦ by
      refine abs_sub_le_qInterMat Q i j (s := fun k ↦ (w k).1) (s' := fun k ↦ (w' k).1)
        (a := fun k ↦ (w k).2) (a' := fun k ↦ (w' k).2) fun k hk ↦ ?_
      have hwk := hne k hk
      exact ⟨congrArg Prod.fst hwk, congrArg Prod.snd hwk⟩)
    Jᶜ z z'
  simpa only [hsp, g, z, z'] using hsite

/-- If $\mathbf{Q}$ is $(\nu, \mu)$-decay and $(s, a)$ agrees with $(s', a')$ on
$\mathcal{N}_i^\beta$, then $|Q_i(s, a) - Q_i(s', a')| \le \frac{\nu}{(\beta + 1)^\mu}$. -/
lemma IsQDecay.abs_sub_le_of_eqOn_hopNhd {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S A : V → Type*} [∀ i, Finite (S i)] [∀ i, Finite (A i)]
    {ν μ : ℝ} {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν μ Q)
    (i : V) (β : ℕ) {s s' : JointState S} {a a' : JointAction A}
    (hagree : ∀ k ∈ hopNhd G β i, s k = s' k ∧ a k = a' k) :
    |Q i s a - Q i s' a'| ≤ ν / ((β : ℝ) + 1) ^ μ := by
  classical
  let J : Finset V := Finset.univ.filter (fun k : V ↦ k ∈ hopNhd G β i)
  have h1 := abs_sub_q_le_sum_notMem Q i (J := J) fun k hk ↦
    hagree k (Finset.mem_filter.mp hk).2
  have hcomp : Jᶜ = Finset.univ.filter (fun k : V ↦ k ∉ hopNhd G β i) := by
    ext k
    simp [J]
  rw [hcomp] at h1
  exact h1.trans (hQ.sum_notMem_hopNhd_le i β)

/-- Truncated local $Q$-function (`eq:truncated_q_def`) formed by convex averaging of $Q_i$ over
completions matching $(s, a)$ on $\mathcal{N}_i^\beta$. -/
noncomputable def truncatedQ {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (G : SimpleGraph V) (β : ℕ) (i : V)
    (w : (JointState S × JointAction A) → (JointState S × JointAction A) → ℝ)
    (Q : V → JointState S → JointAction A → ℝ)
    (s : JointState S) (a : JointAction A) : ℝ :=
  ∑ p : JointState S × JointAction A,
    {p : JointState S × JointAction A |
      ∀ j ∈ hopNhd G β i, p.1 j = s j ∧ p.2 j = a j}.indicator
      (fun p ↦ w (s, a) p * Q i p.1 p.2) p

lemma truncatedQ_def {V : Type*} [Fintype V] [DecidableEq V] {S A : V → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (G : SimpleGraph V) (β : ℕ) (i : V)
    (w : (JointState S × JointAction A) → (JointState S × JointAction A) → ℝ)
    (Q : V → JointState S → JointAction A → ℝ)
    (s : JointState S) (a : JointAction A) :
    truncatedQ G β i w Q s a = ∑ p : JointState S × JointAction A,
      {p : JointState S × JointAction A |
        ∀ j ∈ hopNhd G β i, p.1 j = s j ∧ p.2 j = a j}.indicator
        (fun p ↦ w (s, a) p * Q i p.1 p.2) p :=
  rfl

/-- Truncation error bound (`prop:truncated_q_error`):
$|Q_i(s, a) - \hat{Q}_i(s_{\mathcal{N}_i^\beta}, a_{\mathcal{N}_i^\beta})| \le
\frac{\nu}{(\beta + 1)^\mu}$. -/
theorem truncatedQ_error {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    {ν μ : ℝ} {Q : V → JointState S → JointAction A → ℝ} (hQ : IsQDecay G ν μ Q)
    (i : V) (β : ℕ)
    (w : (JointState S × JointAction A) → (JointState S × JointAction A) → ℝ)
    (hw_nn : ∀ s a p, (∀ j ∈ hopNhd G β i, p.1 j = s j ∧ p.2 j = a j) → 0 ≤ w (s, a) p)
    (hw_sum : ∀ s a,
      ∑ p : JointState S × JointAction A,
        {p : JointState S × JointAction A |
          ∀ j ∈ hopNhd G β i, p.1 j = s j ∧ p.2 j = a j}.indicator (w (s, a)) p = 1)
    (s : JointState S) (a : JointAction A) :
    |Q i s a - truncatedQ G β i w Q s a| ≤ ν / ((β : ℝ) + 1) ^ μ := by
  classical
  rw [truncatedQ_def]
  set M : Set (JointState S × JointAction A) :=
    {p | ∀ j ∈ hopNhd G β i, p.1 j = s j ∧ p.2 j = a j}
  have hrepr : Q i s a -
      ∑ p : JointState S × JointAction A,
        M.indicator (fun p ↦ w (s, a) p * Q i p.1 p.2) p =
      ∑ p : JointState S × JointAction A,
        M.indicator (fun p ↦ w (s, a) p * (Q i s a - Q i p.1 p.2)) p := by
    have hq1 : Q i s a = ∑ p : JointState S × JointAction A,
        M.indicator (fun p ↦ w (s, a) p * Q i s a) p := by
      calc Q i s a = (∑ p : JointState S × JointAction A, M.indicator (w (s, a)) p) * Q i s a := by
            rw [hw_sum s a, one_mul]
        _ = ∑ p : JointState S × JointAction A,
            M.indicator (fun p ↦ w (s, a) p * Q i s a) p := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            by_cases hp : p ∈ M <;> simp [hp]
    conv_lhs => rw [hq1]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ M <;> simp [hp, mul_sub]
  rw [hrepr]
  calc |∑ p : JointState S × JointAction A,
          M.indicator (fun p ↦ w (s, a) p * (Q i s a - Q i p.1 p.2)) p|
      ≤ ∑ p : JointState S × JointAction A,
          |M.indicator (fun p ↦ w (s, a) p * (Q i s a - Q i p.1 p.2)) p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p : JointState S × JointAction A,
          M.indicator (fun p ↦ w (s, a) p * (ν / ((β : ℝ) + 1) ^ μ)) p := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        by_cases hp : p ∈ M
        · simp only [Set.indicator_of_mem hp, abs_mul, abs_of_nonneg (hw_nn s a p hp)]
          exact mul_le_mul_of_nonneg_left
            (hQ.abs_sub_le_of_eqOn_hopNhd i β fun k hk ↦ ⟨(hp k hk).1.symm, (hp k hk).2.symm⟩)
            (hw_nn s a p hp)
        · simp [hp]
    _ = ν / ((β : ℝ) + 1) ^ μ := by
        have hfact : (∑ p : JointState S × JointAction A,
              M.indicator (fun p ↦ w (s, a) p * (ν / ((β : ℝ) + 1) ^ μ)) p) =
            (∑ p : JointState S × JointAction A, M.indicator (w (s, a)) p) *
              (ν / ((β : ℝ) + 1) ^ μ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          by_cases hp : p ∈ M <;> simp [hp]
        rw [hfact, hw_sum s a, one_mul]

end PoliciesAndQDecay

section NetworkTransitionDecay

/-- Network transition total-variation interaction matrix $C \in \mathbb{R}^{V \times V}$
(`def:C_mat_tv`). -/
noncomputable def NetworkMDP.transTVMat {V : Type*} {G : SimpleGraph V} {S A : V → Type*}
    [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) : Matrix V V ℝ := fun i j ↦
  @ite _ (j ∉ closedNhd G i) (Classical.propDecidable _) 0
    (@ite _ (j = i) (Classical.propDecidable _)
      (sSup {r : ℝ | ∃ (s s' : JointState S) (a a' : A i),
        (∀ k, k ≠ i → s k = s' k) ∧ r = pmfTvDist (M.trans i s a) (M.trans i s' a')})
      (sSup {r : ℝ | ∃ (s s' : JointState S) (a : A i),
        (∀ k, k ≠ j → s k = s' k) ∧ r = pmfTvDist (M.trans i s a) (M.trans i s' a)}))

lemma NetworkMDP.transTVMat_def {V : Type*} {G : SimpleGraph V} {S A : V → Type*}
    [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) (i j : V) :
    M.transTVMat i j =
      @ite _ (j ∉ closedNhd G i) (Classical.propDecidable _) 0
        (@ite _ (j = i) (Classical.propDecidable _)
          (sSup {r : ℝ | ∃ (s s' : JointState S) (a a' : A i),
            (∀ k, k ≠ i → s k = s' k) ∧ r = pmfTvDist (M.trans i s a) (M.trans i s' a')})
          (sSup {r : ℝ | ∃ (s s' : JointState S) (a : A i),
            (∀ k, k ≠ j → s k = s' k) ∧ r = pmfTvDist (M.trans i s a) (M.trans i s' a)})) :=
  rfl

lemma NetworkMDP.transTVMat_nonneg {V : Type*} {G : SimpleGraph V} {S A : V → Type*}
    [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) (i j : V) : 0 ≤ M.transTVMat i j := by
  rw [NetworkMDP.transTVMat_def]
  split_ifs
  · exact Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ pmfTvDist_nonneg _ _
  · exact Real.sSup_nonneg fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ pmfTvDist_nonneg _ _
  · exact le_rfl

lemma NetworkMDP.transTVMat_le_one {V : Type*} {G : SimpleGraph V} {S A : V → Type*}
    [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) (i j : V) : M.transTVMat i j ≤ 1 := by
  rw [NetworkMDP.transTVMat_def]
  split_ifs
  · exact Real.sSup_le (fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ pmfTvDist_le_one _ _) zero_le_one
  · exact Real.sSup_le (fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ pmfTvDist_le_one _ _) zero_le_one
  · exact zero_le_one

lemma NetworkMDP.transTVMat_eq_zero_of_notMem {V : Type*} {G : SimpleGraph V} {S A : V → Type*}
    [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) {i j : V} (hj : j ∉ closedNhd G i) :
    M.transTVMat i j = 0 := by
  rw [NetworkMDP.transTVMat_def]
  split_ifs
  rfl

lemma NetworkMDP.pmfTvDist_trans_le_transTVMat_local {V : Type*} {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) (i j : V)
    {s s' : JointState S} (heq : ∀ k, k ≠ j → s k = s' k) {a a' : A i}
    (ha : j ≠ i → a = a') :
    pmfTvDist (M.trans i s a) (M.trans i s' a') ≤ M.transTVMat i j := by
  rw [NetworkMDP.transTVMat_def]
  split_ifs with h1 h2
  · subst h2
    refine le_csSup ⟨1, fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr ▸ pmfTvDist_le_one _ _⟩ ?_
    exact ⟨s, s', a, a', heq, rfl⟩
  · rw [ha h2]
    refine le_csSup ⟨1, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ pmfTvDist_le_one _ _⟩ ?_
    exact ⟨s, s', a', heq, rfl⟩
  · have hji : j ≠ i := fun hij ↦ h1 (hij ▸ self_mem_closedNhd G i)
    have hlocal : ∀ k ∈ closedNhd G i, s k = s' k := fun k hk ↦ heq k (fun hkj ↦ h1 (hkj ▸ hk))
    rw [ha hji, M.trans_local i s s' a' hlocal, pmfTvDist_self]

lemma NetworkMDP.pmfTvDist_trans_le_transTVMat {V : Type*} {G : SimpleGraph V} {S A : V → Type*}
    [∀ i, Fintype (S i)] (M : NetworkMDP V G S A) (i j : V)
    {s s' : JointState S} {a a' : JointAction A}
    (heq : ∀ k, k ≠ j → s k = s' k ∧ a k = a' k) :
    pmfTvDist (M.trans i s (a i)) (M.trans i s' (a' i)) ≤ M.transTVMat i j :=
  M.pmfTvDist_trans_le_transTVMat_local i j (fun k hk ↦ (heq k hk).1)
    (fun hji ↦ (heq i hji.symm).2)

/-- Product Markov-chain transition interaction matrix $C^z$ (`lem:markov_chain_exp_decay`). -/
noncomputable def chainInterMat {V : Type*} {Z : V → Type*} [∀ i, Fintype (Z i)]
    (P : ∀ i : V, (∀ k : V, Z k) → PMF (Z i)) : Matrix V V ℝ := fun i j ↦
  sSup {r : ℝ | ∃ z z' : (∀ k : V, Z k), (∀ k, k ≠ j → z k = z' k) ∧
    r = pmfTvDist (P i z) (P i z')}

lemma chainInterMat_def {V : Type*} {Z : V → Type*} [∀ i, Fintype (Z i)]
    (P : ∀ i : V, (∀ k : V, Z k) → PMF (Z i)) (i j : V) :
    chainInterMat P i j =
      sSup {r : ℝ | ∃ z z' : (∀ k : V, Z k), (∀ k, k ≠ j → z k = z' k) ∧
        r = pmfTvDist (P i z) (P i z')} :=
  rfl

lemma chainInterMat_nonneg {V : Type*} {Z : V → Type*} [∀ i, Fintype (Z i)]
    (P : ∀ i : V, (∀ k : V, Z k) → PMF (Z i)) (i j : V) : 0 ≤ chainInterMat P i j :=
  Real.sSup_nonneg fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ pmfTvDist_nonneg _ _

lemma pmfTvDist_le_chainInterMat {V : Type*} {Z : V → Type*} [∀ i, Fintype (Z i)]
    (P : ∀ i : V, (∀ k : V, Z k) → PMF (Z i)) (i j : V)
    {z z' : (∀ k : V, Z k)} (heq : ∀ k, k ≠ j → z k = z' k) :
    pmfTvDist (P i z) (P i z') ≤ chainInterMat P i j :=
  le_csSup ⟨1, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ pmfTvDist_le_one _ _⟩ ⟨z, z', heq, rfl⟩

lemma chainInterMat_le_of_forall {V : Type*} {Z : V → Type*} [∀ i, Fintype (Z i)]
    (P : ∀ i : V, (∀ k : V, Z k) → PMF (Z i)) (i j : V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z z' : (∀ k : V, Z k), (∀ k, k ≠ j → z k = z' k) → pmfTvDist (P i z) (P i z') ≤ b) :
    chainInterMat P i j ≤ b :=
  Real.sSup_le (fun _ ⟨z, z', heq, hr⟩ ↦ hr ▸ h z z' heq) hb

/-- Product Markov-chain expectation sensitivity (`lem:markov_chain_exp_decay` part (b)):
$|\mathbb{E}_{\pi_t}[f] - \mathbb{E}_{\pi'_t}[f]| \le
\sum_\ell [(C^z)^t e_j]_\ell \delta_\ell(f)$. -/
theorem abs_expect_markovChain_sub_le {V : Type*} [Fintype V] [DecidableEq V] {Z : V → Type*}
    [∀ i, Fintype (Z i)] (P : ∀ i : V, (∀ k : V, Z k) → PMF (Z i))
    (t : ℕ) (j : V) {z z' : (∀ k : V, Z k)} (heq : ∀ k, k ≠ j → z k = z' k)
    (f : (∀ k : V, Z k) → ℝ) {δ : V → ℝ} (hδ0 : ∀ ℓ, 0 ≤ δ ℓ)
    (hf : ∀ ℓ : V, ∀ w w' : (∀ k : V, Z k), (∀ k, k ≠ ℓ → w k = w' k) → |f w - f w'| ≤ δ ℓ) :
    |∑ x : ∀ k, Z k, (pmfStepPow (fun u ↦ prodPMF (fun i ↦ P i u)) t z x).toReal * f x -
        ∑ x : ∀ k, Z k, (pmfStepPow (fun u ↦ prodPMF (fun i ↦ P i u)) t z' x).toReal * f x| ≤
      ∑ ℓ : V, ((chainInterMat P ^ t) ℓ j) * δ ℓ := by
  induction t generalizing j z z' with
  | zero =>
    have hpow0 : ∀ u : ∀ k, Z k,
        ∑ x : ∀ k, Z k, (pmfStepPow (fun u ↦ prodPMF (fun i ↦ P i u)) 0 u x).toReal * f x =
          f u := fun u ↦ by
      classical
      simp [pmfStepPow_zero, PMF.pure_apply, apply_ite ENNReal.toReal]
    rw [hpow0 z, hpow0 z', pow_zero]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    exact hf j z z' heq
  | succ t ih =>
    let K : (∀ k : V, Z k) → PMF (∀ k : V, Z k) := fun u ↦ prodPMF (fun i ↦ P i u)
    rw [sum_pmfStepPow_succ' K t f z, sum_pmfStepPow_succ' K t f z']
    let g : (∀ k : V, Z k) → ℝ := fun u ↦ ∑ x : ∀ k, Z k, (pmfStepPow K t u x).toReal * f x
    let Δ : V → ℝ := fun ℓ ↦ ∑ m : V, ((chainInterMat P ^ t) m ℓ) * δ m
    have hΔ0 : ∀ ℓ, 0 ≤ Δ ℓ := fun ℓ ↦ Finset.sum_nonneg fun m _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg (chainInterMat_nonneg P) t m ℓ) (hδ0 m)
    have hprod := pmfTvDist_prodPMF_expect_le (fun i ↦ P i z) (fun i ↦ P i z') g hΔ0
      fun ℓ w w' hww' ↦ ih ℓ hww'
    calc |∑ u : ∀ k, Z k, (prodPMF (fun i ↦ P i z) u).toReal * g u -
            ∑ u : ∀ k, Z k, (prodPMF (fun i ↦ P i z') u).toReal * g u|
        ≤ ∑ ℓ : V, pmfTvDist (P ℓ z) (P ℓ z') * Δ ℓ := hprod
      _ ≤ ∑ ℓ : V, chainInterMat P ℓ j * Δ ℓ := by
          refine Finset.sum_le_sum fun ℓ _ ↦ mul_le_mul_of_nonneg_right ?_ (hΔ0 ℓ)
          exact pmfTvDist_le_chainInterMat P ℓ j heq
      _ = ∑ m : V, ((chainInterMat P ^ (t + 1)) m j) * δ m := by
          simp_rw [Δ, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [pow_succ, Matrix.mul_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Product Markov-chain single-coordinate TV bound (`lem:markov_chain_exp_decay` part (a)):
$\mathrm{TV}(\pi_{t, i}, \pi'_{t, i}) \le [(C^z)^t e_j]_i$. -/
theorem pmfTvDist_markovChain_map_le {V : Type*} [Fintype V] [DecidableEq V] {Z : V → Type*}
    [∀ i, Fintype (Z i)] (P : ∀ i : V, (∀ k : V, Z k) → PMF (Z i))
    (t : ℕ) (i j : V) {z z' : (∀ k : V, Z k)} (heq : ∀ k, k ≠ j → z k = z' k) :
    pmfTvDist ((pmfStepPow (fun u ↦ prodPMF (fun r ↦ P r u)) t z).map (fun x ↦ x i))
        ((pmfStepPow (fun u ↦ prodPMF (fun r ↦ P r u)) t z').map (fun x ↦ x i)) ≤
      (chainInterMat P ^ t) i j := by
  classical
  have : Nonempty (Z i) := ⟨z i⟩
  rw [pmfTvDist_eq_sup']
  refine Finset.sup'_le Finset.univ_nonempty _ fun E _ ↦ ?_
  let K : (∀ k : V, Z k) → PMF (∀ k : V, Z k) := fun u ↦ prodPMF (fun r ↦ P r u)
  let fE : (∀ k : V, Z k) → ℝ := fun x ↦ if x i ∈ E then 1 else 0
  have hsum_eq : ∀ u : ∀ k, Z k,
      ∑ y ∈ E, (((pmfStepPow K t u).map (fun x ↦ x i)) y).toReal =
        ∑ x : ∀ k, Z k, (pmfStepPow K t u x).toReal * fE x := by
    intro u
    have hpt : ∀ y : Z i, (((pmfStepPow K t u).map (fun x ↦ x i)) y).toReal =
        ∑ x : ∀ k, Z k, if x i = y then (pmfStepPow K t u x).toReal else 0 := by
      intro y
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _; simp]]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxy : y = x i
      · simp [hxy]
      · simp [hxy, Ne.symm hxy]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hxE : x i ∈ E <;> simp [fE, hxE]
  rw [Finset.sum_sub_distrib, hsum_eq z, hsum_eq z']
  let δE : V → ℝ := fun ℓ ↦ if ℓ = i then 1 else 0
  have hbound := abs_expect_markovChain_sub_le P t j heq fE (δ := δE)
    (fun ℓ ↦ by dsimp only [δE]; split_ifs <;> norm_num)
    (fun ℓ w w' hww' ↦ by
      dsimp only [fE, δE]
      by_cases hℓi : ℓ = i
      · subst hℓi
        simp only [↓reduceIte]
        split_ifs <;> norm_num
      · have hwi : w i = w' i := hww' i (Ne.symm hℓi)
        simp [hℓi, hwi])
  simpa [δE] using hbound

/-- Bounding the policy-induced transition interaction matrix (`lem:cij_mupolicy`):
$C^z_{ij} \le Z^\zeta_{ij} + C_{ij}$. -/
theorem NetworkMDP.inducedTransInterMat_le {V : Type*} {G : SimpleGraph V}
    {S A : V → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    (M : NetworkMDP V G S A) (ζ : Policy V S A) (i j : V) :
    chainInterMat (fun r s ↦ M.inducedLocalTrans ζ r s) i j ≤
      policyInterMat ζ i j + M.transTVMat i j := by
  refine chainInterMat_le_of_forall _ i j
    (add_nonneg (policyInterMat_nonneg ζ i j) (M.transTVMat_nonneg i j)) fun s s' heq ↦ ?_
  rw [M.inducedLocalTrans_def, M.inducedLocalTrans_def]
  have htri := pmfTvDist_triangle
    ((ζ i s).bind (M.trans i s)) ((ζ i s').bind (M.trans i s)) ((ζ i s').bind (M.trans i s'))
  have h1 : pmfTvDist ((ζ i s).bind (M.trans i s)) ((ζ i s').bind (M.trans i s)) ≤
      policyInterMat ζ i j :=
    (pmfTvDist_bind_left_le (ζ i s) (ζ i s') (M.trans i s)).trans
      (pmfTvDist_le_policyInterMat ζ i j heq)
  have h2 : pmfTvDist ((ζ i s').bind (M.trans i s)) ((ζ i s').bind (M.trans i s')) ≤
      M.transTVMat i j := by
    refine (pmfTvDist_bind_right_le (ζ i s') (M.trans i s) (M.trans i s')).trans ?_
    by_cases hj : j ∈ closedNhd G i
    · calc ∑ a_i : A i, (ζ i s' a_i).toReal * pmfTvDist (M.trans i s a_i) (M.trans i s' a_i)
          ≤ ∑ a_i : A i, (ζ i s' a_i).toReal * M.transTVMat i j := by
            refine Finset.sum_le_sum fun a_i _ ↦ mul_le_mul_of_nonneg_left ?_
              ENNReal.toReal_nonneg
            exact M.pmfTvDist_trans_le_transTVMat_local i j heq (fun _ ↦ rfl)
        _ = M.transTVMat i j := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    · have hloc : ∀ a_i : A i, M.trans i s a_i = M.trans i s' a_i := fun a_i ↦
        M.trans_local i s s' a_i fun k hk ↦ heq k (fun hkj ↦ hj (hkj ▸ hk))
      simp_rw [hloc, pmfTvDist_self, mul_zero, Finset.sum_const_zero]
      exact M.transTVMat_nonneg i j
  linarith

end NetworkTransitionDecay

end Papers.arxiv_2211_17116
