module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Joosten, Karl-Heinz Küfer, "Hidden
   Symmetries and Model Reduction in Markov Decision Processes: Explained and Applied to the
   Multi-period Newsvendor Problem", arXiv:2209.10295, https://arxiv.org/abs/2209.10295.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.Relabeling
public import PaperLib.Probability.Decision.MarkovDecisionProcess.VisibleSymmetry

/-!
# Hidden Symmetries and Policy Pullback for Countable-State MDPs

Formalization of the general hidden-symmetry reduction theory for countable-state infinite-horizon
discounted Markov decision processes (`ProbabilityTheory.CountableMDP`): bijective relabelings of
admissible state--action pairs without reward invariance, MDP equivalence combining relabeling and
policy-invariant reward shaping, hidden symmetries, optimal policy preservation under MDP
equivalence, optimal policy pullback and injectivity from quotient MDPs, simple-symmetry
simplification, and a concrete 2-state witness admitting no nontrivial visible symmetry yet
reducible to a 1-state quotient MDP via a hidden symmetry.

## Main declarations

- `Papers.arxiv_2209_10295.StateActionRelabeling`: bijective relabeling of admissible
  state--action pairs $(f, \{g_s\}_{s \in \mathcal{S}})$ with groupoid operations (`refl`,
  `symm`, `trans`), embedding `ofRelabeling` from full MDP relabelings, and admissible policy
  transport (`pullbackPolicy`, `pushforwardPolicy`).
- `Papers.arxiv_2209_10295.MdpEquivalence`,
  `Papers.arxiv_2209_10295.MdpEquivalence.toStateActionRelabeling`: four-case equivalence relation
  on countable-state MDPs combining relabeling and policy-invariant reward shaping, together with
  its induced state--action relabeling.
- `Papers.arxiv_2209_10295.HiddenSymmetry`: hidden symmetry `(M', sym)` of `M` consisting of an
  equivalent MDP `M'` equipped with a visible symmetry `sym : M'.VisibleSymmetry`.
- `Papers.arxiv_2209_10295.MdpEquivalence.isOptimalPolicy_pullbackPolicy_iff`,
  `Papers.arxiv_2209_10295.MdpEquivalence.optimalPolicyEquiv`: preservation and canonical
  bijection of optimal stationary policies between equivalent MDPs for $0 \le \gamma < 1$.
- `Papers.arxiv_2209_10295.HiddenSymmetry.pullbackPolicy`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.isAdmissiblePolicy_pullbackPolicy`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.isOptimalPolicy_pullbackPolicy`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.pullbackOptimalPolicy_injective`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.simplePullbackPolicy`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.isOptimalPolicy_simplePullbackPolicy`: policy pullback
  from the quotient MDP of a hidden symmetry to the original MDP, optimality preservation,
  injectivity on optimal quotient policies, and simplification when `sym` is simple.
- `Papers.arxiv_2209_10295.exists_hiddenSymmetry_nonVisible_witness`: explicit 2-state MDP on
  `(Bool, Bool)` having no nontrivial visible symmetry yet admitting a simple hidden symmetry
  collapsing the state space to a singleton with optimal pulled-back policy for all
  $0 \le \gamma < 1$.

## Source correspondence

Corresponds to Section 3 (`\label{section - hidden symmetries}`, lines 523--630) of
`sn-article.tex` (`arXiv:2209.10295`):
- `\label{definition - equivalente MDPs}` (Definition 3.1):
  `Papers.arxiv_2209_10295.StateActionRelabeling`,
  `Papers.arxiv_2209_10295.MdpEquivalence`,
  `Papers.arxiv_2209_10295.MdpEquivalence.toStateActionRelabeling`.
- Definition 3.2 (lines 560--563):
  `Papers.arxiv_2209_10295.HiddenSymmetry`.
- `\label{lemma - equivalent MDPs have relabbeling of Psi to Psi' such that optimal policies are
  preserved}` (Lemma 3.3):
  `Papers.arxiv_2209_10295.MdpEquivalence.isOptimalPolicy_pullbackPolicy_iff`,
  `Papers.arxiv_2209_10295.MdpEquivalence.optimalPolicyEquiv`.
- `\label{thm - hidden symmetry pullback of optimal policy}` (Theorem 3.4 & L627):
  `Papers.arxiv_2209_10295.HiddenSymmetry.pullbackPolicy`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.isAdmissiblePolicy_pullbackPolicy`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.isOptimalPolicy_pullbackPolicy`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.pullbackOptimalPolicy_injective`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.simplePullbackPolicy`,
  `Papers.arxiv_2209_10295.HiddenSymmetry.isOptimalPolicy_simplePullbackPolicy`.

## Formalization Notes

None.
-/

public section

noncomputable section

universe u v u' v' u'' v''

namespace Papers.arxiv_2209_10295

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.CountableMDP Set
open scoped BigOperators ENNReal NNReal Topology

section StateActionRelabelingDef

variable {S : Type u} {A : Type v} {S' : Type u'} {A' : Type v'}

/-- A bijective relabeling of admissible state--action pairs between countable-state MDPs `M`
and `M'`, consisting of a state bijection `stateEquiv : S ≃ S'` and statewise bijections
`actionEquiv` between admissible action fibers without requiring transition-reward invariance. -/
structure StateActionRelabeling (M : CountableMDP S A) (M' : CountableMDP S' A') where
  /-- Bijection $f : \mathcal{S} \xrightarrow{\sim} \mathcal{S}'$ between state spaces. -/
  stateEquiv : S ≃ S'
  /-- Statewise bijection $g_s : \mathcal{A}(s) \xrightarrow{\sim} \mathcal{A}'(f(s))$ between
  admissible action fibers. -/
  actionEquiv :
    ∀ s : S, {a : A // a ∈ M.admissible s} ≃ {a' : A' // a' ∈ M'.admissible (stateEquiv s)}

/-- Extensionality for `StateActionRelabeling` via equality of state bijections and underlying
action maps. -/
@[ext]
theorem StateActionRelabeling.ext {M : CountableMDP S A} {M' : CountableMDP S' A'}
    {h₁ h₂ : StateActionRelabeling M M'}
    (h_state : h₁.stateEquiv = h₂.stateEquiv)
    (h_action : ∀ (s : S) (a : {a : A // a ∈ M.admissible s}),
      (h₁.actionEquiv s a).1 = (h₂.actionEquiv s a).1) : h₁ = h₂ := by
  cases h₁ with | mk s₁ a₁ =>
  cases h₂ with | mk s₂ a₂ =>
  dsimp only at h_state h_action
  subst h_state
  have ha : a₁ = a₂ := funext fun s ↦ Equiv.ext fun x ↦ Subtype.ext (h_action s x)
  subst ha
  rfl

/-- Identity state--action relabeling on `M`. -/
def StateActionRelabeling.refl (M : CountableMDP S A) : StateActionRelabeling M M where
  stateEquiv := Equiv.refl S
  actionEquiv _ := Equiv.refl _

/-- State equivalence of the identity state--action relabeling. -/
@[simp, grind =]
lemma StateActionRelabeling.refl_stateEquiv (M : CountableMDP S A) :
    (StateActionRelabeling.refl M).stateEquiv = Equiv.refl S := by rfl

/-- Inverse state--action relabeling `M' → M` associated with `h : StateActionRelabeling M M'`. -/
def StateActionRelabeling.symm {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') : StateActionRelabeling M' M where
  stateEquiv := h.stateEquiv.symm
  actionEquiv s' :=
    (Equiv.subtypeEquivRight fun a' ↦ by rw [h.stateEquiv.apply_symm_apply s']).trans
      (h.actionEquiv (h.stateEquiv.symm s')).symm

/-- State equivalence of `h.symm`. -/
@[simp, grind =]
lemma StateActionRelabeling.symm_stateEquiv {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') : h.symm.stateEquiv = h.stateEquiv.symm := by rfl

/-- Value of `(h.symm.actionEquiv s' a').1` in terms of `h.actionEquiv`. -/
lemma StateActionRelabeling.symm_actionEquiv_val {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') (s' : S') (a' : {a' : A' // a' ∈ M'.admissible s'}) :
    (h.symm.actionEquiv s' a').1 =
      ((h.actionEquiv (h.stateEquiv.symm s')).symm
        ⟨a'.1, by rw [h.stateEquiv.apply_symm_apply s']; exact a'.2⟩).1 := by rfl

/-- Double inversion of a state--action relabeling recovers the original relabeling. -/
@[simp, grind =]
lemma StateActionRelabeling.symm_symm {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') : h.symm.symm = h := by
  ext s a
  · rfl
  · have hs : h.stateEquiv.symm (h.stateEquiv s) = s := h.stateEquiv.symm_apply_apply s
    have hsub :
        ∀ {s₁ s₂ : S} (heq : s₁ = s₂) {x₁ : {b : A // b ∈ M.admissible s₁}}
          {x₂ : {b : A // b ∈ M.admissible s₂}},
          x₁.1 = x₂.1 → (h.actionEquiv s₁ x₁).1 = (h.actionEquiv s₂ x₂).1 := by
      rintro _ _ rfl ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hval
      dsimp only at hval
      subst hval
      rfl
    change ((h.symm.actionEquiv (h.stateEquiv s)).symm ⟨a.1, _⟩).1 = (h.actionEquiv s a).1
    dsimp only [StateActionRelabeling.symm, Equiv.symm_trans_apply, Equiv.symm_symm]
    change (h.actionEquiv (h.stateEquiv.symm (h.stateEquiv s)) ⟨a.1, _⟩).1 =
      (h.actionEquiv s a).1
    exact hsub hs rfl

/-- Composition of state--action relabelings `M → M'` and `M' → M''`. -/
def StateActionRelabeling.trans {S'' : Type u''} {A'' : Type v''}
    {M : CountableMDP S A} {M' : CountableMDP S' A'} {M'' : CountableMDP S'' A''}
    (h₁ : StateActionRelabeling M M') (h₂ : StateActionRelabeling M' M'') :
    StateActionRelabeling M M'' where
  stateEquiv := h₁.stateEquiv.trans h₂.stateEquiv
  actionEquiv s := (h₁.actionEquiv s).trans (h₂.actionEquiv (h₁.stateEquiv s))

/-- Forget transition-reward invariance to view a full `CountableMDP.Relabeling` as a
`StateActionRelabeling`. -/
def StateActionRelabeling.ofRelabeling {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : M.Relabeling M') : StateActionRelabeling M M' where
  stateEquiv := h.stateEquiv
  actionEquiv := h.actionEquiv

/-- State equivalence of `StateActionRelabeling.ofRelabeling h`. -/
@[simp, grind =]
lemma StateActionRelabeling.ofRelabeling_stateEquiv {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : M.Relabeling M') : (StateActionRelabeling.ofRelabeling h).stateEquiv = h.stateEquiv := by
  rfl

/-- Action value of `StateActionRelabeling.ofRelabeling h`. -/
@[simp, grind =]
lemma StateActionRelabeling.ofRelabeling_actionEquiv_val {M : CountableMDP S A}
    {M' : CountableMDP S' A'} (h : M.Relabeling M') (s : S)
    (a : {a : A // a ∈ M.admissible s}) :
    ((StateActionRelabeling.ofRelabeling h).actionEquiv s a).1 = (h.actionEquiv s a).1 := by rfl

/-- Transport the codomain MDP of a state--action relabeling along `SameTransitionStructure`. -/
def StateActionRelabeling.ofSameTransitionRight
    {M : CountableMDP S A} {Mtilde M' : CountableMDP S' A'}
    (h : StateActionRelabeling M Mtilde) (hsame : Mtilde.SameTransitionStructure M') :
    StateActionRelabeling M M' where
  stateEquiv := h.stateEquiv
  actionEquiv s :=
    (h.actionEquiv s).trans
      (Equiv.subtypeEquivRight fun a' ↦ by rw [hsame.admissible_eq])

/-- Transport the domain MDP of a state--action relabeling along `SameTransitionStructure`. -/
def StateActionRelabeling.ofSameTransitionLeft
    {M Mtilde : CountableMDP S A} {M' : CountableMDP S' A'}
    (hsame : M.SameTransitionStructure Mtilde) (h : StateActionRelabeling Mtilde M') :
    StateActionRelabeling M M' where
  stateEquiv := h.stateEquiv
  actionEquiv s :=
    (Equiv.subtypeEquivRight fun a ↦ by rw [hsame.admissible_eq]).trans
      (h.actionEquiv s)

/-- Pull back a stationary policy `π' : S' → PMF A'` along `h : StateActionRelabeling M M'` to a
stationary policy on `M`, sending any zero-mass non-admissible branches to a chosen admissible
action of `M`. -/
def StateActionRelabeling.pullbackPolicy {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') (π' : S' → PMF A') (s : S) : PMF A :=
  (π' (h.stateEquiv s)).bind fun a' ↦
    @dite (PMF A) (a' ∈ M'.admissible (h.stateEquiv s)) (Classical.propDecidable _)
      (fun ha' ↦ PMF.pure ((h.actionEquiv s).symm ⟨a', ha'⟩).1)
      (fun _ ↦ PMF.pure (M.admissible_nonempty s).choose)

/-- Definitional unfolding of `StateActionRelabeling.pullbackPolicy`. -/
lemma StateActionRelabeling.pullbackPolicy_def {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') (π' : S' → PMF A') (s : S) :
    h.pullbackPolicy π' s =
      (π' (h.stateEquiv s)).bind fun a' ↦
        @dite (PMF A) (a' ∈ M'.admissible (h.stateEquiv s)) (Classical.propDecidable _)
          (fun ha' ↦ PMF.pure ((h.actionEquiv s).symm ⟨a', ha'⟩).1)
          (fun _ ↦ PMF.pure (M.admissible_nonempty s).choose) := by rfl

/-- Push forward a stationary policy `π : S → PMF A` along `h : StateActionRelabeling M M'` by
pulling it back along `h.symm`. -/
def StateActionRelabeling.pushforwardPolicy {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') (π : S → PMF A) : S' → PMF A' :=
  h.symm.pullbackPolicy π

/-- Definitional unfolding of `StateActionRelabeling.pushforwardPolicy`. -/
lemma StateActionRelabeling.pushforwardPolicy_def {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') (π : S → PMF A) :
    h.pushforwardPolicy π = h.symm.pullbackPolicy π := by rfl

/-- Every pulled-back policy `h.pullbackPolicy π'` is admissible for `M`. -/
lemma StateActionRelabeling.isAdmissiblePolicy_pullbackPolicy
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') (π' : S' → PMF A') :
    M.IsAdmissiblePolicy (h.pullbackPolicy π') := by
  rw [CountableMDP.isAdmissiblePolicy_iff]
  intro s a ha_nz
  have hmem : a ∈ (h.pullbackPolicy π' s).support := (PMF.mem_support_iff _ _).mpr ha_nz
  rw [h.pullbackPolicy_def, PMF.mem_support_bind_iff] at hmem
  rcases hmem with ⟨a', _, ha_branch⟩
  by_cases ha' : a' ∈ M'.admissible (h.stateEquiv s)
  · rw [dite_eq_left ha', PMF.mem_support_pure_iff] at ha_branch
    rw [ha_branch]
    exact ((h.actionEquiv s).symm ⟨a', ha'⟩).2
  · rw [dite_eq_right ha', PMF.mem_support_pure_iff] at ha_branch
    rw [ha_branch]
    exact (M.admissible_nonempty s).choose_spec

/-- Every pushed-forward policy `h.pushforwardPolicy π` is admissible for `M'`. -/
lemma StateActionRelabeling.isAdmissiblePolicy_pushforwardPolicy
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') (π : S → PMF A) :
    M'.IsAdmissiblePolicy (h.pushforwardPolicy π) :=
  h.symm.isAdmissiblePolicy_pullbackPolicy π

/-- Pointwise evaluation of `h.pullbackPolicy π'` on an admissible policy `π'` at an admissible
action `a ∈ M.admissible s`: $(\pi' \circ h)(s, a) = \pi'(g_s(a) \mid f(s))$. -/
lemma StateActionRelabeling.pullbackPolicy_apply_of_isAdmissible
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π')
    {s : S} {a : A} (ha : a ∈ M.admissible s) :
    h.pullbackPolicy π' s a = π' (h.stateEquiv s) (h.actionEquiv s ⟨a, ha⟩).1 := by
  classical
  rw [h.pullbackPolicy_def, PMF.bind_apply]
  let a'₀ : A' := (h.actionEquiv s ⟨a, ha⟩).1
  rw [tsum_eq_single a'₀]
  · rw [dite_eq_left (h.actionEquiv s ⟨a, ha⟩).2]
    have hsymm : ((h.actionEquiv s).symm ⟨a'₀, (h.actionEquiv s ⟨a, ha⟩).2⟩).1 = a :=
      congrArg Subtype.val ((h.actionEquiv s).symm_apply_apply ⟨a, ha⟩)
    rw [hsymm, PMF.pure_apply_self, mul_one]
  · intro a' hne
    by_cases ha' : a' ∈ M'.admissible (h.stateEquiv s)
    · rw [dite_eq_left ha', PMF.pure_apply]
      have hne_val : a ≠ ((h.actionEquiv s).symm ⟨a', ha'⟩).1 := fun heq ↦ hne <| by
        have hsub : (⟨a, ha⟩ : {x : A // x ∈ M.admissible s}) =
            (h.actionEquiv s).symm ⟨a', ha'⟩ := Subtype.ext heq
        exact congrArg Subtype.val ((h.actionEquiv s).eq_symm_apply.mp hsub).symm
      simp [hne_val]
    · simp [hπ'.apply_eq_zero ha']

/-- Pointwise evaluation of `h.pushforwardPolicy π` on an admissible policy `π` at an admissible
action `a' ∈ M'.admissible s'`. -/
lemma StateActionRelabeling.pushforwardPolicy_apply_of_isAdmissible
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π)
    {s' : S'} {a' : A'} (ha' : a' ∈ M'.admissible s') :
    h.pushforwardPolicy π s' a' = π (h.symm.stateEquiv s') (h.symm.actionEquiv s' ⟨a', ha'⟩).1 :=
  h.symm.pullbackPolicy_apply_of_isAdmissible hπ ha'

/-- Pushing forward a pulled-back admissible policy recovers the original policy. -/
lemma StateActionRelabeling.pushforwardPolicy_pullbackPolicy
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') :
    h.pushforwardPolicy (h.pullbackPolicy π') = π' := by
  ext s' a'
  by_cases ha' : a' ∈ M'.admissible s'
  · rw [h.pushforwardPolicy_apply_of_isAdmissible (h.isAdmissiblePolicy_pullbackPolicy π') ha']
    have ha : (h.symm.actionEquiv s' ⟨a', ha'⟩).1 ∈ M.admissible (h.symm.stateEquiv s') :=
      (h.symm.actionEquiv s' ⟨a', ha'⟩).2
    rw [h.pullbackPolicy_apply_of_isAdmissible hπ' ha]
    have hs : h.stateEquiv (h.symm.stateEquiv s') = s' := h.stateEquiv.apply_symm_apply s'
    let e := h.actionEquiv (h.stateEquiv.symm s')
    have ha'_eq : a' ∈ M'.admissible (h.stateEquiv (h.stateEquiv.symm s')) := by
      rw [h.stateEquiv.apply_symm_apply s']
      exact ha'
    have ha_back :
        (h.actionEquiv (h.symm.stateEquiv s') ⟨(h.symm.actionEquiv s' ⟨a', ha'⟩).1, ha⟩).1 =
          a' := by
      have hact :
          (⟨(h.symm.actionEquiv s' ⟨a', ha'⟩).1, ha⟩ :
            {x : A // x ∈ M.admissible (h.stateEquiv.symm s')}) =
            e.symm ⟨a', ha'_eq⟩ := Subtype.ext rfl
      change (e ⟨(h.symm.actionEquiv s' ⟨a', ha'⟩).1, ha⟩).1 = a'
      rw [hact, e.apply_symm_apply]
    exact congrArg₂ (fun s₁ a₁ ↦ π' s₁ a₁) hs ha_back
  · rw [(h.isAdmissiblePolicy_pushforwardPolicy (h.pullbackPolicy π')).apply_eq_zero ha',
      hπ'.apply_eq_zero ha']

/-- Pulling back a pushed-forward admissible policy recovers the original policy. -/
lemma StateActionRelabeling.pullbackPolicy_pushforwardPolicy
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : StateActionRelabeling M M') {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) :
    h.pullbackPolicy (h.pushforwardPolicy π) = π := by
  have hback : h.symm.pushforwardPolicy (h.symm.pullbackPolicy π) = π :=
    h.symm.pushforwardPolicy_pullbackPolicy hπ
  rwa [h.symm.pushforwardPolicy_def, h.symm_symm, ← h.pushforwardPolicy_def] at hback

/-- Pulling back an admissible policy along the identity relabeling leaves the policy unchanged. -/
lemma StateActionRelabeling.refl_pullbackPolicy_of_isAdmissible {M : CountableMDP S A}
    {π : S → PMF A} (hπ : M.IsAdmissiblePolicy π) :
    (StateActionRelabeling.refl M).pullbackPolicy π = π := by
  ext s a
  by_cases ha : a ∈ M.admissible s
  · rw [(StateActionRelabeling.refl M).pullbackPolicy_apply_of_isAdmissible hπ ha]
    rfl
  · rw [((StateActionRelabeling.refl M).isAdmissiblePolicy_pullbackPolicy π).apply_eq_zero ha,
      hπ.apply_eq_zero ha]

private lemma pullbackPolicy_ofRelabeling {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (h : M.Relabeling M') {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') :
    (StateActionRelabeling.ofRelabeling h).pullbackPolicy π' = h.pullbackPolicy π' := by
  ext s a
  by_cases ha : a ∈ M.admissible s
  · rw [(StateActionRelabeling.ofRelabeling h).pullbackPolicy_apply_of_isAdmissible hπ' ha,
      h.pullbackPolicy_apply_of_isAdmissible hπ' ha]
    rfl
  · rw [((StateActionRelabeling.ofRelabeling h).isAdmissiblePolicy_pullbackPolicy π').apply_eq_zero
        ha,
      (h.isAdmissiblePolicy_pullbackPolicy π').apply_eq_zero ha]

private lemma pullbackPolicy_ofSameTransitionRight
    {M : CountableMDP S A} {Mtilde M' : CountableMDP S' A'}
    (h : StateActionRelabeling M Mtilde) (hsame : Mtilde.SameTransitionStructure M')
    {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') :
    (h.ofSameTransitionRight hsame).pullbackPolicy π' = h.pullbackPolicy π' := by
  have hπ'_tilde : Mtilde.IsAdmissiblePolicy π' := hsame.isAdmissiblePolicy_iff.mpr hπ'
  ext s a
  by_cases ha : a ∈ M.admissible s
  · rw [(h.ofSameTransitionRight hsame).pullbackPolicy_apply_of_isAdmissible hπ' ha,
      h.pullbackPolicy_apply_of_isAdmissible hπ'_tilde ha]
    rfl
  · rw [((h.ofSameTransitionRight hsame).isAdmissiblePolicy_pullbackPolicy π').apply_eq_zero ha,
      (h.isAdmissiblePolicy_pullbackPolicy π').apply_eq_zero ha]

private lemma pullbackPolicy_ofSameTransitionLeft
    {M Mtilde : CountableMDP S A} {M' : CountableMDP S' A'}
    (hsame : M.SameTransitionStructure Mtilde) (h : StateActionRelabeling Mtilde M')
    {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') :
    (StateActionRelabeling.ofSameTransitionLeft hsame h).pullbackPolicy π' =
      h.pullbackPolicy π' := by
  ext s a
  by_cases ha : a ∈ M.admissible s
  · have ha_tilde : a ∈ Mtilde.admissible s := hsame.admissible_eq s ▸ ha
    rw [(StateActionRelabeling.ofSameTransitionLeft hsame h).pullbackPolicy_apply_of_isAdmissible
        hπ' ha, h.pullbackPolicy_apply_of_isAdmissible hπ' ha_tilde]
    rfl
  · have ha_tilde : a ∉ Mtilde.admissible s := by rwa [← hsame.admissible_eq s]
    rw [((StateActionRelabeling.ofSameTransitionLeft hsame h).isAdmissiblePolicy_pullbackPolicy
        π').apply_eq_zero ha,
      (h.isAdmissiblePolicy_pullbackPolicy π').apply_eq_zero ha_tilde]

end StateActionRelabelingDef

section HiddenSymmetryDef

/-- Equivalence of countable-state MDPs at discount factor `γ`: `M` and `M'` are equivalent if `M'`
is a relabeled variant of `M`, `M'` arises from `M` by policy-invariant reward shaping, or `M` and
`M'` are related by a composition of relabeling and policy-invariant reward shaping in either
order. -/
inductive MdpEquivalence (γ : ℝ) :
    {S S' : Type u} → {A A' : Type v} →
    CountableMDP S A → CountableMDP S' A' → Type (max u v + 1) where
  /-- Case 1: `M'` is a relabeled variant of `M`. -/
  | relabeling {S S' : Type u} {A A' : Type v}
      {M : CountableMDP S A} {M' : CountableMDP S' A'}
      (h : M.Relabeling M') : MdpEquivalence γ M M'
  /-- Case 2: `M` and `M'` share the same state and action types, transition structure, and
  optimal stationary policies at discount `γ`. -/
  | shaping {S : Type u} {A : Type v} {M M' : CountableMDP S A}
      (hshape : M.IsPolicyInvariantShaping γ M') : MdpEquivalence γ M M'
  /-- Case 3: there exists an intermediate MDP `Mtilde` on `(S', A')` that is a relabeled variant
  of `M` and relates to `M'` via policy-invariant reward shaping. -/
  | relabelingThenShaping {S S' : Type u} {A A' : Type v}
      {M : CountableMDP S A} {M' : CountableMDP S' A'}
      (Mtilde : CountableMDP S' A') (h₁ : M.Relabeling Mtilde)
      (h₂ : Mtilde.IsPolicyInvariantShaping γ M') : MdpEquivalence γ M M'
  /-- Case 4: there exists an intermediate MDP `Mtilde` on `(S, A)` related to `M` via
  policy-invariant reward shaping such that `M'` is a relabeled variant of `Mtilde`. -/
  | shapingThenRelabeling {S S' : Type u} {A A' : Type v}
      {M : CountableMDP S A} {M' : CountableMDP S' A'}
      (Mtilde : CountableMDP S A) (h₁ : M.IsPolicyInvariantShaping γ Mtilde)
      (h₂ : Mtilde.Relabeling M') : MdpEquivalence γ M M'

/-- Associated state--action relabeling $h = (f, \{g_s\}_{s \in \mathcal{S}})$ induced by an MDP
equivalence `MdpEquivalence γ M M'`. -/
def MdpEquivalence.toStateActionRelabeling {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (e : MdpEquivalence γ M M') : StateActionRelabeling M M' := by
  cases e with
  | relabeling h => exact StateActionRelabeling.ofRelabeling h
  | shaping hshape =>
      exact (StateActionRelabeling.refl _).ofSameTransitionRight hshape.sameTransitionStructure
  | relabelingThenShaping _ h₁ h₂ =>
      exact (StateActionRelabeling.ofRelabeling h₁).ofSameTransitionRight
        h₂.sameTransitionStructure
  | shapingThenRelabeling _ h₁ h₂ =>
      exact StateActionRelabeling.ofSameTransitionLeft h₁.sameTransitionStructure
        (StateActionRelabeling.ofRelabeling h₂)

/-- Evaluation of `MdpEquivalence.toStateActionRelabeling` in the pure relabeling case. -/
@[simp, grind =]
lemma MdpEquivalence.toStateActionRelabeling_relabeling {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'} (h : M.Relabeling M') :
    (MdpEquivalence.relabeling (γ := γ) h).toStateActionRelabeling =
      StateActionRelabeling.ofRelabeling h := by
  simp [MdpEquivalence.toStateActionRelabeling]

/-- Evaluation of `MdpEquivalence.toStateActionRelabeling` in the reward-shaping case. -/
@[simp, grind =]
lemma MdpEquivalence.toStateActionRelabeling_shaping {γ : ℝ}
    {S : Type u} {A : Type v} {M M' : CountableMDP S A}
    (hshape : M.IsPolicyInvariantShaping γ M') :
    (MdpEquivalence.shaping hshape).toStateActionRelabeling =
      (StateActionRelabeling.refl M).ofSameTransitionRight hshape.sameTransitionStructure := by
  simp [MdpEquivalence.toStateActionRelabeling]

/-- Evaluation of `MdpEquivalence.toStateActionRelabeling` in the relabeling-then-shaping case. -/
@[simp, grind =]
lemma MdpEquivalence.toStateActionRelabeling_relabelingThenShaping {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (Mtilde : CountableMDP S' A') (h₁ : M.Relabeling Mtilde)
    (h₂ : Mtilde.IsPolicyInvariantShaping γ M') :
    (MdpEquivalence.relabelingThenShaping Mtilde h₁ h₂).toStateActionRelabeling =
      (StateActionRelabeling.ofRelabeling h₁).ofSameTransitionRight h₂.sameTransitionStructure := by
  simp [MdpEquivalence.toStateActionRelabeling]

/-- Evaluation of `MdpEquivalence.toStateActionRelabeling` in the shaping-then-relabeling case. -/
@[simp, grind =]
lemma MdpEquivalence.toStateActionRelabeling_shapingThenRelabeling {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (Mtilde : CountableMDP S A) (h₁ : M.IsPolicyInvariantShaping γ Mtilde)
    (h₂ : Mtilde.Relabeling M') :
    (MdpEquivalence.shapingThenRelabeling Mtilde h₁ h₂).toStateActionRelabeling =
      StateActionRelabeling.ofSameTransitionLeft h₁.sameTransitionStructure
        (StateActionRelabeling.ofRelabeling h₂) := by
  simp [MdpEquivalence.toStateActionRelabeling]

/-- A hidden symmetry of a countable-state MDP `M` at discount factor `γ` consists of an
equivalent MDP `M'` (`equiv : MdpEquivalence γ M M'`) equipped with a visible symmetry
`sym : M'.VisibleSymmetry`. -/
structure HiddenSymmetry (γ : ℝ) {S S' : Type u} {A A' : Type v}
    (M : CountableMDP S A) (M' : CountableMDP S' A') where
  /-- Equivalence between `M` and `M'` at discount factor `γ`. -/
  equiv : MdpEquivalence γ M M'
  /-- Visible symmetry of the equivalent MDP `M'`. -/
  sym : M'.VisibleSymmetry

/-- Every visible symmetry of `M` defines a hidden symmetry of `M` via the identity relabeling. -/
def HiddenSymmetry.ofVisibleSymmetry (γ : ℝ) {S : Type u} {A : Type v}
    {M : CountableMDP S A} (sim : M.VisibleSymmetry) : HiddenSymmetry γ M M where
  equiv := MdpEquivalence.relabeling (Relabeling.refl M)
  sym := sim

end HiddenSymmetryDef

section OptimalityPullback

/-- For `0 ≤ γ < 1`, an equivalent MDP correspondence `e : MdpEquivalence γ M M'` preserves
optimality under policy pullback along `e.toStateActionRelabeling`: an admissible policy `π'` on
`M'` is optimal for `M'` if and only if `e.toStateActionRelabeling.pullbackPolicy π'` is optimal
for `M`. -/
theorem MdpEquivalence.isOptimalPolicy_pullbackPolicy_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (e : MdpEquivalence γ M M') {π' : S' → PMF A'} (hπ' : M'.IsAdmissiblePolicy π') :
    M.IsOptimalPolicy γ (e.toStateActionRelabeling.pullbackPolicy π') ↔
      M'.IsOptimalPolicy γ π' := by
  cases e with
  | relabeling h =>
      rw [toStateActionRelabeling_relabeling, pullbackPolicy_ofRelabeling h hπ']
      exact h.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁ hπ'
  | shaping hshape =>
      have hπ'_M : M.IsAdmissiblePolicy π' :=
        hshape.sameTransitionStructure.isAdmissiblePolicy_iff.mpr hπ'
      rw [toStateActionRelabeling_shaping,
        pullbackPolicy_ofSameTransitionRight _ hshape.sameTransitionStructure hπ',
        StateActionRelabeling.refl_pullbackPolicy_of_isAdmissible hπ'_M]
      exact hshape.isOptimalPolicy_iff π'
  | relabelingThenShaping Mtilde h₁ h₂ =>
      have hπ'_tilde : Mtilde.IsAdmissiblePolicy π' :=
        h₂.sameTransitionStructure.isAdmissiblePolicy_iff.mpr hπ'
      rw [toStateActionRelabeling_relabelingThenShaping,
        pullbackPolicy_ofSameTransitionRight _ h₂.sameTransitionStructure hπ',
        pullbackPolicy_ofRelabeling h₁ hπ'_tilde]
      exact (h₁.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁ hπ'_tilde).trans
        (h₂.isOptimalPolicy_iff π')
  | shapingThenRelabeling Mtilde h₁ h₂ =>
      rw [toStateActionRelabeling_shapingThenRelabeling,
        pullbackPolicy_ofSameTransitionLeft h₁.sameTransitionStructure _ hπ',
        pullbackPolicy_ofRelabeling h₂ hπ']
      exact (h₁.isOptimalPolicy_iff _).trans
        (h₂.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁ hπ')

/-- Canonical bijection between the optimal stationary policy sets of `M'` and `M` at discount
factor `0 ≤ γ < 1` induced by `e : MdpEquivalence γ M M'`, mapping `π'` to `π' ∘ h`. -/
def MdpEquivalence.optimalPolicyEquiv {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (e : MdpEquivalence γ M M') :
    {π' : S' → PMF A' // M'.IsOptimalPolicy γ π'} ≃
      {π : S → PMF A // M.IsOptimalPolicy γ π} where
  toFun π' :=
    ⟨e.toStateActionRelabeling.pullbackPolicy π'.1,
      (e.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁
        (M'.isOptimalPolicy_iff.mp π'.2).1).mpr π'.2⟩
  invFun π :=
    ⟨e.toStateActionRelabeling.pushforwardPolicy π.1,
      (e.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁
        (e.toStateActionRelabeling.isAdmissiblePolicy_pushforwardPolicy π.1)).mp
        (by
          rw [e.toStateActionRelabeling.pullbackPolicy_pushforwardPolicy
            (M.isOptimalPolicy_iff.mp π.2).1]
          exact π.2)⟩
  left_inv π' :=
    Subtype.ext (e.toStateActionRelabeling.pushforwardPolicy_pullbackPolicy
      (M'.isOptimalPolicy_iff.mp π'.2).1)
  right_inv π :=
    Subtype.ext (e.toStateActionRelabeling.pullbackPolicy_pushforwardPolicy
      (M.isOptimalPolicy_iff.mp π.2).1)

/-- Evaluation of `MdpEquivalence.optimalPolicyEquiv` on an optimal policy of `M'`. -/
@[simp, grind =]
lemma MdpEquivalence.optimalPolicyEquiv_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (e : MdpEquivalence γ M M') (π' : {π' : S' → PMF A' // M'.IsOptimalPolicy γ π'}) :
    (e.optimalPolicyEquiv hγ₀ hγ₁ π').1 = e.toStateActionRelabeling.pullbackPolicy π'.1 := by rfl

/-- Evaluation of `(MdpEquivalence.optimalPolicyEquiv).symm` on an optimal policy of `M`. -/
@[simp, grind =]
lemma MdpEquivalence.optimalPolicyEquiv_symm_apply {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (e : MdpEquivalence γ M M') (π : {π : S → PMF A // M.IsOptimalPolicy γ π}) :
    ((e.optimalPolicyEquiv hγ₀ hγ₁).symm π).1 =
      e.toStateActionRelabeling.pushforwardPolicy π.1 := by
  rfl

/-- Pullback of a stationary policy `πQ` on the quotient MDP `hs.sym.quotientMDP` along a hidden
symmetry `hs` to `M`. -/
def HiddenSymmetry.pullbackPolicy {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M')
    (πQ : Quotient hs.sym.stateRel → PMF (Quotient hs.sym.actionRel)) : S → PMF A :=
  hs.equiv.toStateActionRelabeling.pullbackPolicy (hs.sym.pullbackPolicy πQ)

/-- Definitional unfolding of `HiddenSymmetry.pullbackPolicy`. -/
lemma HiddenSymmetry.pullbackPolicy_def {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M')
    (πQ : Quotient hs.sym.stateRel → PMF (Quotient hs.sym.actionRel)) :
    hs.pullbackPolicy πQ =
      hs.equiv.toStateActionRelabeling.pullbackPolicy (hs.sym.pullbackPolicy πQ) := by rfl

/-- Every pulled-back policy `hs.pullbackPolicy πQ` is admissible for `M`. -/
lemma HiddenSymmetry.isAdmissiblePolicy_pullbackPolicy {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M')
    (πQ : Quotient hs.sym.stateRel → PMF (Quotient hs.sym.actionRel)) :
    M.IsAdmissiblePolicy (hs.pullbackPolicy πQ) :=
  hs.equiv.toStateActionRelabeling.isAdmissiblePolicy_pullbackPolicy (hs.sym.pullbackPolicy πQ)

/-- Pointwise evaluation formula for `hs.pullbackPolicy πQ` on an admissible quotient policy `πQ`
at an admissible pair `(s, a)`:
$\pi'(s, a) = \pi([(f(s), g_s(a))]_{\Psi'}) / N_{\Psi'}(f(s), g_s(a))$. -/
lemma HiddenSymmetry.pullbackPolicy_apply_of_isAdmissible {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M')
    {πQ : Quotient hs.sym.stateRel → PMF (Quotient hs.sym.actionRel)}
    (hπQ : hs.sym.quotientMDP.IsAdmissiblePolicy πQ)
    {s : S} {a : A} (ha : a ∈ M.admissible s) :
    hs.pullbackPolicy πQ s a =
      πQ (Quotient.mk hs.sym.stateRel (hs.equiv.toStateActionRelabeling.stateEquiv s))
          (Quotient.mk hs.sym.actionRel
            ⟨hs.equiv.toStateActionRelabeling.stateEquiv s,
              hs.equiv.toStateActionRelabeling.actionEquiv s ⟨a, ha⟩⟩) /
        (hs.sym.identMult (hs.equiv.toStateActionRelabeling.stateEquiv s)
          (hs.equiv.toStateActionRelabeling.actionEquiv s ⟨a, ha⟩).1
          (hs.equiv.toStateActionRelabeling.actionEquiv s ⟨a, ha⟩).2 : ℝ≥0∞) := by
  let h := hs.equiv.toStateActionRelabeling
  rw [hs.pullbackPolicy_def,
    h.pullbackPolicy_apply_of_isAdmissible (hs.sym.isAdmissiblePolicy_pullbackPolicy πQ) ha,
    hs.sym.pullbackPolicy_apply_of_isAdmissible hπQ (h.actionEquiv s ⟨a, ha⟩).2]

/-- Hidden-symmetry pullback of an optimal policy: for `0 ≤ γ < 1`, if `πQ` is optimal in
`hs.sym.quotientMDP`, then `hs.pullbackPolicy πQ` is optimal in `M`. -/
theorem HiddenSymmetry.isOptimalPolicy_pullbackPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M')
    {πQ : Quotient hs.sym.stateRel → PMF (Quotient hs.sym.actionRel)}
    (hπQ : hs.sym.quotientMDP.IsOptimalPolicy γ πQ) :
    M.IsOptimalPolicy γ (hs.pullbackPolicy πQ) :=
  (hs.equiv.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁
    (hs.sym.isAdmissiblePolicy_pullbackPolicy πQ)).mpr
    (hs.sym.isOptimalPolicy_pullbackPolicy hγ₀ hγ₁ hπQ)

/-- The hidden-symmetry policy pullback `hs.pullbackPolicy` is injective on the set of all
admissible stationary policies of `hs.sym.quotientMDP`. -/
theorem HiddenSymmetry.pullbackPolicy_injOn_isAdmissible {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M') :
    Set.InjOn hs.pullbackPolicy {πQ | hs.sym.quotientMDP.IsAdmissiblePolicy πQ} := by
  intro π₁ hπ₁ π₂ hπ₂ heq
  rw [hs.pullbackPolicy_def, hs.pullbackPolicy_def] at heq
  let h := hs.equiv.toStateActionRelabeling
  have heq' : hs.sym.pullbackPolicy π₁ = hs.sym.pullbackPolicy π₂ := by
    have hpush := congrArg h.pushforwardPolicy heq
    rwa [h.pushforwardPolicy_pullbackPolicy (hs.sym.isAdmissiblePolicy_pullbackPolicy π₁),
      h.pushforwardPolicy_pullbackPolicy (hs.sym.isAdmissiblePolicy_pullbackPolicy π₂)] at hpush
  ext q u
  refine Quotient.inductionOn q (fun s' ↦ ?_)
  by_cases hu : u ∈ hs.sym.quotientMDP.admissible (Quotient.mk hs.sym.stateRel s')
  · obtain ⟨a', rfl⟩ := (hs.sym.mem_quotientMDP_admissible_mk_iff s' u).mp hu
    have hval1 := hs.sym.pullbackPolicy_apply_of_isAdmissible hπ₁ a'.2
    have hval2 := hs.sym.pullbackPolicy_apply_of_isAdmissible hπ₂ a'.2
    have hval :
        π₁ (Quotient.mk hs.sym.stateRel s') (Quotient.mk hs.sym.actionRel ⟨s', a'⟩) /
          (hs.sym.identMult s' a'.1 a'.2 : ℝ≥0∞) =
        π₂ (Quotient.mk hs.sym.stateRel s') (Quotient.mk hs.sym.actionRel ⟨s', a'⟩) /
          (hs.sym.identMult s' a'.1 a'.2 : ℝ≥0∞) := by
      rw [← hval1, ← hval2, heq']
    have hne0 : (hs.sym.identMult s' a'.1 a'.2 : ℝ≥0∞) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hs.sym.identMult_pos s' a'.1 a'.2))
    have hnetop : (hs.sym.identMult s' a'.1 a'.2 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hmul := congrArg (fun x : ℝ≥0∞ ↦ x * (hs.sym.identMult s' a'.1 a'.2 : ℝ≥0∞)) hval
    rwa [ENNReal.div_mul_cancel hne0 hnetop, ENNReal.div_mul_cancel hne0 hnetop] at hmul
  · rw [hπ₁.apply_eq_zero hu, hπ₂.apply_eq_zero hu]

/-- The induced pullback map from optimal policies of `hs.sym.quotientMDP` into optimal policies
of `M` is injective for `0 ≤ γ < 1`. -/
theorem HiddenSymmetry.pullbackOptimalPolicy_injective {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M') :
    Function.Injective fun πQ :
        {πQ : Quotient hs.sym.stateRel → PMF (Quotient hs.sym.actionRel) //
          hs.sym.quotientMDP.IsOptimalPolicy γ πQ} ↦
      (⟨hs.pullbackPolicy πQ.1, hs.isOptimalPolicy_pullbackPolicy hγ₀ hγ₁ πQ.2⟩ :
        {π : S → PMF A // M.IsOptimalPolicy γ π}) := by
  intro π₁ π₂ heq
  refine Subtype.ext (hs.pullbackPolicy_injOn_isAdmissible
    (hs.sym.quotientMDP.isOptimalPolicy_iff.mp π₁.2).1
    (hs.sym.quotientMDP.isOptimalPolicy_iff.mp π₂.2).1
    (congrArg Subtype.val heq))

/-- Policy pullback for a hidden symmetry whose visible symmetry `hs.sym` is simple:
$\pi'(s, a) = \pi(g_s(a) \mid [f(s)])$ for $(s, a) \in \Psi$. -/
def HiddenSymmetry.simplePullbackPolicy {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M') (hsimple : hs.sym.IsSimple)
    (πQ : Quotient hs.sym.stateRel → PMF A') : S → PMF A :=
  hs.equiv.toStateActionRelabeling.pullbackPolicy (hs.sym.simplePullbackPolicy hsimple πQ)

/-- Definitional unfolding of `HiddenSymmetry.simplePullbackPolicy`. -/
lemma HiddenSymmetry.simplePullbackPolicy_def {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M') (hsimple : hs.sym.IsSimple)
    (πQ : Quotient hs.sym.stateRel → PMF A') :
    hs.simplePullbackPolicy hsimple πQ =
      hs.equiv.toStateActionRelabeling.pullbackPolicy (hs.sym.simplePullbackPolicy hsimple πQ) := by
  rfl

/-- Every simple-quotient pulled-back policy `hs.simplePullbackPolicy hsimple πQ` is admissible
for `M`. -/
lemma HiddenSymmetry.isAdmissiblePolicy_simplePullbackPolicy {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M') (hsimple : hs.sym.IsSimple)
    (πQ : Quotient hs.sym.stateRel → PMF A') :
    M.IsAdmissiblePolicy (hs.simplePullbackPolicy hsimple πQ) :=
  hs.equiv.toStateActionRelabeling.isAdmissiblePolicy_pullbackPolicy
    (hs.sym.simplePullbackPolicy hsimple πQ)

/-- Pointwise evaluation of `hs.simplePullbackPolicy hsimple πQ` on an admissible simple-quotient
policy `πQ` at an admissible pair `(s, a)`: $\pi'(s, a) = \pi(g_s(a) \mid [f(s)])$. -/
lemma HiddenSymmetry.simplePullbackPolicy_apply_of_isAdmissible {γ : ℝ}
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M') (hsimple : hs.sym.IsSimple)
    {πQ : Quotient hs.sym.stateRel → PMF A'}
    (hπQ : (hs.sym.simpleQuotientMDP hsimple).IsAdmissiblePolicy πQ)
    {s : S} {a : A} (ha : a ∈ M.admissible s) :
    hs.simplePullbackPolicy hsimple πQ s a =
      πQ (Quotient.mk hs.sym.stateRel (hs.equiv.toStateActionRelabeling.stateEquiv s))
        (hs.equiv.toStateActionRelabeling.actionEquiv s ⟨a, ha⟩).1 := by
  let h := hs.equiv.toStateActionRelabeling
  rw [hs.simplePullbackPolicy_def,
    h.pullbackPolicy_apply_of_isAdmissible
      (hs.sym.isAdmissiblePolicy_simplePullbackPolicy hsimple hπQ) ha,
    hs.sym.simplePullbackPolicy_apply]

/-- Optimality preservation under `hs.simplePullbackPolicy` when `hs.sym` is simple: for
`0 ≤ γ < 1`, if `πQ` is optimal in `hs.sym.simpleQuotientMDP hsimple`, then
`hs.simplePullbackPolicy hsimple πQ` is optimal in `M`. -/
theorem HiddenSymmetry.isOptimalPolicy_simplePullbackPolicy {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {S S' : Type u} {A A' : Type v}
    {M : CountableMDP S A} {M' : CountableMDP S' A'}
    (hs : HiddenSymmetry γ M M') (hsimple : hs.sym.IsSimple)
    {πQ : Quotient hs.sym.stateRel → PMF A'}
    (hπQ : (hs.sym.simpleQuotientMDP hsimple).IsOptimalPolicy γ πQ) :
    M.IsOptimalPolicy γ (hs.simplePullbackPolicy hsimple πQ) :=
  (hs.equiv.isOptimalPolicy_pullbackPolicy_iff hγ₀ hγ₁
    (hs.sym.isAdmissiblePolicy_simplePullbackPolicy hsimple
      ((hs.sym.simpleQuotientMDP hsimple).isOptimalPolicy_iff.mp hπQ).1)).mpr
    (hs.sym.isOptimalPolicy_simplePullbackPolicy hsimple hγ₀ hγ₁ hπQ)

end OptimalityPullback

section Witness

private def mkDetBoolMDP (next : Bool → Bool → Bool) (rew : Bool → Bool → ℝ)
    (B : ℝ) (hB : ∀ s a, |rew s a| ≤ B) : CountableMDP Bool Bool where
  admissible _ := Finset.univ
  admissible_nonempty _ := Finset.univ_nonempty
  rewardSet := Metric.closedBall (0 : ℝ) B
  rewardSet_bdd := Metric.isBounded_closedBall
  dyn s a _ := PMF.pure (next s a, rew s a)
  dyn_reward_mem s a _ s' r hne := by
    have heq : (s', r) = (next s a, rew s a) :=
      (PMF.mem_support_pure_iff _ _).mp ((PMF.mem_support_iff _ _).mpr hne)
    rcases Prod.mk.inj heq with ⟨_, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hB s a

private lemma mkDetBoolMDP_bellmanActionVal (next : Bool → Bool → Bool)
    (rew : Bool → Bool → ℝ) (B : ℝ) (hB : ∀ s a, |rew s a| ≤ B)
    (γ : ℝ) (v : Bool → ℝ) (s a : Bool)
    (ha : a ∈ (mkDetBoolMDP next rew B hB).admissible s) :
    (mkDetBoolMDP next rew B hB).bellmanActionVal γ v s a ha =
      rew s a + γ * v (next s a) := by
  rw [CountableMDP.bellmanActionVal_def, CountableMDP.expectedReward_def]
  have hexp :
      (∑' p : Bool × ℝ, p.2 * ((mkDetBoolMDP next rew B hB).dyn s a ha p).toReal) = rew s a := by
    rw [tsum_eq_single (next s a, rew s a)]
    · simp [mkDetBoolMDP]
    · intro p hp
      simp [mkDetBoolMDP, PMF.pure_apply, hp]
  have htrans :
      (∑' s' : Bool, (mkDetBoolMDP next rew B hB).stateTrans s a ha s' * v s') =
        v (next s a) := by
    rw [tsum_fintype, Finset.sum_eq_single (next s a)]
    · simp [CountableMDP.stateTrans_def, mkDetBoolMDP, PMF.pure_map]
    · intro s' _ hne
      simp [CountableMDP.stateTrans_def, mkDetBoolMDP, PMF.pure_map, PMF.pure_apply, hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hexp, htrans]

private def origRew (s a : Bool) : ℝ :=
  if s = false then if a = false then 2 else 0 else if a = false then 0 else 1

private lemma origRew_abs_le : ∀ s a, |origRew s a| ≤ 2 := by
  intro s a; cases s <;> cases a <;> norm_num [origRew]

private def shapedRew (s a : Bool) : ℝ :=
  if s = false then if a = false then 1 else 0 else if a = false then 0 else 1

private lemma shapedRew_abs_le : ∀ s a, |shapedRew s a| ≤ 1 := by
  intro s a; cases s <;> cases a <;> norm_num [shapedRew]

private def symNext (s a : Bool) : Bool := if a = false then !s else s

private def symRew (_ a : Bool) : ℝ := if a = false then 1 else 0

private lemma symRew_abs_le : ∀ s a, |symRew s a| ≤ 1 := by
  intro s a; cases a <;> norm_num [symRew]

private def witnessOrigMDP : CountableMDP Bool Bool :=
  mkDetBoolMDP (fun _ a ↦ !a) origRew 2 origRew_abs_le

private def witnessShapedMDP : CountableMDP Bool Bool :=
  mkDetBoolMDP (fun _ a ↦ !a) shapedRew 1 shapedRew_abs_le

private def witnessSymMDP : CountableMDP Bool Bool :=
  mkDetBoolMDP symNext symRew 1 symRew_abs_le

private lemma witnessOrigMDP_no_nontrivial_visibleSymmetry :
    ∀ (sim : witnessOrigMDP.VisibleSymmetry) (s₁ s₂ : Bool), sim.stateRel s₁ s₂ ↔ s₁ = s₂ := by
  intro sim s₁ s₂
  refine ⟨fun hrel ↦ ?_, fun heq ↦ heq ▸ sim.stateRel.refl s₁⟩
  have hnot_ft : ¬ sim.stateRel false true := by
    intro hft
    let p₁ : Σ s : Bool, {a : Bool // a ∈ witnessOrigMDP.admissible s} :=
      ⟨false, ⟨false, Finset.mem_univ _⟩⟩
    obtain ⟨a₂, hact⟩ := sim.lift_action p₁ true hft
    have hdyn := sim.block_dyn_eq p₁ ⟨true, a₂⟩ hact (Quotient.mk sim.stateRel true) 2
    dsimp only [p₁] at hdyn
    simp only [tsum_fintype, Fintype.sum_bool, ↓reduceIte] at hdyn
    have hlhs :
        (witnessOrigMDP.dyn false false (Finset.mem_univ _) (true, 2)) +
          (@ite ℝ≥0∞ (Quotient.mk sim.stateRel false = Quotient.mk sim.stateRel true)
            (Classical.propDecidable _)
            (witnessOrigMDP.dyn false false (Finset.mem_univ _) (false, 2)) 0) = 1 := by
      simp [witnessOrigMDP, mkDetBoolMDP, origRew]
    have hrhs :
        (witnessOrigMDP.dyn true a₂.1 a₂.2 (true, 2)) +
          (@ite ℝ≥0∞ (Quotient.mk sim.stateRel false = Quotient.mk sim.stateRel true)
            (Classical.propDecidable _)
            (witnessOrigMDP.dyn true a₂.1 a₂.2 (false, 2)) 0) = 0 := by
      rcases a₂ with ⟨a₂, _⟩
      cases a₂ <;> split_ifs <;> simp [witnessOrigMDP, mkDetBoolMDP, origRew, PMF.pure_apply]
    exact one_ne_zero (hlhs.symm.trans (hdyn.trans hrhs))
  cases s₁ <;> cases s₂
  · rfl
  · exact absurd hrel hnot_ft
  · exact absurd (sim.stateRel.symm hrel) hnot_ft
  · rfl

private lemma witness_sameTransitionStructure :
    witnessOrigMDP.SameTransitionStructure witnessShapedMDP := by
  rw [sameTransitionStructure_iff]
  refine ⟨fun _ ↦ rfl, fun s a _ _ s' ↦ ?_⟩
  rw [CountableMDP.stateTrans_def, CountableMDP.stateTrans_def]
  simp [witnessOrigMDP, witnessShapedMDP, mkDetBoolMDP, PMF.pure_map]

private lemma witnessOrigMDP_isOptimalPolicy_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Bool → PMF Bool) :
    witnessOrigMDP.IsOptimalPolicy γ π ↔ π = deterministicPolicy (fun s ↦ s) := by
  have h1mγ2 : 0 < 1 - γ ^ 2 := by nlinarith
  let vStar : Bool → ℝ :=
    fun s ↦ if s = false then (2 + γ) / (1 - γ ^ 2) else (1 + 2 * γ) / (1 - γ ^ 2)
  have hv_bdd : Memℓp vStar ∞ := by
    refine memℓp_infty ⟨max |(2 + γ) / (1 - γ ^ 2)| |(1 + 2 * γ) / (1 - γ ^ 2)|, ?_⟩
    rintro _ ⟨s, rfl⟩
    cases s
    · simp only [Real.norm_eq_abs, vStar, ↓reduceIte]
      exact le_max_left _ _
    · simp only [Real.norm_eq_abs, vStar, Bool.true_eq_false, ↓reduceIte]
      exact le_max_right _ _
  let g : Bool → Bool → ℝ := fun s a ↦
    if s = false then
      if a = false then vStar false else γ * vStar false
    else
      if a = false then γ * vStar true else vStar true
  have hbav : ∀ (s a : Bool) (ha : a ∈ witnessOrigMDP.admissible s),
      witnessOrigMDP.bellmanActionVal γ vStar s a ha = g s a := by
    intro s a ha
    have hbav0 := mkDetBoolMDP_bellmanActionVal (fun _ a ↦ !a) origRew 2 origRew_abs_le
      γ vStar s a ha
    refine hbav0.trans ?_
    have hne : 1 - γ ^ 2 ≠ 0 := ne_of_gt h1mγ2
    cases s <;> cases a <;> simp only [origRew, g, vStar, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.true_eq_false, zero_add]
    · field_simp [hne]; ring
    · field_simp [hne]; ring
  have hv_opt : witnessOrigMDP.optBellmanOp γ vStar = vStar := by
    ext s
    rw [CountableMDP.optBellmanOp_apply]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun ⟨a, ha⟩ _ ↦ ?_
      rw [hbav s a ha]
      cases s <;> cases a <;> simp only [g, ↓reduceIte, Bool.true_eq_false]
      · exact le_rfl
      · have hpos : 0 < vStar false := by
          simp only [vStar, ↓reduceIte]; exact div_pos (by linarith) h1mγ2
        nlinarith
      · have hpos : 0 < vStar true := by
          simp only [vStar, Bool.true_eq_false, ↓reduceIte]; exact div_pos (by linarith) h1mγ2
        nlinarith
      · exact le_rfl
    · refine le_trans ?_ (Finset.le_sup' (fun x : {a : Bool // a ∈ witnessOrigMDP.admissible s} ↦
        witnessOrigMDP.bellmanActionVal γ vStar s x.1 x.2)
        (Finset.mem_attach _ ⟨s, Finset.mem_univ s⟩))
      rw [hbav s s (Finset.mem_univ s)]
      cases s <;> simp [g]
  have hopt_val : witnessOrigMDP.optValueFn γ = vStar :=
    (witnessOrigMDP.optValueFn_unique hγ₀ hγ₁ hv_bdd hv_opt).symm
  constructor
  · intro hopt
    rcases witnessOrigMDP.isOptimalPolicy_iff.mp hopt with ⟨hπ_adm, hπ_eq⟩
    have hval_eq : witnessOrigMDP.valueFn γ π = vStar := by
      ext s; rw [hπ_eq s, hopt_val]
    have hfix : witnessOrigMDP.policyBellmanOp γ π vStar = vStar := by
      rw [← hval_eq]; exact witnessOrigMDP.policyBellmanOp_valueFn hγ₀ hγ₁ hπ_adm
    ext s a
    cases s
    · have hfalse := congr_fun hfix false
      rw [CountableMDP.policyBellmanOp_apply] at hfalse
      simp_rw [hbav false _ _] at hfalse
      rw [Finset.sum_attach (witnessOrigMDP.admissible false)
        (fun x : Bool ↦ (π false x).toReal * g false x)] at hfalse
      change ∑ x : Bool, (π false x).toReal * g false x = vStar false at hfalse
      rw [Fintype.sum_bool] at hfalse
      simp only [g, ↓reduceIte, Bool.true_eq_false] at hfalse
      have hsum : (π false true).toReal + (π false false).toReal = 1 := by
        simpa [Fintype.sum_bool, witnessOrigMDP, mkDetBoolMDP] using hπ_adm.sum_toReal_eq_one false
      have hvpos : 0 < vStar false := by
        simp only [vStar, ↓reduceIte]; exact div_pos (by linarith) h1mγ2
      have hlt : γ * vStar false < vStar false := mul_lt_of_lt_one_left hvpos hγ₁
      have htrue_zero : (π false true).toReal = 0 := by
        nlinarith [ENNReal.toReal_nonneg (a := π false true)]
      have hfalse_one : (π false false).toReal = 1 := by linarith
      cases a
      · rw [deterministicPolicy_apply,
          ← ENNReal.ofReal_toReal ((π false).apply_ne_top false), hfalse_one, ENNReal.ofReal_one]
        simp [PMF.pure_apply]
      · rw [deterministicPolicy_apply,
          ← ENNReal.ofReal_toReal ((π false).apply_ne_top true), htrue_zero, ENNReal.ofReal_zero]
        simp [PMF.pure_apply]
    · have htrue := congr_fun hfix true
      rw [CountableMDP.policyBellmanOp_apply] at htrue
      simp_rw [hbav true _ _] at htrue
      rw [Finset.sum_attach (witnessOrigMDP.admissible true)
        (fun x : Bool ↦ (π true x).toReal * g true x)] at htrue
      change ∑ x : Bool, (π true x).toReal * g true x = vStar true at htrue
      rw [Fintype.sum_bool] at htrue
      simp only [g, ↓reduceIte, Bool.true_eq_false] at htrue
      have hsum : (π true true).toReal + (π true false).toReal = 1 := by
        simpa [Fintype.sum_bool, witnessOrigMDP, mkDetBoolMDP] using hπ_adm.sum_toReal_eq_one true
      have hvpos : 0 < vStar true := by
        simp only [vStar, Bool.true_eq_false, ↓reduceIte]; exact div_pos (by linarith) h1mγ2
      have hlt : γ * vStar true < vStar true := mul_lt_of_lt_one_left hvpos hγ₁
      have hfalse_zero : (π true false).toReal = 0 := by
        nlinarith [ENNReal.toReal_nonneg (a := π true false)]
      have htrue_one : (π true true).toReal = 1 := by linarith
      cases a
      · rw [deterministicPolicy_apply,
          ← ENNReal.ofReal_toReal ((π true).apply_ne_top false), hfalse_zero, ENNReal.ofReal_zero]
        simp [PMF.pure_apply]
      · rw [deterministicPolicy_apply,
          ← ENNReal.ofReal_toReal ((π true).apply_ne_top true), htrue_one, ENNReal.ofReal_one]
        simp [PMF.pure_apply]
  · rintro rfl
    have hdet_adm : witnessOrigMDP.IsAdmissiblePolicy (deterministicPolicy fun s ↦ s) :=
      (isAdmissiblePolicy_deterministicPolicy_iff (M := witnessOrigMDP)).mpr fun _ ↦
        Finset.mem_univ _
    have hfix : witnessOrigMDP.policyBellmanOp γ (deterministicPolicy fun s ↦ s) vStar = vStar := by
      ext s
      rw [CountableMDP.policyBellmanOp_apply]
      simp_rw [hbav s _ _]
      rw [Finset.sum_attach (witnessOrigMDP.admissible s)
        (fun x : Bool ↦ (deterministicPolicy (fun t ↦ t) s x).toReal * g s x)]
      change ∑ x : Bool, (deterministicPolicy (fun t ↦ t) s x).toReal * g s x = vStar s
      rw [Fintype.sum_bool]
      cases s <;> simp [g, deterministicPolicy_apply]
    rw [witnessOrigMDP.isOptimalPolicy_iff]
    refine ⟨hdet_adm, fun s ↦ ?_⟩
    rw [hopt_val, witnessOrigMDP.valueFn_eq_of_policyBellmanOp_eq hγ₀ hγ₁ hdet_adm hv_bdd hfix]

private lemma witnessShapedMDP_isOptimalPolicy_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : Bool → PMF Bool) :
    witnessShapedMDP.IsOptimalPolicy γ π ↔ π = deterministicPolicy (fun s ↦ s) := by
  have h1mγ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let vStar : Bool → ℝ := fun _ ↦ 1 / (1 - γ)
  have hv_bdd : Memℓp vStar ∞ := by
    refine memℓp_infty ⟨|1 / (1 - γ)|, ?_⟩
    rintro _ ⟨_, rfl⟩
    simp [Real.norm_eq_abs, vStar]
  let g : Bool → Bool → ℝ := fun s a ↦
    if s = false then
      if a = false then 1 / (1 - γ) else γ * (1 / (1 - γ))
    else
      if a = false then γ * (1 / (1 - γ)) else 1 / (1 - γ)
  have hbav : ∀ (s a : Bool) (ha : a ∈ witnessShapedMDP.admissible s),
      witnessShapedMDP.bellmanActionVal γ vStar s a ha = g s a := by
    intro s a ha
    have hbav0 := mkDetBoolMDP_bellmanActionVal (fun _ a ↦ !a) shapedRew 1 shapedRew_abs_le
      γ vStar s a ha
    refine hbav0.trans ?_
    have hne : 1 - γ ≠ 0 := ne_of_gt h1mγ
    cases s <;> cases a <;>
      simp only [shapedRew, g, vStar, ↓reduceIte, Bool.true_eq_false, zero_add]
    · field_simp [hne]; ring
    · field_simp [hne]; ring
  have hv_opt : witnessShapedMDP.optBellmanOp γ vStar = vStar := by
    ext s
    rw [CountableMDP.optBellmanOp_apply]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun ⟨a, ha⟩ _ ↦ ?_
      rw [hbav s a ha]
      have hpos : 0 < 1 / (1 - γ) := div_pos zero_lt_one h1mγ
      cases s <;> cases a <;> simp only [g, ↓reduceIte, Bool.true_eq_false, vStar]
      · exact le_rfl
      · nlinarith
      · nlinarith
      · exact le_rfl
    · refine le_trans ?_ (Finset.le_sup' (fun x : {a : Bool // a ∈ witnessShapedMDP.admissible s} ↦
        witnessShapedMDP.bellmanActionVal γ vStar s x.1 x.2)
        (Finset.mem_attach _ ⟨s, Finset.mem_univ s⟩))
      rw [hbav s s (Finset.mem_univ s)]
      cases s <;> simp [g, vStar]
  have hopt_val : witnessShapedMDP.optValueFn γ = vStar :=
    (witnessShapedMDP.optValueFn_unique hγ₀ hγ₁ hv_bdd hv_opt).symm
  have hvpos : 0 < 1 / (1 - γ) := div_pos zero_lt_one h1mγ
  have hlt : γ * (1 / (1 - γ)) < 1 / (1 - γ) := mul_lt_of_lt_one_left hvpos hγ₁
  constructor
  · intro hopt
    rcases witnessShapedMDP.isOptimalPolicy_iff.mp hopt with ⟨hπ_adm, hπ_eq⟩
    have hval_eq : witnessShapedMDP.valueFn γ π = vStar := by
      ext s; rw [hπ_eq s, hopt_val]
    have hfix : witnessShapedMDP.policyBellmanOp γ π vStar = vStar := by
      rw [← hval_eq]; exact witnessShapedMDP.policyBellmanOp_valueFn hγ₀ hγ₁ hπ_adm
    ext s a
    cases s
    · have hfalse := congr_fun hfix false
      rw [CountableMDP.policyBellmanOp_apply] at hfalse
      simp_rw [hbav false _ _] at hfalse
      rw [Finset.sum_attach (witnessShapedMDP.admissible false)
        (fun x : Bool ↦ (π false x).toReal * g false x)] at hfalse
      change ∑ x : Bool, (π false x).toReal * g false x = vStar false at hfalse
      rw [Fintype.sum_bool] at hfalse
      simp only [g, ↓reduceIte, Bool.true_eq_false, vStar] at hfalse
      have hsum : (π false true).toReal + (π false false).toReal = 1 := by
        simpa [Fintype.sum_bool, witnessShapedMDP, mkDetBoolMDP] using
          hπ_adm.sum_toReal_eq_one false
      have htrue_zero : (π false true).toReal = 0 := by
        nlinarith [ENNReal.toReal_nonneg (a := π false true)]
      have hfalse_one : (π false false).toReal = 1 := by linarith
      cases a
      · rw [deterministicPolicy_apply,
          ← ENNReal.ofReal_toReal ((π false).apply_ne_top false), hfalse_one, ENNReal.ofReal_one]
        simp [PMF.pure_apply]
      · rw [deterministicPolicy_apply,
          ← ENNReal.ofReal_toReal ((π false).apply_ne_top true), htrue_zero, ENNReal.ofReal_zero]
        simp [PMF.pure_apply]
    · have htrue := congr_fun hfix true
      rw [CountableMDP.policyBellmanOp_apply] at htrue
      simp_rw [hbav true _ _] at htrue
      rw [Finset.sum_attach (witnessShapedMDP.admissible true)
        (fun x : Bool ↦ (π true x).toReal * g true x)] at htrue
      change ∑ x : Bool, (π true x).toReal * g true x = vStar true at htrue
      rw [Fintype.sum_bool] at htrue
      simp only [g, ↓reduceIte, Bool.true_eq_false, vStar] at htrue
      have hsum : (π true true).toReal + (π true false).toReal = 1 := by
        simpa [Fintype.sum_bool, witnessShapedMDP, mkDetBoolMDP] using
          hπ_adm.sum_toReal_eq_one true
      have hfalse_zero : (π true false).toReal = 0 := by
        nlinarith [ENNReal.toReal_nonneg (a := π true false)]
      have htrue_one : (π true true).toReal = 1 := by linarith
      cases a
      · rw [deterministicPolicy_apply,
          ← ENNReal.ofReal_toReal ((π true).apply_ne_top false), hfalse_zero, ENNReal.ofReal_zero]
        simp [PMF.pure_apply]
      · rw [deterministicPolicy_apply,
          ← ENNReal.ofReal_toReal ((π true).apply_ne_top true), htrue_one, ENNReal.ofReal_one]
        simp [PMF.pure_apply]
  · rintro rfl
    have hdet_adm : witnessShapedMDP.IsAdmissiblePolicy (deterministicPolicy fun s ↦ s) :=
      (isAdmissiblePolicy_deterministicPolicy_iff (M := witnessShapedMDP)).mpr fun _ ↦
        Finset.mem_univ _
    have hfix :
        witnessShapedMDP.policyBellmanOp γ (deterministicPolicy fun s ↦ s) vStar = vStar := by
      ext s
      rw [CountableMDP.policyBellmanOp_apply]
      simp_rw [hbav s _ _]
      rw [Finset.sum_attach (witnessShapedMDP.admissible s)
        (fun x : Bool ↦ (deterministicPolicy (fun t ↦ t) s x).toReal * g s x)]
      change ∑ x : Bool, (deterministicPolicy (fun t ↦ t) s x).toReal * g s x = vStar s
      rw [Fintype.sum_bool]
      cases s <;> simp [g, deterministicPolicy_apply, vStar]
    rw [witnessShapedMDP.isOptimalPolicy_iff]
    refine ⟨hdet_adm, fun s ↦ ?_⟩
    rw [hopt_val, witnessShapedMDP.valueFn_eq_of_policyBellmanOp_eq hγ₀ hγ₁ hdet_adm hv_bdd hfix]

private def witnessActionEquiv (s : Bool) :
    {a : Bool // a ∈ witnessShapedMDP.admissible s} ≃
      {a' : Bool // a' ∈ witnessSymMDP.admissible ((Equiv.refl Bool) s)} where
  toFun a := ⟨Bool.xor a.1 s, Finset.mem_univ _⟩
  invFun a' := ⟨Bool.xor a'.1 s, Finset.mem_univ _⟩
  left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (by cases s <;> cases a <;> rfl)
  right_inv := fun ⟨a', _⟩ ↦ Subtype.ext (by cases s <;> cases a' <;> rfl)

private lemma witnessActionEquiv_coe (s a : Bool)
    (ha : a ∈ witnessShapedMDP.admissible s) :
    (witnessActionEquiv s ⟨a, ha⟩).1 = Bool.xor a s :=
  rfl

private def witnessRelabeling : witnessShapedMDP.Relabeling witnessSymMDP where
  stateEquiv := Equiv.refl Bool
  actionEquiv := witnessActionEquiv
  dyn_eq s a ha s' r := by
    simp only [witnessActionEquiv_coe]
    cases s <;> cases a <;> cases s' <;>
      simp [witnessShapedMDP, witnessSymMDP, mkDetBoolMDP, shapedRew, symNext, symRew, Bool.xor]

private def witnessSymmetry : witnessSymMDP.VisibleSymmetry where
  stateRel := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  actionRel := Setoid.ker fun p : Σ s : Bool, {a : Bool // a ∈ witnessSymMDP.admissible s} ↦
    p.2.1
  actionRel_state _ _ _ := trivial
  lift_action p₁ s₂ _ := ⟨p₁.2, rfl⟩
  block_dyn_eq p₁ p₂ hrel q r := by
    have hq : ∀ s' : Bool,
        Quotient.mk (⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩ :
          Setoid Bool) s' = q := fun s' ↦ by
      refine Quotient.inductionOn q fun s₀ ↦ Quotient.sound trivial
    simp only [hq, ↓reduceIte, tsum_fintype, Fintype.sum_bool]
    rcases p₁ with ⟨s₁, ⟨a₁, ha₁⟩⟩
    rcases p₂ with ⟨s₂, ⟨a₂, ha₂⟩⟩
    change a₁ = a₂ at hrel
    subst hrel
    cases s₁ <;> cases s₂ <;> cases a₁ <;>
      simp [witnessSymMDP, mkDetBoolMDP, symNext, symRew, add_comm]

private lemma witnessSymmetry_isSimple : witnessSymmetry.IsSimple := fun _ _ hrel ↦ hrel

private lemma witnessSymmetry_quotient_subsingleton :
    Subsingleton (Quotient witnessSymmetry.stateRel) where
  allEq q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun _ _ ↦ Quotient.sound trivial

/-- Concrete non-degenerate witness: there exists a 2-state MDP `M` on `(Bool, Bool)` admitting
no nontrivial visible symmetry (every state equivalence relation is discrete), yet admitting a
simple hidden symmetry `(M', sym)` via policy-invariant reward shaping and action relabeling that
collapses the state space to a singleton and yields an optimal pulled-back policy for every
discount factor `0 ≤ γ < 1`. -/
theorem exists_hiddenSymmetry_nonVisible_witness :
    ∃ (M M' : CountableMDP Bool Bool),
      (∀ (sim : M.VisibleSymmetry) (s₁ s₂ : Bool), sim.stateRel s₁ s₂ ↔ s₁ = s₂) ∧
      ∀ {γ : ℝ}, 0 ≤ γ → γ < 1 →
        ∃ (hs : HiddenSymmetry γ M M') (hsimple : hs.sym.IsSimple)
          (πQ : Quotient hs.sym.stateRel → PMF Bool),
          Subsingleton (Quotient hs.sym.stateRel) ∧
          (hs.sym.simpleQuotientMDP hsimple).IsOptimalPolicy γ πQ ∧
          M.IsOptimalPolicy γ (hs.simplePullbackPolicy hsimple πQ) := by
  refine ⟨witnessOrigMDP, witnessSymMDP, witnessOrigMDP_no_nontrivial_visibleSymmetry,
    fun {γ} hγ₀ hγ₁ ↦ ?_⟩
  have hshape : witnessOrigMDP.IsPolicyInvariantShaping γ witnessShapedMDP := by
    rw [isPolicyInvariantShaping_iff]
    refine ⟨witness_sameTransitionStructure, fun π ↦
      (witnessOrigMDP_isOptimalPolicy_iff hγ₀ hγ₁ π).trans
        (witnessShapedMDP_isOptimalPolicy_iff hγ₀ hγ₁ π).symm⟩
  let hs : HiddenSymmetry γ witnessOrigMDP witnessSymMDP :=
    { equiv := MdpEquivalence.shapingThenRelabeling witnessShapedMDP hshape witnessRelabeling
      sym := witnessSymmetry }
  let πQ : Quotient hs.sym.stateRel → PMF Bool := fun _ ↦ PMF.pure false
  let Q := witnessSymmetry.simpleQuotientMDP witnessSymmetry_isSimple
  have hπQ_adm : Q.IsAdmissiblePolicy πQ := by
    rw [CountableMDP.isAdmissiblePolicy_iff]
    intro q a ha
    refine Quotient.inductionOn q (fun s ha ↦ ?_) ha
    rw [witnessSymmetry.simpleQuotientMDP_admissible_mk witnessSymmetry_isSimple s]
    exact Finset.mem_univ a
  let vStar : Quotient witnessSymmetry.stateRel → ℝ := fun _ ↦ 1 / (1 - γ)
  have hv_bdd : Memℓp vStar ∞ := by
    refine memℓp_infty ⟨|1 / (1 - γ)|, ?_⟩
    rintro _ ⟨_, rfl⟩
    simp [Real.norm_eq_abs, vStar]
  have hbav_false : ∀ (q : Quotient witnessSymmetry.stateRel)
      (ha : (false : Bool) ∈ Q.admissible q),
      Q.bellmanActionVal γ vStar q false ha = 1 / (1 - γ) := by
    intro q ha
    refine Quotient.inductionOn q (fun s ha ↦ ?_) ha
    have ha_s : (false : Bool) ∈ witnessSymMDP.admissible s := Finset.mem_univ _
    have hrew := witnessSymmetry.simpleQuotientMDP_bellmanActionVal_mk
      witnessSymmetry_isSimple γ vStar hv_bdd s false ha_s
    have heq_ha : ha = ((witnessSymmetry.simpleQuotientMDP_admissible_mk
        witnessSymmetry_isSimple s).symm ▸ ha_s) := Subsingleton.elim _ _
    rw [heq_ha, hrew]
    have hbav0 := mkDetBoolMDP_bellmanActionVal symNext symRew 1 symRew_abs_le
      γ (fun s' ↦ vStar (Quotient.mk witnessSymmetry.stateRel s')) s false ha_s
    refine hbav0.trans ?_
    have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ₁)
    simp only [symRew, vStar, ↓reduceIte]
    field_simp [hne]
    ring
  have hv_opt : Q.optBellmanOp γ vStar = vStar := by
    ext q
    refine le_antisymm ?_ ?_
    · rw [CountableMDP.optBellmanOp_apply]
      refine Finset.sup'_le _ _ fun ⟨a, ha⟩ _ ↦ ?_
      refine Quotient.inductionOn q (fun s ha ↦ ?_) ha
      have ha_s : a ∈ witnessSymMDP.admissible s := Finset.mem_univ _
      have hrew := witnessSymmetry.simpleQuotientMDP_bellmanActionVal_mk
        witnessSymmetry_isSimple γ vStar hv_bdd s a ha_s
      have heq_ha : ha = ((witnessSymmetry.simpleQuotientMDP_admissible_mk
          witnessSymmetry_isSimple s).symm ▸ ha_s) := Subsingleton.elim _ _
      rw [heq_ha, hrew]
      have hbav0 := mkDetBoolMDP_bellmanActionVal symNext symRew 1 symRew_abs_le
        γ (fun s' ↦ vStar (Quotient.mk witnessSymmetry.stateRel s')) s a ha_s
      refine le_of_eq_of_le hbav0 ?_
      have hne : 1 - γ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ₁)
      have hpos : 0 < 1 / (1 - γ) := div_pos zero_lt_one (sub_pos.mpr hγ₁)
      cases a
      · simp only [symRew, vStar, ↓reduceIte]
        have h1 : 1 + γ * (1 / (1 - γ)) = 1 / (1 - γ) := by field_simp [hne]; ring
        linarith
      · simp only [symRew, vStar, Bool.true_eq_false, ↓reduceIte, zero_add]
        nlinarith
    · have ha_false : (false : Bool) ∈ Q.admissible q := by
        refine Quotient.inductionOn q fun s ↦ ?_
        rw [witnessSymmetry.simpleQuotientMDP_admissible_mk witnessSymmetry_isSimple s]
        exact Finset.mem_univ _
      calc
        vStar q = 1 / (1 - γ) := rfl
        _ = Q.bellmanActionVal γ vStar q false ha_false := (hbav_false q ha_false).symm
        _ ≤ Q.optBellmanOp γ vStar q :=
          Q.bellmanActionVal_le_optBellmanOp γ vStar q false ha_false
  have hopt_val : Q.optValueFn γ = vStar :=
    (Q.optValueFn_unique hγ₀ hγ₁ hv_bdd hv_opt).symm
  have hpol_fix : Q.policyBellmanOp γ πQ vStar = vStar := by
    ext q
    rw [CountableMDP.policyBellmanOp_apply]
    have ha_false : (false : Bool) ∈ Q.admissible q := by
      refine Quotient.inductionOn q fun s ↦ ?_
      rw [witnessSymmetry.simpleQuotientMDP_admissible_mk witnessSymmetry_isSimple s]
      exact Finset.mem_univ _
    rw [Finset.sum_eq_single ⟨false, ha_false⟩]
    · simp only [πQ, PMF.pure_apply_self, ENNReal.toReal_one, one_mul, hbav_false q ha_false]
      rfl
    · intro ⟨a, _⟩ _ hne
      have hne' : a ≠ false := fun h ↦ hne (Subtype.ext h)
      simp [πQ, PMF.pure_apply, hne']
    · intro hnot
      exact absurd (Finset.mem_attach _ _) hnot
  have hpol_val : Q.valueFn γ πQ = vStar :=
    Q.valueFn_eq_of_policyBellmanOp_eq hγ₀ hγ₁ hπQ_adm hv_bdd hpol_fix
  have hπQ_opt : Q.IsOptimalPolicy γ πQ :=
    Q.isOptimalPolicy_iff.mpr ⟨hπQ_adm, fun q ↦ by rw [hpol_val, hopt_val]⟩
  exact ⟨hs, witnessSymmetry_isSimple, πQ, witnessSymmetry_quotient_subsingleton, hπQ_opt,
    hs.isOptimalPolicy_simplePullbackPolicy hγ₀ hγ₁ witnessSymmetry_isSimple hπQ_opt⟩

end Witness

end Papers.arxiv_2209_10295

end
