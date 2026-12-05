module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Acharya, David M. Mount, "Optimally
   Tracking Labels on an Evolving Tree", arXiv:2203.16264, https://arxiv.org/abs/2203.16264.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16264.RandomEvolver
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum Labels at a Single Vertex (`cor:max`)

This module formalizes Corollary `cor:max` (`main.tex:355-369`) of Aditya Acharya and
David M. Mount, *Optimally Tracking Labels on an Evolving Tree* (`arXiv:2203.16264`), together with
the deterministic max-degree-`2` (path) specialization.

## Main definitions

* `trueLabelingAfter`: the true labeling obtained after applying the first `r` oblivious swaps.

## Main results

* `card_hypLabeling_eq_at_iterTime_succ_le`: deterministic visit bound showing that at the end of
  iteration `j`, any vertex `v` holds at most `1` plus the number of evolver swaps during iteration
  `j` incident to `v`.
* `max_labels_at_vertex_bound`: Corollary `cor:max` (`main.tex:355-369`), proving via the visit
  bound, `random_evolver_steady_state_and_iterLen`, and multiplicative Chernoff that after burn-in
  `j > z n`, any vertex `v` holds at most `2 * √n` (`O(√n)`) labels in Algorithm 1's hypothesis
  with probability `≥ 1 - exp (-α * √n)`.
* `max_labels_at_vertex_path_bound`: deterministic quadratic lower bound `w ^ 2 ≤ 4 * D + 1` on
  max-degree-`2` trees (paths).
-/

public section

namespace Papers.arxiv_2203_16264

open SimpleGraph

/-- True labeling obtained by sequentially applying the first `r` oblivious swaps `sw 0, ...`. -/
def trueLabelingAfter {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    (sw : ℕ → T.edgeSet) (M₀ : L ≃ V) : ℕ → (L ≃ V)
  | 0 => M₀
  | r + 1 => swapLabels (sw r).1 (trueLabelingAfter sw M₀ r)

/-- After `0` oblivious swaps, the true labeling is `M₀`. -/
@[simp]
theorem trueLabelingAfter_zero {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    (sw : ℕ → T.edgeSet) (M₀ : L ≃ V) :
    trueLabelingAfter sw M₀ 0 = M₀ := by rfl

/-- Step recurrence for `trueLabelingAfter`. -/
@[simp]
theorem trueLabelingAfter_succ {V L : Type*} [DecidableEq V] {T : SimpleGraph V}
    (sw : ℕ → T.edgeSet) (M₀ : L ≃ V) (r : ℕ) :
    trueLabelingAfter sw M₀ (r + 1) = swapLabels (sw r).1 (trueLabelingAfter sw M₀ r) := by rfl

/-- Under an oblivious swap sequence, `runExec` at tick `t` has true labeling
`trueLabelingAfter sw st₀.trueLabeling (evolverSteps c t)`. -/
theorem runExec_ofSeq_trueLabeling {V L : Type*} [DecidableEq V] [DecidableEq L]
    {T : SimpleGraph V} (hT : T.IsTree) (A : ClassCAlgorithm (L := L) T)
    (sw : ℕ → T.edgeSet) {c : ℝ} (hc : 0 < c) (st₀ : ExecState T A) (t : ℕ) :
    (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t).trueLabeling =
      trueLabelingAfter sw st₀.trueLabeling (evolverSteps c t) := by
  have happly : ∀ (r₀ m : ℕ) (st : ExecState T A),
      st.trueLabeling = trueLabelingAfter sw st₀.trueLabeling r₀ →
      (applyEvolverSwaps (AdversarialEvolver.ofSeq sw) r₀ m st).trueLabeling =
        trueLabelingAfter sw st₀.trueLabeling (r₀ + m) := by
    intro r₀ m
    induction m generalizing r₀ with
    | zero => intro st hst; simp [applyEvolverSwaps_zero, hst]
    | succ m ih =>
      intro st hst
      rw [applyEvolverSwaps_succ, show r₀ + (m + 1) = (r₀ + 1) + m by omega]
      exact ih (r₀ + 1) _ (by
        rw [evolverStep_trueLabeling, AdversarialEvolver.ofSeq_chooseEdge, hst]; rfl)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [runExec_succ, tickStep_eq]
    have hmono : evolverSteps c t ≤ evolverSteps c (t + 1) :=
      evolverSteps_mono hc.le (Nat.le_succ t)
    have h := happly (evolverSteps c t) (evolverSteps c (t + 1) - evolverSteps c t)
      (algStep hT A (runExec hT A (AdversarialEvolver.ofSeq sw) c st₀ t))
      (by rw [algStep_trueLabeling, ih])
    rwa [Nat.add_sub_of_le hmono] at h

/-- Deterministic visit bound for Corollary `cor:max`: at the end of iteration `j`, the number of
labels placed by Algorithm 1 at vertex `v` is at most `1` plus the number of evolver swaps during
iteration `j` incident to `v`. -/
theorem card_hypLabeling_eq_at_iterTime_succ_le {V L : Type*} [DecidableEq V] [DecidableEq L]
    [Fintype L] {T : SimpleGraph V} (hT : T.IsTree) {n : ℕ} {hn : 0 < n} {enum : Fin n ≃ L}
    (sw : ℕ → T.edgeSet) {c : ℝ} (hc : 2 ≤ c)
    (st₀ : ExecState T (trackingAlg T hn enum)) (hinit : trackingPhase st₀ = 0) (j : ℕ) (v : V) :
    (Finset.univ.filter fun l : L ↦
      (runExec hT (trackingAlg T hn enum) (AdversarialEvolver.ofSeq sw) c st₀
        (iterTime hT (AdversarialEvolver.ofSeq sw) hc st₀ hinit (j + 1))).hypLabeling l = v).card ≤
      1 + ((Finset.Ico
        (evolverSteps c (iterTime hT (AdversarialEvolver.ofSeq sw) hc st₀ hinit j))
        (evolverSteps c (iterTime hT (AdversarialEvolver.ofSeq sw) hc st₀ hinit (j + 1)))).filter
          fun r ↦ v ∈ (sw r).1).card := by
  classical
  let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) sw
  let a := iterTime hT E hc st₀ hinit j
  let b := iterTime hT E hc st₀ hinit (j + 1)
  let ra := evolverSteps c a
  let rb := evolverSteps c b
  have hvisit (l : L)
      (hl : (runExec hT (trackingAlg T hn enum) E c st₀ b).hypLabeling l = v) :
      ∃ r, ra ≤ r ∧ r ≤ rb ∧ trueLabelingAfter sw st₀.trueLabeling r l = v := by
    let idx : Fin n := enum.symm l
    have hidx_eq : enum idx = l := enum.apply_symm_apply l
    let p := j * n + idx.val
    let s := phaseTime hT E hc st₀ hinit p
    let e := phaseTime hT E hc st₀ hinit (p + 1)
    have has : a ≤ s := by
      rw [show a = phaseTime hT E hc st₀ hinit (j * n) from iterTime_eq_phaseTime ..]
      exact (phaseTime_strictMono hT E hc st₀ hinit).monotone (Nat.le_add_right _ _)
    have hse : s < e := phaseTime_lt_succ hT E hc st₀ hinit p
    have heb : e ≤ b := by
      rw [show b = phaseTime hT E hc st₀ hinit ((j + 1) * n) from iterTime_eq_phaseTime ..]
      exact (phaseTime_strictMono hT E hc st₀ hinit).monotone (by
        have := idx.isLt; simp only [p, Nat.succ_mul]; omega)
    let τ := e - 1
    have hτ_fix : isFixState (runExec hT (trackingAlg T hn enum) E c st₀ τ) = true :=
      (isFixState_mem_phase_iff hT E hc st₀ hinit (p := p) (t := τ)
        (by omega) (by omega)).mpr (by omega)
    have hτ_idx : (runExec hT (trackingAlg T hn enum) E c st₀ τ).algState.2 = idx := by
      have hph := trackingPhase_eq_of_mem_phase hT E hc st₀ hinit (p := p) (t := τ)
        (by omega) (by omega)
      rw [trackingPhase_eq] at hph
      apply Fin.ext
      have hmod := congrArg (· % n) hph
      dsimp only [p] at hmod
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt (runExec hT (trackingAlg T hn enum) E c st₀ τ).algState.2.isLt,
        Nat.mod_eq_of_lt idx.isLt] at hmod
      exact hmod
    have hhyp_eq_true :
        (runExec hT (trackingAlg T hn enum) E c st₀ τ).hypLabeling l =
          (runExec hT (trackingAlg T hn enum) E c st₀ τ).trueLabeling l := by
      have h := (isFixState_eq_true_iff _).mp hτ_fix
      rwa [hτ_idx, hidx_eq] at h
    have hstay : ∀ k, τ ≤ k → k ≤ b →
        (runExec hT (trackingAlg T hn enum) E c st₀ k).hypLabeling l =
          (runExec hT (trackingAlg T hn enum) E c st₀ τ).hypLabeling l := by
      intro k
      induction k with
      | zero =>
        intro h1 _
        have hτ0 : τ = 0 := by omega
        rw [hτ0]
      | succ k ih =>
        intro h1 h2
        by_cases hτk : τ ≤ k
        · rw [runExec_succ, tickStep_eq, applyEvolverSwaps_hypLabeling, ← ih hτk (by omega)]
          let st := runExec hT (trackingAlg T hn enum) E c st₀ k
          by_cases hkτ : k = τ
          · subst hkτ; exact congrFun (algStep_tracking_of_fix hT st hτ_fix).1 l
          · have hke : e ≤ k := by omega
            have hge : p + 1 ≤ trackingPhase st := by
              have := trackingPhase_runExec_mono hT E c st₀ hke
              dsimp only at this
              rwa [trackingPhase_phaseTime hT E hc st₀ hinit] at this
            have hlt_b : trackingPhase st < (j + 1) * n := by
              have hb_eq : b = phaseTime hT E hc st₀ hinit ((j + 1) * n) :=
                iterTime_eq_phaseTime ..
              have hle := trackingPhase_runExec_mono hT E c st₀ (show k ≤ b by omega)
              dsimp only at hle
              rw [hb_eq, trackingPhase_phaseTime hT E hc st₀ hinit] at hle
              have hne : trackingPhase st ≠ (j + 1) * n :=
                trackingPhase_ne_of_lt_phaseTime hT E hc st₀ hinit
                  (p := (j + 1) * n) (show k < phaseTime hT E hc st₀ hinit ((j + 1) * n) by
                    rw [← hb_eq]; omega)
              change trackingPhase st ≤ (j + 1) * n at hle
              omega
            have hne_idx : st.algState.2 ≠ idx := by
              intro heq
              have hph : trackingPhase st = st.algState.1 * n + idx.val := by
                rw [trackingPhase_eq, heq]
              have h1' : j ≤ st.algState.1 := by
                by_contra hlt; push Not at hlt
                have hmul : (st.algState.1 + 1) * n ≤ j * n := Nat.mul_le_mul_right n (by omega)
                rw [Nat.add_mul, one_mul] at hmul; have := idx.isLt; simp only [p] at hge; omega
              have h2' : st.algState.1 < j + 1 := by
                by_contra hge'; push Not at hge'
                have hmul : (j + 1) * n ≤ st.algState.1 * n := Nat.mul_le_mul_right n hge'
                omega
              have hj : st.algState.1 = j := by omega
              rw [hj] at hph; simp only [p] at hge; omega
            cases hf : isFixState st
            · exact (algStep_tracking_of_move hT st hf).2.2.1 l
                (fun h ↦ hne_idx (enum.injective (hidx_eq.trans h)).symm)
            · exact congrFun (algStep_tracking_of_fix hT st hf).1 l
        · have hτk1 : τ = k + 1 := by omega
          rw [hτk1]
    refine ⟨evolverSteps c τ, evolverSteps_mono (by linarith) (by omega),
      evolverSteps_mono (by linarith) (by omega), ?_⟩
    rw [← runExec_ofSeq_trueLabeling hT (trackingAlg T hn enum) sw (by linarith) st₀ τ,
      ← hhyp_eq_true, ← hstay b (by omega) le_rfl, hl]
  let S_v : Finset L := Finset.univ.filter fun l : L ↦
    (runExec hT (trackingAlg T hn enum) E c st₀ b).hypLabeling l = v
  let l₀ : L := (trueLabelingAfter sw st₀.trueLabeling ra).symm v
  let hits : Finset ℕ := (Finset.Ico ra rb).filter fun r ↦ v ∈ (sw r).1
  have hsub : S_v ⊆ insert l₀ (S_v.erase l₀) := fun l hl ↦ by
    by_cases h : l = l₀
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨h, hl⟩))
  have herase_le : (S_v.erase l₀).card ≤ hits.card := by
    have hex (l : L) (hl : l ∈ S_v.erase l₀) :
        ∃ q ∈ hits, trueLabelingAfter sw st₀.trueLabeling (q + 1) l = v := by
      have hl_ne : l ≠ l₀ := (Finset.mem_erase.mp hl).1
      have hl_mem : (runExec hT (trackingAlg T hn enum) E c st₀ b).hypLabeling l = v :=
        (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).2
      obtain ⟨r, hra, hrb, hr_eq⟩ := hvisit l hl_mem
      have hne_ra : trueLabelingAfter sw st₀.trueLabeling ra l ≠ v := fun heq ↦
        hl_ne ((trueLabelingAfter sw st₀.trueLabeling ra).injective (by simp [l₀, heq]))
      have hex_d : ∃ d, trueLabelingAfter sw st₀.trueLabeling (ra + d) l = v :=
        ⟨r - ra, by rwa [Nat.add_sub_of_le hra]⟩
      let dstar := Nat.find hex_d
      have hd_spec : trueLabelingAfter sw st₀.trueLabeling (ra + dstar) l = v := Nat.find_spec hex_d
      have hd_le : dstar ≤ r - ra := Nat.find_min' hex_d (by rwa [Nat.add_sub_of_le hra])
      have hd_pos : 0 < dstar := by
        by_contra h0; have : dstar = 0 := by omega
        rw [this, add_zero] at hd_spec; exact hne_ra hd_spec
      let q := ra + (dstar - 1)
      have hq1 : q + 1 = ra + dstar := by omega
      have hprev : trueLabelingAfter sw st₀.trueLabeling q l ≠ v :=
        Nat.find_min hex_d (show dstar - 1 < dstar by omega)
      have hv_mem : v ∈ (sw q).1 := by
        by_contra hv_not
        have hstep : trueLabelingAfter sw st₀.trueLabeling (q + 1) l =
            swapSym2 (sw q).1 (trueLabelingAfter sw st₀.trueLabeling q l) := by
          simp only [trueLabelingAfter, swapLabels_apply]
        rw [hq1, hd_spec] at hstep
        have hsym := congrArg (swapSym2 (sw q).1) hstep
        rw [swapSym2_involutive, swapSym2_apply_of_not_mem hv_not] at hsym
        exact hprev hsym.symm
      refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hv_mem⟩, ?_⟩
      rwa [hq1]
    refine Finset.card_le_card_of_injOn
      (fun l ↦ if h : l ∈ S_v.erase l₀ then (hex l h).choose else 0) ?_ ?_
    · intro l hl
      simp only [Finset.mem_coe] at hl ⊢
      change l ∈ S_v.erase l₀ at hl
      simp only [hl, ↓reduceDIte]
      exact (hex l hl).choose_spec.1
    · intro l₁ hl₁ l₂ hl₂ heq
      simp only [Finset.mem_coe] at hl₁ hl₂
      change l₁ ∈ S_v.erase l₀ at hl₁
      change l₂ ∈ S_v.erase l₀ at hl₂
      simp only [hl₁, hl₂, ↓reduceDIte] at heq
      have h1 := (hex l₁ hl₁).choose_spec.2
      have h2 := (hex l₂ hl₂).choose_spec.2
      rw [heq] at h1
      exact (trueLabelingAfter sw st₀.trueLabeling _).injective (h1.trans h2.symm)
  calc
    S_v.card ≤ (insert l₀ (S_v.erase l₀)).card := Finset.card_le_card hsub
    _ ≤ (S_v.erase l₀).card + 1 := Finset.card_insert_le _ _
    _ ≤ 1 + hits.card := by omega

/-- **Corollary `cor:max` (`main.tex:355-369`)**:
For speedup `c = 2`, any tree degree bound `k`, and any vertex `v`, after a burn-in of `j > z n`
iterations, the set `L_{H, v}` of labels residing at `v` in Algorithm 1's hypothesis at the end of
iteration `j` satisfies `|L_{H, v}| ≤ 2 * √n` (`O(√n)`) with probability `≥ 1 - exp (-α * √n)`. -/
theorem max_labels_at_vertex_bound (k : ℕ) :
    ∃ (C α : ℝ) (N₀ : ℕ) (z : ℕ → ℕ),
      0 < C ∧ 0 < α ∧
      ∀ {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype L]
        {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj] [Fintype T.edgeSet]
        [Nonempty T.edgeSet] {n : ℕ} (hn : 0 < n),
        Fintype.card V = n → N₀ ≤ n → (∀ v : V, T.degree v ≤ k) →
        ∀ (enum : Fin n ≃ L) (st₀ : ExecState T (trackingAlg T hn enum))
          (hinit : trackingPhase st₀ = 0) (e₀ : T.edgeSet) (j M : ℕ),
          z n < j → (j + 1) * n ^ 2 ≤ M → ∀ (v : V),
          ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
              {f |
                let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
                C * Real.sqrt n <
                  ((Finset.univ.filter fun l : L ↦
                    (runExec hT (trackingAlg T hn enum) E 2 st₀
                      (iterTime hT E (le_refl 2) st₀ hinit (j + 1))).hypLabeling l =
                    v).card : ℝ)}).toReal ≤
            Real.exp (-α * Real.sqrt n) := by
  classical
  obtain ⟨C_d, C_len, α_d, N_d, z, hCd0, hClen0, hαd0, hsteady⟩ :=
    random_evolver_steady_state_and_iterLen k
  let k₁ : ℕ := max k 1
  let μ₀ : ℝ := max 1 (2 * (C_len + 2) * (k₁ : ℝ))
  have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let N_alg : ℕ := max (Nat.ceil (C_len + 2)) (Nat.ceil ((2 * μ₀) ^ 2))
  let N_exp : ℕ := max (Nat.ceil ((1 / (6 * α_d)) ^ 2)) (Nat.ceil ((12 * Real.log 2) ^ 2))
  let N₀ : ℕ := max (max N_d 2) (max N_alg N_exp)
  refine ⟨2, 1 / 12, N₀, z, by norm_num, by norm_num, ?_⟩
  intro V L _ _ _ _ T hT _ _ _ n hn hcard hN hdeg enum st₀ hinit e₀ j M hj hM v
  have hNd_le : N_d ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNalg_le : N_alg ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNexp_le : N_exp ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  let m_max : ℕ := Nat.ceil (C_len * (n : ℝ)) + 1
  let sw : (Fin M → T.edgeSet) → ℕ → T.edgeSet := fun f ↦ extendSwaps e₀ f
  let τ : (Fin M → T.edgeSet) → ℕ := fun f ↦
    evolverSteps 2 (iterTime hT (AdversarialEvolver.ofSeq (sw f)) (le_refl 2) st₀ hinit j)
  let BadLen : (Fin M → T.edgeSet) → Prop := fun f ↦
    let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (sw f)
    C_d * (n : ℝ) < (iterStartDist hT E (le_refl 2) st₀ hinit j : ℝ) ∨
      C_len * (n : ℝ) < (iterLen hT E (le_refl 2) st₀ hinit j : ℝ)
  let BadHits : (Fin M → T.edgeSet) → Prop := fun f ↦
    Real.sqrt n ≤
      ((Finset.univ.filter fun i : Fin m_max ↦ v ∈ (sw f (τ f + i.val)).1).card : ℝ)
  have himp : ∀ f : Fin M → T.edgeSet,
      (let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (sw f);
        2 * Real.sqrt n <
          ((Finset.univ.filter fun l : L ↦
            (runExec hT (trackingAlg T hn enum) E 2 st₀
              (iterTime hT E (le_refl 2) st₀ hinit (j + 1))).hypLabeling l = v).card : ℝ)) →
      BadLen f ∨ BadHits f := by
    intro f hgt
    by_contra hneither
    dsimp only [BadLen, BadHits] at hneither
    push Not at hneither
    rcases hneither with ⟨⟨_, hlen⟩, hhits⟩
    let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (sw f)
    have hvis := card_hypLabeling_eq_at_iterTime_succ_le hT (sw f) (le_refl 2) st₀ hinit j v
    have hsw_le : iterSwaps hT E (le_refl 2) st₀ hinit j ≤ m_max := by
      have hadd := iterTime_add_iterLen hT E (le_refl 2) st₀ hinit j
      have h1 : iterSwaps hT E (le_refl 2) st₀ hinit j ≤ iterLen hT E (le_refl 2) st₀ hinit j := by
        rw [iterSwaps_eq_sub, evolverSteps_two, evolverSteps_two]; omega
      have h2 : iterLen hT E (le_refl 2) st₀ hinit j ≤ Nat.ceil (C_len * (n : ℝ)) :=
        Nat.cast_le.mp (hlen.trans (Nat.le_ceil _))
      dsimp only [m_max]; omega
    have hcard_le :
        ((Finset.Ico (evolverSteps 2 (iterTime hT E (le_refl 2) st₀ hinit j))
            (evolverSteps 2 (iterTime hT E (le_refl 2) st₀ hinit (j + 1)))).filter
          fun r ↦ v ∈ (sw f r).1).card ≤
        (Finset.univ.filter fun i : Fin m_max ↦ v ∈ (sw f (τ f + i.val)).1).card := by
      have hm_pos : 0 < m_max := by dsimp [m_max]; omega
      have hτ_def : τ f = evolverSteps 2 (iterTime hT E (le_refl 2) st₀ hinit j) := rfl
      have hsw_eq : iterSwaps hT E (le_refl 2) st₀ hinit j =
          evolverSteps 2 (iterTime hT E (le_refl 2) st₀ hinit (j + 1)) - τ f := by
        rw [iterSwaps_eq_sub, hτ_def]
      refine Finset.card_le_card_of_injOn
        (fun r ↦ if h : r - τ f < m_max then ⟨r - τ f, h⟩ else ⟨0, hm_pos⟩) ?_ ?_
      · intro r hr
        have hr' := Finset.mem_filter.mp (Finset.mem_coe.mp hr)
        have hIco := Finset.mem_Ico.mp hr'.1
        rw [← hτ_def] at hIco
        have hlt : r - τ f < m_max := by omega
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hlt, ↓reduceDIte]
        have hadd : τ f + (r - τ f) = r := by omega
        rw [hadd]
        exact hr'.2
      · intro r₁ hr₁ r₂ hr₂ heq
        have hIco1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₁)).1
        have hIco2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hr₂)).1
        rw [← hτ_def] at hIco1 hIco2
        have hlt1 : r₁ - τ f < m_max := by omega
        have hlt2 : r₂ - τ f < m_max := by omega
        simp only [hlt1, hlt2, ↓reduceDIte, Fin.mk.injEq] at heq
        omega
    have hvisR :
        ((Finset.univ.filter fun l : L ↦
            (runExec hT (trackingAlg T hn enum) E 2 st₀
              (iterTime hT E (le_refl 2) st₀ hinit (j + 1))).hypLabeling l = v).card : ℝ) ≤
          1 + ((Finset.univ.filter fun i : Fin m_max ↦ v ∈ (sw f (τ f + i.val)).1).card : ℝ) := by
      have : _ ≤ 1 + (Finset.univ.filter fun i : Fin m_max ↦ v ∈ (sw f (τ f + i.val)).1).card :=
        hvis.trans (Nat.add_le_add_left hcard_le 1)
      exact_mod_cast this
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
    linarith
  have hbound : ∀ f : Fin M → T.edgeSet, τ f + m_max ≤ M := by
    intro f
    have h1 := iterTime_le_mul hT (AdversarialEvolver.ofSeq (sw f)) (le_refl 2) st₀ hinit j
    rw [hcard] at h1
    have h2 : n * (2 * (n - 1) + 1) ≤ 2 * n ^ 2 := by
      have : 2 * (n - 1) + 1 ≤ 2 * n := by omega
      calc n * (2 * (n - 1) + 1) ≤ n * (2 * n) := Nat.mul_le_mul_left n this
        _ = 2 * n ^ 2 := by ring
    have hτ_le : τ f ≤ j * n ^ 2 := by
      dsimp only [τ]
      rw [evolverSteps_two]
      have h3 : iterTime hT (AdversarialEvolver.ofSeq (sw f)) (le_refl 2) st₀ hinit j ≤
          2 * (j * n ^ 2) := by
        have := h1.trans (Nat.mul_le_mul_left j h2)
        linarith
      omega
    have hm_le_sq : m_max ≤ n ^ 2 := by
      have hC_le_n : C_len + 2 ≤ (n : ℝ) := by
        have : Nat.ceil (C_len + 2) ≤ n := le_trans (le_max_left _ _) hNalg_le
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have hm_le_R : (m_max : ℝ) ≤ (n : ℝ) ^ 2 := by
        dsimp only [m_max]
        push_cast
        have hceil : (Nat.ceil (C_len * (n : ℝ)) : ℝ) ≤ C_len * (n : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      exact_mod_cast hm_le_R
    rw [Nat.succ_mul] at hM
    omega
  have hstop : ∀ f g : Fin M → T.edgeSet,
      (∀ i : Fin M, i.val < τ f → f i = g i) → τ f = τ g := by
    intro f g hpre
    have hτM := hbound f
    dsimp only [τ]
    congr 1
    rw [iterTime_eq_phaseTime, iterTime_eq_phaseTime]
    refine phaseTime_ofSeq_eq_of_prefix hT (le_refl 2) st₀ hinit (fun r hr ↦ ?_)
    have hrM : r < M := by dsimp only [τ] at hτM; rw [← iterTime_eq_phaseTime] at hr; omega
    simp only [sw, extendSwaps_of_lt _ _ hrM]
    exact hpre ⟨r, hrM⟩ (by dsimp only [τ]; rwa [iterTime_eq_phaseTime])
  have hlocal : ∀ f g : Fin M → T.edgeSet,
      (∀ i : Fin M, i.val < τ f + m_max → f i = g i) → (BadHits f ↔ BadHits g) := by
    intro f g hpre
    have hτ_eq : τ f = τ g := hstop f g (fun i hi ↦ hpre i (by omega))
    have hτM := hbound f
    have hfilt :
        (Finset.univ.filter fun i : Fin m_max ↦ v ∈ (sw f (τ f + i.val)).1) =
          (Finset.univ.filter fun i : Fin m_max ↦ v ∈ (sw g (τ g + i.val)).1) := by
      refine Finset.filter_congr fun i _ ↦ ?_
      rw [← hτ_eq]
      have hiM : τ f + i.val < M := by omega
      simp only [sw, extendSwaps_of_lt _ _ hiM,
        hpre ⟨τ f + i.val, hiM⟩ (show (⟨τ f + i.val, hiM⟩ : Fin M).val < τ f + m_max by
          dsimp; omega)]
    simp only [BadHits, hfilt]
  have hBadHits_le :
      ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
          {f | BadHits f}).toReal ≤ Real.exp (-Real.sqrt n / 6) := by
    refine uniformOfFintype_stopping_chunk_bound τ BadHits (Real.exp_pos _).le hbound hstop
      hlocal ?_
    intro f₀
    let score : Fin m_max → T.edgeSet → ℝ := fun _ e ↦ if v ∈ e.1 then 1 else 0
    have hscore : ∀ (i : Fin m_max) (e : T.edgeSet),
        e ∈ (Cslib.Probability.PMF.uniformOfFintype T.edgeSet).support →
          score i e ∈ Set.Icc (0 : ℝ) 1 := fun _ e _ ↦ by
      dsimp only [score]; split_ifs <;> norm_num
    have hE_card : Fintype.card T.edgeSet + 1 = n := by
      rw [← hcard]; exact card_edgeSet_eq_pred hT
    have hE_pos : (0 : ℝ) < (Fintype.card T.edgeSet : ℝ) := by
      have : 0 < Fintype.card T.edgeSet := by omega
      positivity
    have hmean_le :
        ∑ i : Fin m_max, ∑ e : T.edgeSet,
          ((Cslib.Probability.PMF.uniformOfFintype T.edgeSet e).toReal * score i e) ≤ μ₀ := by
      have hinner : ∑ e : T.edgeSet,
          ((Cslib.Probability.PMF.uniformOfFintype T.edgeSet e).toReal *
            (if v ∈ e.1 then (1 : ℝ) else 0)) ≤ (k₁ : ℝ) / (Fintype.card T.edgeSet : ℝ) := by
        have hpmf (e : T.edgeSet) :
            (Cslib.Probability.PMF.uniformOfFintype T.edgeSet e).toReal =
              ((Fintype.card T.edgeSet : ℝ))⁻¹ := by
          rw [Cslib.Probability.PMF.uniformOfFintype_apply]
          simp
        simp_rw [hpmf, ← Finset.mul_sum, Finset.sum_boole, inv_mul_eq_div]
        refine div_le_div_of_nonneg_right ?_ hE_pos.le
        have hdegv : (Finset.univ.filter fun e : T.edgeSet ↦ v ∈ e.1).card ≤ k₁ :=
          (card_edges_mem_vertex_le v).trans ((hdeg v).trans (le_max_left k 1))
        exact_mod_cast hdegv
      have hm_le : (m_max : ℝ) ≤ (C_len + 2) * (n : ℝ) := by
        dsimp only [m_max]; push_cast
        have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C_len * (n : ℝ))).le
        have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      have hEn2 : (n : ℝ) / 2 ≤ (Fintype.card T.edgeSet : ℝ) := by
        have : n ≤ 2 * Fintype.card T.edgeSet := by omega
        have hR : (n : ℝ) ≤ 2 * (Fintype.card T.edgeSet : ℝ) := by exact_mod_cast this
        linarith
      calc
        ∑ i : Fin m_max, ∑ e : T.edgeSet,
            ((Cslib.Probability.PMF.uniformOfFintype T.edgeSet e).toReal * score i e)
            ≤ ∑ _ : Fin m_max, ((k₁ : ℝ) / (Fintype.card T.edgeSet : ℝ)) :=
              Finset.sum_le_sum fun _ _ ↦ hinner
        _ = (m_max : ℝ) * ((k₁ : ℝ) / (Fintype.card T.edgeSet : ℝ)) := by simp
        _ ≤ ((C_len + 2) * (n : ℝ)) * ((k₁ : ℝ) / ((n : ℝ) / 2)) := by
              gcongr
        _ = 2 * (C_len + 2) * (k₁ : ℝ) := by
              have hn_ne : (n : ℝ) ≠ 0 := by positivity
              field_simp [hn_ne]
        _ ≤ μ₀ := le_max_right _ _
    have hsqrt_ge : 2 * μ₀ ≤ Real.sqrt n := by
      have h1 : (2 * μ₀) ^ 2 ≤ (n : ℝ) := by
        have : Nat.ceil ((2 * μ₀) ^ 2) ≤ n := le_trans (le_max_right _ _) hNalg_le
        exact (Nat.le_ceil _).trans (by exact_mod_cast this)
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity)] at this
    let δ : ℝ := Real.sqrt n / μ₀ - 1
    have hδ1 : 1 ≤ δ := by
      dsimp only [δ]
      rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hμ₀_pos]
      exact hsqrt_ge
    have h1d : (1 + δ) * μ₀ = Real.sqrt n := by
      dsimp only [δ]; field_simp [hμ₀_pos.ne']; ring
    have hch := Cslib.Probability.PMF.pi_sum_ge_one_add_mul
      (fun _ : Fin m_max ↦ Cslib.Probability.PMF.uniformOfFintype T.edgeSet)
      score hscore hmean_le (δ := δ) (by linarith)
    rw [Cslib.Probability.PMF.pi_uniformOfFintype, h1d] at hch
    have hchunk_eq : ∀ chunk : Fin m_max → T.edgeSet,
        BadHits (spliceChunk (τ f₀) f₀ chunk) →
        Real.sqrt n ≤ ∑ i : Fin m_max, score i (chunk i) := by
      intro chunk hbh
      have hpre : ∀ i : Fin M, i.val < τ f₀ → f₀ i = spliceChunk (τ f₀) f₀ chunk i := fun i hi ↦
        (spliceChunk_of_lt (τ f₀) f₀ chunk hi).symm
      have hτsp : τ (spliceChunk (τ f₀) f₀ chunk) = τ f₀ := (hstop f₀ _ hpre).symm
      have hτM := hbound f₀
      have hsum :
          ∑ i : Fin m_max, score i (chunk i) =
            ((Finset.univ.filter fun i : Fin m_max ↦
              v ∈ (sw (spliceChunk (τ f₀) f₀ chunk)
                (τ (spliceChunk (τ f₀) f₀ chunk) + i.val)).1).card : ℝ) := by
        rw [hτsp]
        simp only [score, Finset.sum_boole]
        congr 2
        refine Finset.filter_congr fun i _ ↦ ?_
        have hiM : τ f₀ + i.val < M := by omega
        dsimp only [sw]
        rw [extendSwaps_of_lt _ _ hiM,
          spliceChunk_of_mem (τ f₀) f₀ chunk (by dsimp; omega) (by dsimp; omega)]
        have heq : (⟨τ f₀ + i.val - τ f₀, by omega⟩ : Fin m_max) = i := by
          apply Fin.ext; dsimp; omega
        rw [heq]
      rwa [hsum]
    have hexp_bound : Real.exp (-(δ ^ 2 * μ₀ / (2 + δ))) ≤ Real.exp (-Real.sqrt n / 6) := by
      refine Real.exp_le_exp.mpr ?_
      have h2d : 0 < 2 + δ := by linarith
      have hstep1 : δ * μ₀ / 3 ≤ δ ^ 2 * μ₀ / (2 + δ) := by
        rw [div_le_div_iff₀ (by norm_num) h2d]
        nlinarith
      have hstep2 : Real.sqrt n / 6 ≤ δ * μ₀ / 3 := by
        have : δ * μ₀ = Real.sqrt n - μ₀ := by dsimp [δ]; field_simp [hμ₀_pos.ne']
        linarith
      linarith
    exact (toOuterMeasure_uniformOfFintype_mono hchunk_eq).trans (hch.trans hexp_bound)
  have hBadLen_le := hsteady hT hn hcard hNd_le hdeg enum st₀ hinit e₀ j M hj hM
  have h1 : Real.exp (-α_d * (n : ℝ)) ≤ Real.exp (-Real.sqrt n / 6) := by
    refine Real.exp_le_exp.mpr ?_
    have hsq : (1 / (6 * α_d)) ^ 2 ≤ (n : ℝ) := by
      have : Nat.ceil ((1 / (6 * α_d)) ^ 2) ≤ n := le_trans (le_max_left _ _) hNexp_le
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hsr : 1 / (6 * α_d) ≤ Real.sqrt n := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hmul := mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg n)
    rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hmul
    have : (1 / 6) * Real.sqrt n ≤ α_d * (n : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left hmul hαd0.le
      have hcancel : α_d * (1 / (6 * α_d) * Real.sqrt n) = 1 / 6 * Real.sqrt n := by
        field_simp [hαd0.ne']
      linarith
    linarith
  have h2 : 2 * Real.exp (-Real.sqrt n / 6) ≤ Real.exp (-(1 / 12) * Real.sqrt n) := by
    have hsq : (12 * Real.log 2) ^ 2 ≤ (n : ℝ) := by
      have : Nat.ceil ((12 * Real.log 2) ^ 2) ≤ n := le_trans (le_max_right _ _) hNexp_le
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have hsr : 12 * Real.log 2 ≤ Real.sqrt n := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at this
    have hlog2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    rw [← hlog2, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith
  calc
    ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
        {f |
          let E := AdversarialEvolver.ofSeq (A := trackingAlg T hn enum) (extendSwaps e₀ f)
          2 * Real.sqrt n <
            ((Finset.univ.filter fun l : L ↦
              (runExec hT (trackingAlg T hn enum) E 2 st₀
                (iterTime hT E (le_refl 2) st₀ hinit (j + 1))).hypLabeling l = v).card : ℝ)}).toReal
        ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
            {f | BadLen f ∨ BadHits f}).toReal :=
          toOuterMeasure_uniformOfFintype_mono himp
    _ ≤ ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
          {f | BadLen f}).toReal +
        ((Cslib.Probability.PMF.uniformOfFintype (Fin M → T.edgeSet)).toOuterMeasure
          {f | BadHits f}).toReal := toOuterMeasure_uniformOfFintype_or_le BadLen BadHits
    _ ≤ Real.exp (-α_d * (n : ℝ)) + Real.exp (-Real.sqrt n / 6) :=
          add_le_add hBadLen_le hBadHits_le
    _ ≤ Real.exp (-Real.sqrt n / 6) + Real.exp (-Real.sqrt n / 6) := by linarith
    _ = 2 * Real.exp (-Real.sqrt n / 6) := by ring
    _ ≤ Real.exp (-(1 / 12) * Real.sqrt n) := h2

/-- Deterministic quadratic bound for max-degree-`2` trees (paths), where the distance-layer
argument in `main.tex:362-367` holds verbatim: for any `M_T : L ≃ V`, `M_H : L → V`, and `v : V`,
`w ^ 2 ≤ 4 * overallDist T M_T M_H + 1` where `w = |{l | M_H l = v}|`. -/
theorem max_labels_at_vertex_path_bound {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L]
    {T : SimpleGraph V} (hT : T.IsTree) [DecidableRel T.Adj]
    (hdeg2 : ∀ u : V, T.degree u ≤ 2) (M_T : L ≃ V) (M_H : L → V) (v : V) :
    ((Finset.univ.filter fun l : L ↦ M_H l = v).card) ^ 2 ≤
      4 * overallDist T M_T M_H + 1 := by
  classical
  have hsphere : ∀ d : ℕ, 1 ≤ d → (Finset.univ.filter fun u : V ↦ T.dist v u = d).card ≤ 2 := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · have hsub : (Finset.univ.filter fun u : V ↦ T.dist v u = 1) ⊆ T.neighborFinset v := by
          intro u hu
          rw [SimpleGraph.mem_neighborFinset]
          exact SimpleGraph.dist_eq_one_iff_adj.mp (Finset.mem_filter.mp hu).2
        calc
          (Finset.univ.filter fun u : V ↦ T.dist v u = 1).card
              ≤ (T.neighborFinset v).card := Finset.card_le_card hsub
          _ = T.degree v := SimpleGraph.card_neighborFinset_eq_degree T v
          _ ≤ 2 := hdeg2 v
      · have hex_step (u : V) (hu : T.dist v u = d + 1) :
            ∃ x : V, T.Adj u x ∧ T.dist v x = d := by
          have huv : u ≠ v := by intro h; subst h; rw [SimpleGraph.dist_self] at hu; omega
          obtain ⟨x, ⟨hux, hxdist⟩, _⟩ := existsUnique_step_toward hT huv
          refine ⟨x, hux, ?_⟩
          rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := u) (v := v)] at hxdist
          omega
        let parent : V → V := fun u ↦
          if h : T.dist v u = d + 1 then (hex_step u h).choose else v
        have hinj :
            (Finset.univ.filter fun u : V ↦ T.dist v u = d + 1).card ≤
              (Finset.univ.filter fun x : V ↦ T.dist v x = d).card := by
          refine Finset.card_le_card_of_injOn parent ?_ ?_
          · intro u hu
            have hdu : T.dist v u = d + 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, parent,
              hdu, ↓reduceDIte]
            exact (hex_step u hdu).choose_spec.2
          · intro u₁ hu₁ u₂ hu₂ heq
            have hd1 : T.dist v u₁ = d + 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2
            have hd2 : T.dist v u₂ = d + 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)).2
            simp only [parent, hd1, hd2, ↓reduceDIte] at heq
            let x := (hex_step u₁ hd1).choose
            have hx_dist : T.dist v x = d := (hex_step u₁ hd1).choose_spec.2
            have hxu1 : T.Adj x u₁ := ((hex_step u₁ hd1).choose_spec.1).symm
            have hxu2 : T.Adj x u₂ := by
              have hxe : x = (hex_step u₂ hd2).choose := heq
              rw [hxe]
              exact ((hex_step u₂ hd2).choose_spec.1).symm
            have hxv : x ≠ v := by
              intro h; rw [h, SimpleGraph.dist_self] at hx_dist; omega
            obtain ⟨y, ⟨hxy, hydist⟩, _⟩ := existsUnique_step_toward hT hxv
            have hy_dist : T.dist v y = d - 1 := by
              rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (u := x) (v := v)] at hydist
              omega
            have hy_ne1 : y ≠ u₁ := by intro h; subst h; omega
            have hy_ne2 : y ≠ u₂ := by intro h; subst h; omega
            by_contra hne
            have hsub : ({y, u₁, u₂} : Finset V) ⊆ T.neighborFinset x := by
              intro z hz
              rw [SimpleGraph.mem_neighborFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact hxy
              · exact hxu1
              · exact hxu2
            have hcard3 : ({y, u₁, u₂} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hy_ne1, hy_ne2]),
                Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
            have hle : ({y, u₁, u₂} : Finset V).card ≤ 2 :=
              (Finset.card_le_card hsub).trans
                (by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg2 x)
            omega
        exact hinj.trans (ih hdpos)
  have hball : ∀ q : ℕ, (Finset.univ.filter fun u : V ↦ T.dist v u ≤ q).card ≤ 2 * q + 1 := by
    intro q
    induction q with
    | zero =>
      have hsub : (Finset.univ.filter fun u : V ↦ T.dist v u ≤ 0) ⊆ {v} := by
        intro u hu
        have h0 : T.dist v u = 0 := Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hu).2
        rw [Finset.mem_singleton]
        exact ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
          (not_not.mpr (hT.connected v u))).symm
      exact (Finset.card_le_card hsub).trans (by simp)
    | succ q ih =>
      have hsub : (Finset.univ.filter fun u : V ↦ T.dist v u ≤ q + 1) ⊆
          (Finset.univ.filter fun u : V ↦ T.dist v u ≤ q) ∪
            (Finset.univ.filter fun u : V ↦ T.dist v u = q + 1) := by
        intro u hu
        have hle := (Finset.mem_filter.mp hu).2
        rw [Finset.mem_union]
        by_cases hq : T.dist v u ≤ q
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := hsphere (q + 1) (by omega)
      omega
  let S_v : Finset L := Finset.univ.filter fun l : L ↦ M_H l = v
  let U : Finset V := S_v.image M_T
  have hU_card : U.card = S_v.card := Finset.card_image_of_injective S_v M_T.injective
  have hsum_le : ∑ u ∈ U, T.dist v u ≤ overallDist T M_T M_H := by
    rw [overallDist_eq_sum]
    have h1 : ∑ u ∈ U, T.dist v u = ∑ l ∈ S_v, T.dist (M_T l) (M_H l) := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ M_T.injective h)]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [(Finset.mem_filter.mp hl).2, SimpleGraph.dist_comm]
    rw [h1]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  let m : ℕ := U.card / 2
  have habel : ∑ q ∈ Finset.range m, (U.card - (2 * q + 1)) ≤ ∑ u ∈ U, T.dist v u := by
    have h1 :
        ∑ q ∈ Finset.range m, (U.filter fun u ↦ q < T.dist v u).card ≤ ∑ u ∈ U, T.dist v u := by
      have hswap :
          ∑ q ∈ Finset.range m, (U.filter fun u ↦ q < T.dist v u).card =
            ∑ u ∈ U, ((Finset.range m).filter (fun q ↦ q < T.dist v u)).card := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hsub : (Finset.range m).filter (fun q ↦ q < T.dist v u) ⊆ Finset.range (T.dist v u) :=
        fun q hq ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hq).2
      exact (Finset.card_le_card hsub).trans (by simp)
    refine le_trans ?_ h1
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hpart : U.card ≤
        (U.filter fun u ↦ T.dist v u ≤ q).card + (U.filter fun u ↦ q < T.dist v u).card := by
      have hsub : U ⊆ (U.filter fun u ↦ T.dist v u ≤ q) ∪ (U.filter fun u ↦ q < T.dist v u) := by
        intro u hu
        rw [Finset.mem_union]
        by_cases hq : T.dist v u ≤ q
        · exact Or.inl (Finset.mem_filter.mpr ⟨hu, hq⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨hu, by omega⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hle_ball : (U.filter fun u ↦ T.dist v u ≤ q).card ≤ 2 * q + 1 :=
      (Finset.card_le_card fun u hu ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩).trans (hball q)
    omega
  have hquad : U.card ^ 2 ≤ 4 * (∑ q ∈ Finset.range m, (U.card - (2 * q + 1))) + 1 := by
    have hgen : ∀ k : ℕ, 2 * k ≤ U.card →
        ∑ q ∈ Finset.range k, (U.card - (2 * q + 1)) = k * U.card - k ^ 2 := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ih (by omega)]
        have h1 : k ^ 2 ≤ k * U.card := by
          rw [sq]; exact Nat.mul_le_mul_left k (by omega)
        have h2 : (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        have h3 : (k + 1) * U.card = k * U.card + U.card := by ring
        omega
    rw [hgen m (by dsimp [m]; omega)]
    have hpar : U.card = 2 * m ∨ U.card = 2 * m + 1 := by dsimp [m]; omega
    rcases hpar with h | h <;> rw [h]
    · have : m * (2 * m) - m ^ 2 = m ^ 2 := by
        have : m * (2 * m) = 2 * m ^ 2 := by ring
        omega
      rw [this]; ring_nf; omega
    · have : m * (2 * m + 1) - m ^ 2 = m ^ 2 + m := by
        have : m * (2 * m + 1) = 2 * m ^ 2 + m := by ring
        omega
      rw [this]; ring_nf; omega
  rw [← hU_card]
  omega

end Papers.arxiv_2203_16264

end
