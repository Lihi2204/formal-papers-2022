module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roy Gotlib, Tali Kaufman, "List Agreement
   Expansion from Coboundary Expansion", arXiv:2210.15714, https://arxiv.org/abs/2210.15714.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15714.EmptyTriangles

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coboundary Testability of the Representation Complex

Formalizes Appendix A (`sec:on-the-testability-of-co-boundaries-in-the-representation-complex`,
including `subsec:the-attachment-map`,
`subsec:on-the-connection-between-a-co-cycle-and-its-attachment-map`,
and `subsec:bounding-the-distance-of-a-co-chain-from-the-co-boundaries`) and Lemma
`co-boundaries-in-representation-complex-are-testable` (Section 3, `main.tex:1236-1241`) of
Gotlib and Kaufman, *List Agreement Expansion from Coboundary Expansion* (`arXiv:2210.15714`).

## Main definitions

* `attachmentMap`: the `(k - 1)`-dimensional attachment `1`-cochain `f̌_{h}` of a cocycle
  `f ∈ Z¹(R̂ᵏ(K); G)` (`subsec:the-attachment-map`, `main.tex:2199`).
* `coboundaryTestBound`: the inductive linear bound `e_k(ε_▲, ε_△)` (`main.tex:2572-2645`).
* `emptyTriangleTestRejProb`: rejection probability `0.5 * (ε_▲(f) + ε_△(f))` of Algorithm
  `alg:empty-triangle-test` (`main.tex:2170-2178`, `main.tex:2503`).
* `coboundaryTestConst`: explicit testability constant `η(γ, k) = 2 * e_k(1, 1)`.

## Main results

* `restrictToCore_isOneCoboundary_of_isOneCocycle`: every cocycle of `R̂ᵏ(K)` restricts to a
  coboundary on every core subcomplex `R̂ᵏ_c(K)` (`main.tex:2184`).
* `cochain0_eq_mul_const_of_d0_eq`: uniqueness of `0`-potentials up to right multiplication on a
  connected complex (`co-boundary-charachterization`, `main.tex:2215`).
* `cochain1DistToCoboundary_attachmentMap_eq`: invariance of `dist(f̌_h, B¹)` under the choice of
  local coboundary potentials (`main.tex:2231`).
* `first_connection_to_lower_representation`, `first_connection_between_psi_f_and_tilde_f`, and
  `first_connection_literal_false`: repaired edge-disagreement characterization, its corollary, and
  counterexample to the literal `=` in `main.tex:2266`.
* `cochain1Dist_le_two_mul_ratio`: repaired `2k / (k + 1)` bound on `dist(f, f̃)` (`main.tex:2462`).
* `emptyTriangleError_attachmentMap` and `cochain2NormD1_attachmentMap_eq_emptyTriangleError`:
  exact empty-triangle and full-triangle identities for attachment maps (`main.tex:2508, 2553`).
* `coboundaryTestBound_closed_form` and `explicit_e_k_literal_false`: repaired closed-form
  expression for `e_k` and counterexample to the off-by-one limits in `main.tex:2609`.
* `cochain1DistToCoboundary_le_coboundaryTestBound`, `emptyTriangleTest_completeness`, and
  `emptyTriangleTest_soundness`: full proof of Lemma `e_k-bounds-the-distance`, Lemma
  `empty-triangle-test-tests-co-boundaries`, and Lemma
  `co-boundaries-in-representation-complex-are-testable` (`main.tex:1236, 2572, 2648`).
-/

public section

open Finset

namespace Papers.arxiv_2210_15714

variable {V : Type*} {d : ℕ}

section AttachmentMap

variable {G : Type*} [Group G]

/-! ### Local Coboundary Characterization and Attachment Maps (Appendix A.1) -/

/-- Lemma (Appendix A, `main.tex:2184-2193`): if `K` is a `γ`-coboundary expander with finite `G`
and `k + 2 ≤ d`, then every `1`-cocycle `f ∈ Z¹(R̂ᵏ(K); G)` restricts to a `1`-coboundary on every
core subcomplex `R̂ᵏ_c(K)`. -/
theorem restrictToCore_isOneCoboundary_of_isOneCocycle [DecidableEq V] [Finite G]
    (K : PureComplex V d) {k : ℕ} (hk : k + 2 ≤ d) {γ : ℝ}
    (hK : PureComplex.IsCoboundaryExpander K G γ)
    {f : TauCeti.Cochain (repComplex K k (by omega)).toTwoComplex G}
    (hf : PureComplex.IsOneCocycle (repComplex K k (by omega)) f)
    (c : Finset V) (hc : c ∈ K.facesOfCard k) :
    PureComplex.IsOneCoboundary (repComplexCore K (by omega) c hc)
      (restrictToCore K (by omega) c hc f) := by
  have hγ : 0 < γ := ((PureComplex.isCoboundaryExpander_iff K G γ).mp hK).1
  have hexp := (repComplexCore_expands K hk hK c hc).2
  have hcoc := (isOneCocycle_repComplex_iff K (by omega) f).mp hf c hc
  exact PureComplex.isOneCoboundary_of_isOneCocycle_of_expandsDim1 hγ hexp hcoc

/-- Existence of a family of local `0`-cochains `h c : Finset V → G` representing a cocycle
`f ∈ Z¹(R̂ᵏ(K); G)` on every core subcomplex `R̂ᵏ_c(K)`. -/
theorem exists_localCoboundaryFamily [DecidableEq V] [Finite G]
    (K : PureComplex V d) {k : ℕ} (hk : k + 2 ≤ d) {γ : ℝ}
    (hK : PureComplex.IsCoboundaryExpander K G γ)
    {f : TauCeti.Cochain (repComplex K k (by omega)).toTwoComplex G}
    (hf : PureComplex.IsOneCocycle (repComplex K k (by omega)) f) :
    ∃ h : Finset V → Finset V → G,
      ∀ u v : Finset V, (repComplex K k (by omega)).toTwoComplex.Adj u v →
        f u v = h (u ∩ v) u * (h (u ∩ v) v)⁻¹ := by
  classical
  have hex : ∀ c ∈ K.facesOfCard k,
      ∃ hc_fn : Finset V → G, ∀ u v : Finset V,
        (repComplex K k (by omega)).toTwoComplex.Adj u v → u ∩ v = c →
          f u v = hc_fn u * (hc_fn v)⁻¹ := by
    intro c hc
    have hcob := restrictToCore_isOneCoboundary_of_isOneCocycle K hk hK hf c hc
    obtain ⟨g, hg⟩ := (PureComplex.isOneCoboundary_iff_exists_d0 _ _).mp hcob
    refine ⟨g, fun u v huv hinter => ?_⟩
    have hadjc := adj_repComplexCore_of_adj_repComplex K (by omega) hc huv hinter
    have h1 := congrArg (fun α => α u v) hg
    rw [restrictToCore_apply_of_adj K (by omega) c hc f hadjc,
      PureComplex.d0_apply_of_adj _ g hadjc] at h1
    exact h1
  let h : Finset V → Finset V → G := fun c =>
    if hc : c ∈ K.facesOfCard k then (hex c hc).choose else fun _ => 1
  refine ⟨h, fun u v huv => ?_⟩
  have hcmem : u ∩ v ∈ K.facesOfCard k := inter_mem_facesOfCard_of_adj_repComplex K (by omega) huv
  simp only [h, hcmem, dite_true]
  exact (hex (u ∩ v) hcmem).choose_spec u v huv rfl

/-- Lemma `co-boundary-charachterization` (Appendix A.1, `main.tex:2215-2229`):
if the 1-skeleton of `K` is connected and `d₀ h₁ = d₀ h₂`, then there exists `σ : G` such that
`h₁ u = h₂ u * σ` on every vertex `u` of `K`. -/
theorem cochain0_eq_mul_const_of_d0_eq (K : PureComplex V d)
    (hconn : PureComplex.IsConnectedOneSkeleton K) {h₁ h₂ : V → G}
    (heq : PureComplex.d0 K h₁ = PureComplex.d0 K h₂) :
    ∃ σ : G, ∀ u : V, ({u} : Finset V) ∈ K.toComplex → h₁ u = h₂ u * σ := by
  obtain ⟨τ, hτK, hτcard⟩ := K.exists_top
  obtain ⟨u₀, hu₀τ⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
  have hu₀ : ({u₀} : Finset V) ∈ K.toComplex :=
    PreAbstractSimplicialComplex.singleton_mem_of_mem hτK hu₀τ
  refine ⟨(h₂ u₀)⁻¹ * h₁ u₀, fun u hu => ?_⟩
  have hreach : Relation.ReflTransGen K.toTwoComplex.Adj u₀ u :=
    (K.reachableInOneSkeleton_iff u₀ u).mp ((K.isConnectedOneSkeleton_iff).mp hconn u₀ u hu₀ hu)
  clear hu
  induction hreach with
  | refl => group
  | @tail b c _ hbc ih =>
    have hd : h₁ b * (h₁ c)⁻¹ = h₂ b * (h₂ c)⁻¹ := by
      have h1 := congrArg (fun α => α b c) heq
      rwa [PureComplex.d0_apply_of_adj K h₁ hbc, PureComplex.d0_apply_of_adj K h₂ hbc] at h1
    rw [ih] at hd
    have hinv : (h₂ u₀)⁻¹ * h₁ u₀ * (h₁ c)⁻¹ = (h₂ c)⁻¹ := by
      have := congrArg (fun x => (h₂ b)⁻¹ * x) hd
      simpa [mul_assoc] using this
    have hmul := congrArg (fun x => h₂ c * x * h₁ c) hinv
    simpa [mul_assoc] using hmul.symm

/-- The attachment map `f̌_h ∈ C¹(R̂^{k'}(K); G)` associated to a family of local potentials
`h c : Finset V → G` (Definition in Appendix A.1, `main.tex:2199-2210`):
`f̌_h(a, b) = (h a (a ∪ b))⁻¹ * h b (a ∪ b)`. -/
noncomputable def attachmentMap [DecidableEq V] (K : PureComplex V d) (k' : ℕ)
    (hk : k' ≤ d) (h : Finset V → Finset V → G) :
    TauCeti.Cochain (repComplex K k' hk).toTwoComplex G :=
  TauCeti.Cochain.ofFn (repComplex K k' hk).toTwoComplex
    (fun a b => (h a (a ∪ b))⁻¹ * h b (a ∪ b))
    (fun a b _ => by rw [union_comm b a]; group)

open TauCeti (Cochain) in
@[simp]
theorem attachmentMap_apply_of_adj [DecidableEq V] (K : PureComplex V d) (k' : ℕ)
    (hk : k' ≤ d) (h : Finset V → Finset V → G) {a b : Finset V}
    (hab : (repComplex K k' hk).toTwoComplex.Adj a b) :
    attachmentMap K k' hk h a b = (h a (a ∪ b))⁻¹ * h b (a ∪ b) :=
  Cochain.ofFn_apply_of_adj (X := (repComplex K k' hk).toTwoComplex) _ hab

/-- Lemma (Appendix A.1, `main.tex:2231-2258`): the distance `dist(f̌_h, B¹(R̂^{k'}(K); G))` is
invariant under the choice of local coboundary potentials `h` representing a cocycle
`f ∈ Z¹(R̂^{k'+1}(K); G)`. -/
theorem cochain1DistToCoboundary_attachmentMap_eq [DecidableEq V] [Finite G]
    (K : PureComplex V d) {k' : ℕ} (hk : k' + 3 ≤ d) {γ : ℝ}
    (hK : PureComplex.IsCoboundaryExpander K G γ)
    {f : TauCeti.Cochain (repComplex K (k' + 1) (by omega)).toTwoComplex G}
    {h₁ h₂ : Finset V → Finset V → G}
    (hh₁ : ∀ u v, (repComplex K (k' + 1) (by omega)).toTwoComplex.Adj u v →
      f u v = h₁ (u ∩ v) u * (h₁ (u ∩ v) v)⁻¹)
    (hh₂ : ∀ u v, (repComplex K (k' + 1) (by omega)).toTwoComplex.Adj u v →
      f u v = h₂ (u ∩ v) u * (h₂ (u ∩ v) v)⁻¹) :
    PureComplex.cochain1DistToCoboundary (repComplex K k' (by omega))
        (attachmentMap K k' (by omega) h₁) =
      PureComplex.cochain1DistToCoboundary (repComplex K k' (by omega))
        (attachmentMap K k' (by omega) h₂) := by
  classical
  by_cases hnt : Nontrivial G
  · have hγ : 0 < γ := ((PureComplex.isCoboundaryExpander_iff K G γ).mp hK).1
    -- On every core `c ∈ K.facesOfCard (k' + 1)`, `h₂ c u = h₁ c u * σ c` for a constant `σ c`.
    have hex_σ : ∀ c ∈ K.facesOfCard (k' + 1),
        ∃ σ : G, ∀ u : Finset V, u ∈ K.facesOfDim (k' + 1) → c ⊆ u →
          h₂ c u = h₁ c u * σ := by
      intro c hc
      have hconn : PureComplex.IsConnectedOneSkeleton (repComplexCore K (by omega) c hc) :=
        PureComplex.isConnectedOneSkeleton_of_expandsDim0 hγ
          (repComplexCore_expands K (by omega) hK c hc).1
      have hd0_eq :
          PureComplex.d0 (repComplexCore K (by omega) c hc) (h₂ c) =
            PureComplex.d0 (repComplexCore K (by omega) c hc) (h₁ c) := by
        ext u v huv
        have ⟨hadj, hinter⟩ := adj_repComplex_of_adj_repComplexCore K (by omega) hc huv
        rw [PureComplex.d0_apply_of_adj _ (h₂ c) huv, PureComplex.d0_apply_of_adj _ (h₁ c) huv,
          ← hinter, ← hh₂ u v hadj, ← hh₁ u v hadj]
      obtain ⟨σ, hσ⟩ := cochain0_eq_mul_const_of_d0_eq _ hconn hd0_eq
      refine ⟨σ, fun u hu hcu => hσ u ((mem_repComplexCore_iff K (by omega) hc).mpr
        ⟨(mem_repComplex_dim0 K (by omega)).mpr hu, fun v hv => by rwa [mem_singleton.mp hv]⟩)⟩
    let σ : Finset V → G := fun c =>
      if hc : c ∈ K.facesOfCard (k' + 1) then (hex_σ c hc).choose else 1
    have hσ_eq : ∀ {c u : Finset V}, c ∈ K.facesOfCard (k' + 1) →
        u ∈ K.facesOfDim (k' + 1) → c ⊆ u → h₂ c u = h₁ c u * σ c := by
      intro c u hc hu hcu
      simp only [σ, hc, dite_true]
      exact (hex_σ c hc).choose_spec u hu hcu
    -- For every `0`-cochain `φ`, twisting `φ a ↦ (σ a)⁻¹ * φ a` preserves distance exactly.
    have hdist_twist : ∀ φ : Finset V → G,
        PureComplex.cochain1Dist (repComplex K k' (by omega))
            (attachmentMap K k' (by omega) h₂)
            (PureComplex.d0 (repComplex K k' (by omega)) (fun a => (σ a)⁻¹ * φ a)) =
          PureComplex.cochain1Dist (repComplex K k' (by omega))
            (attachmentMap K k' (by omega) h₁)
            (PureComplex.d0 (repComplex K k' (by omega)) φ) := by
      intro φ
      rw [PureComplex.cochain1Dist_eq, PureComplex.cochain1Dist_eq]
      congr 1
      ext e
      simp only [mem_filter]
      refine and_congr_right fun he => exists_congr fun a => and_congr_right fun ha =>
        exists_congr fun b => and_congr_right fun hb => ?_
      by_cases hab : a = b
      · subst hab; simp
      have hadj := (repComplex K k' (by omega)).toTwoComplex.adj_of_mem_edges
        ((repComplex K k' (by omega)).toTwoComplex_edges ▸ he) ha hb hab
      have ⟨_, ha_dim, hb_dim, hab_dim, _⟩ := (repComplex_adj_iff K (by omega)).mp hadj
      have ha_card : a ∈ K.facesOfCard (k' + 1) := K.facesOfDim_eq_facesOfCard k' ▸ ha_dim
      have hb_card : b ∈ K.facesOfCard (k' + 1) := K.facesOfDim_eq_facesOfCard k' ▸ hb_dim
      rw [attachmentMap_apply_of_adj K k' (by omega) h₂ hadj,
        attachmentMap_apply_of_adj K k' (by omega) h₁ hadj,
        PureComplex.d0_apply_of_adj _ _ hadj, PureComplex.d0_apply_of_adj _ _ hadj,
        hσ_eq ha_card hab_dim subset_union_left, hσ_eq hb_card hab_dim subset_union_right]
      constructor <;> intro hne heq <;> apply hne
      · have := congrArg (fun x => (σ a)⁻¹ * x * σ b) heq
        simpa [mul_assoc] using this
      · have := congrArg (fun x => σ a * x * (σ b)⁻¹) heq
        simpa [mul_assoc] using this
    apply le_antisymm
    · obtain ⟨φ_cob, hφ_cob, hφ_dist⟩ :=
        PureComplex.exists_cochain1Dist_eq_distToCoboundary (repComplex K k' (by omega))
          (attachmentMap K k' (by omega) h₂)
      obtain ⟨φ, rfl⟩ := (PureComplex.isOneCoboundary_iff_exists_d0 _ _).mp hφ_cob
      have hback : (fun a => (σ a)⁻¹ * (σ a * φ a)) = φ := by ext a; group
      rw [← hφ_dist, ← hback, hdist_twist (fun a => σ a * φ a)]
      exact PureComplex.cochain1DistToCoboundary_le _ _ _
        ((PureComplex.isOneCoboundary_iff_exists_d0 _ _).mpr ⟨_, rfl⟩)
    · obtain ⟨φ_cob, hφ_cob, hφ_dist⟩ :=
        PureComplex.exists_cochain1Dist_eq_distToCoboundary (repComplex K k' (by omega))
          (attachmentMap K k' (by omega) h₁)
      obtain ⟨φ, rfl⟩ := (PureComplex.isOneCoboundary_iff_exists_d0 _ _).mp hφ_cob
      rw [← hφ_dist, ← hdist_twist φ]
      exact PureComplex.cochain1DistToCoboundary_le _ _ _
        ((PureComplex.isOneCoboundary_iff_exists_d0 _ _).mpr ⟨_, rfl⟩)
  · -- Degenerate case `Subsingleton G`: every cochain equals `1`, so both distances are `0`.
    have hsub : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
    have h1 : attachmentMap K k' (by omega) h₁ = 1 := by
      ext a b _; exact hsub.elim _ _
    have h2 : attachmentMap K k' (by omega) h₂ = 1 := by
      ext a b _; exact hsub.elim _ _
    rw [h1, h2]

/-- Repaired Lemma `first-connection-to-lower-representation` (Appendix A.1, `main.tex:2261-2284`):
for a cocycle `f` represented locally by `h`, `f̌ = attachmentMap h`, a coboundary `φ = d₀ g̃` on
`R̂^{k'}(K)`, canonical cores `coreOf u ∈ u.powersetCard (k' + 1)`,
`g u = h (coreOf u) u * g̃ (coreOf u)`,
`f̃ = d₀ g`, and `ψ a b := (φ a b)⁻¹ * f̌ a b`:
on every edge `(u, v)` of `R̂^{k' + 1}(K)`,
`f u v ≠ f̃ u v ↔ ψ (coreOf u) (u ∩ v) ≠ ψ (coreOf v) (u ∩ v)`. -/
theorem first_connection_to_lower_representation [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d)
    {f : TauCeti.Cochain (repComplex K (k' + 1) hk).toTwoComplex G}
    (h : Finset V → Finset V → G)
    (hh : ∀ u v, (repComplex K (k' + 1) hk).toTwoComplex.Adj u v →
      f u v = h (u ∩ v) u * (h (u ∩ v) v)⁻¹)
    (gTilde : Finset V → G) (coreOf : Finset V → Finset V)
    (hcore : ∀ u ∈ K.facesOfDim (k' + 1), coreOf u ∈ u.powersetCard (k' + 1))
    {u v : Finset V} (huv : (repComplex K (k' + 1) hk).toTwoComplex.Adj u v) :
    let fLow := attachmentMap K k' (by omega) h
    let φ := PureComplex.d0 (repComplex K k' (by omega)) gTilde
    let ψ : Finset V → Finset V → G := fun a b => (φ a b)⁻¹ * fLow a b
    let fTilde := PureComplex.d0 (repComplex K (k' + 1) hk)
      (fun x => h (coreOf x) x * gTilde (coreOf x))
    f u v ≠ fTilde u v ↔ ψ (coreOf u) (u ∩ v) ≠ ψ (coreOf v) (u ∩ v) := by
  intro fLow φ ψ fTilde
  have ⟨_, hu, hv, _, hinter_card⟩ := (repComplex_adj_iff K hk).mp huv
  -- Helper: for any `x ∈ K(k' + 1)` and `m ∈ x.powersetCard (k' + 1)`,
  -- `(h (coreOf x) x)⁻¹ * h m x = gTilde (coreOf x) * (gTilde m)⁻¹ * ψ (coreOf x) m`.
  have hstep : ∀ {x m : Finset V}, x ∈ K.facesOfDim (k' + 1) →
      m ∈ x.powersetCard (k' + 1) →
      (h (coreOf x) x)⁻¹ * h m x = gTilde (coreOf x) * (gTilde m)⁻¹ * ψ (coreOf x) m := by
    intro x m hx hm
    have hx_card : x.card = k' + 2 := ((K.mem_facesOfDim (k' + 1)).mp hx).2
    have hx_K : x ∈ K.toComplex := ((K.mem_facesOfDim (k' + 1)).mp hx).1
    obtain ⟨hcx_sub, hcx_card⟩ := mem_powersetCard.mp (hcore x hx)
    obtain ⟨hm_sub, hm_card⟩ := mem_powersetCard.mp hm
    by_cases heq : coreOf x = m
    · subst heq
      simp only [ψ, TauCeti.Cochain.apply_self, inv_one, mul_one, mul_inv_cancel, inv_mul_cancel]
    · have hunion : coreOf x ∪ m = x := by
        have hss : coreOf x ⊂ coreOf x ∪ m := Finset.ssubset_iff_subset_ne.mpr
          ⟨subset_union_left, fun h => heq (Finset.eq_of_subset_of_card_le
            (subset_union_right.trans h.symm.subset) (by omega)).symm⟩
        have := Finset.card_lt_card hss
        exact Finset.eq_of_subset_of_card_le (union_subset hcx_sub hm_sub) (by omega)
      have hinter : (coreOf x ∩ m).card = k' := by
        have := Finset.card_union_add_card_inter (coreOf x) m
        rw [hunion, hx_card, hcx_card, hm_card] at this; omega
      have hadj : (repComplex K k' (by omega)).toTwoComplex.Adj (coreOf x) m := by
        refine (repComplex_adj_iff K (by omega)).mpr ⟨heq, ?_, ?_, by rw [hunion]; exact hx, hinter⟩
        · exact (K.mem_facesOfDim k').mpr
            ⟨(K.toComplex.isRelLowerSet_faces hx_K).2 hcx_sub (Finset.card_pos.mp (by omega)),
              hcx_card⟩
        · exact (K.mem_facesOfDim k').mpr
            ⟨(K.toComplex.isRelLowerSet_faces hx_K).2 hm_sub (Finset.card_pos.mp (by omega)),
              hm_card⟩
      have hfLow_eq : fLow (coreOf x) m = (h (coreOf x) x)⁻¹ * h m x := by
        rw [show fLow = attachmentMap K k' (by omega) h from rfl,
          attachmentMap_apply_of_adj K k' (by omega) h hadj, hunion]
      have hφ_eq : φ (coreOf x) m = gTilde (coreOf x) * (gTilde m)⁻¹ :=
        PureComplex.d0_apply_of_adj _ gTilde hadj
      have hmul : φ (coreOf x) m * ψ (coreOf x) m = fLow (coreOf x) m := by
        simp only [ψ]; group
      rw [← hfLow_eq, ← hmul, hφ_eq]
  have hm_u : u ∩ v ∈ u.powersetCard (k' + 1) :=
    mem_powersetCard.mpr ⟨inter_subset_left, hinter_card⟩
  have hm_v : u ∩ v ∈ v.powersetCard (k' + 1) :=
    mem_powersetCard.mpr ⟨inter_subset_right, hinter_card⟩
  have hsu := hstep hu hm_u
  have hsv := hstep hv hm_v
  have hsv_inv : (h (u ∩ v) v)⁻¹ * h (coreOf v) v =
      (ψ (coreOf v) (u ∩ v))⁻¹ * gTilde (u ∩ v) * (gTilde (coreOf v))⁻¹ := by
    have := congrArg Inv.inv hsv
    simpa [mul_assoc] using this
  rw [not_iff_not, hh u v huv, PureComplex.d0_apply_of_adj _ _ huv]
  constructor
  · intro heq
    have hconj : (h (coreOf u) u)⁻¹ * (h (u ∩ v) u * (h (u ∩ v) v)⁻¹) * h (coreOf v) v =
        gTilde (coreOf u) * (gTilde (coreOf v))⁻¹ := by
      have := congrArg (fun x => (h (coreOf u) u)⁻¹ * x * h (coreOf v) v) heq
      simpa [mul_assoc] using this
    have hprod : ((h (coreOf u) u)⁻¹ * h (u ∩ v) u) * ((h (u ∩ v) v)⁻¹ * h (coreOf v) v) =
        gTilde (coreOf u) * (gTilde (coreOf v))⁻¹ := by
      simpa [mul_assoc] using hconj
    rw [hsu, hsv_inv] at hprod
    have hmid : (gTilde (u ∩ v))⁻¹ * (ψ (coreOf u) (u ∩ v) * (ψ (coreOf v) (u ∩ v))⁻¹) *
        gTilde (u ∩ v) = 1 := by
      have := congrArg (fun x => (gTilde (coreOf u))⁻¹ * x * gTilde (coreOf v)) hprod
      simpa [mul_assoc] using this
    have h1 : ψ (coreOf u) (u ∩ v) * (ψ (coreOf v) (u ∩ v))⁻¹ = 1 := by
      have := congrArg (fun x => gTilde (u ∩ v) * x * (gTilde (u ∩ v))⁻¹) hmid
      simpa [mul_assoc] using this
    exact eq_of_mul_inv_eq_one h1
  · intro heq
    have hprod : ((h (coreOf u) u)⁻¹ * h (u ∩ v) u) * ((h (u ∩ v) v)⁻¹ * h (coreOf v) v) =
        gTilde (coreOf u) * (gTilde (coreOf v))⁻¹ := by
      rw [hsu, hsv_inv, heq]
      group
    have := congrArg (fun x => h (coreOf u) u * x * (h (coreOf v) v)⁻¹) hprod
    simpa [mul_assoc] using this

/-- Corollary `first-connection-between-psi-f-and-tilde-f` (Appendix A.1, `main.tex:2286-2296`):
if `f u v ≠ f̃ u v`, then either `f̌ (coreOf u) (u ∩ v) ≠ φ (coreOf u) (u ∩ v)` or
`f̌ (coreOf v) (u ∩ v) ≠ φ (coreOf v) (u ∩ v)`. -/
theorem first_connection_between_psi_f_and_tilde_f [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 1 ≤ d)
    {f : TauCeti.Cochain (repComplex K (k' + 1) hk).toTwoComplex G}
    (h : Finset V → Finset V → G)
    (hh : ∀ u v, (repComplex K (k' + 1) hk).toTwoComplex.Adj u v →
      f u v = h (u ∩ v) u * (h (u ∩ v) v)⁻¹)
    (gTilde : Finset V → G) (coreOf : Finset V → Finset V)
    (hcore : ∀ u ∈ K.facesOfDim (k' + 1), coreOf u ∈ u.powersetCard (k' + 1))
    {u v : Finset V} (huv : (repComplex K (k' + 1) hk).toTwoComplex.Adj u v)
    (hne : f u v ≠
      PureComplex.d0 (repComplex K (k' + 1) hk) (fun x => h (coreOf x) x * gTilde (coreOf x)) u v) :
    let fLow := attachmentMap K k' (by omega) h
    let φ := PureComplex.d0 (repComplex K k' (by omega)) gTilde
    fLow (coreOf u) (u ∩ v) ≠ φ (coreOf u) (u ∩ v) ∨
      fLow (coreOf v) (u ∩ v) ≠ φ (coreOf v) (u ∩ v) := by
  intro fLow φ
  have hpsi := (first_connection_to_lower_representation K hk h hh gTilde coreOf hcore huv).mp hne
  by_contra hboth
  push Not at hboth
  dsimp only [fLow, φ] at hboth
  apply hpsi
  simp only [hboth.1, hboth.2, inv_mul_cancel]

/-- Counterexample showing that the literal `=` in Lemma `first-connection-to-lower-representation`
(`main.tex:2266`) fails even for trivial cochains `f = f̃ = 1` on `Δ₂` (`d = 2, k = 1`):
the LHS `dist(f, f̃)` is `0`, whereas the literal RHS set `{e | ψ = φ⁻¹ ψ φ}` contains every edge
and has norm `1`. -/
theorem first_connection_literal_false :
    ∃ (K : PureComplex (Fin 3) 2)
      (f : TauCeti.Cochain (repComplex K 1 (by omega)).toTwoComplex (Equiv.Perm (Fin 2)))
      (h : Finset (Fin 3) → Finset (Fin 3) → Equiv.Perm (Fin 2))
      (gTilde : Finset (Fin 3) → Equiv.Perm (Fin 2)) (coreOf : Finset (Fin 3) → Finset (Fin 3)),
      (∀ u v, (repComplex K 1 (by omega)).toTwoComplex.Adj u v →
        f u v = h (u ∩ v) u * (h (u ∩ v) v)⁻¹) ∧
      (∀ u ∈ K.facesOfDim 1, coreOf u ∈ u.powersetCard 1) ∧
      let fLow := attachmentMap K 0 (by omega) h
      let φ := PureComplex.d0 (repComplex K 0 (by omega)) gTilde
      let ψ : Finset (Fin 3) → Finset (Fin 3) → Equiv.Perm (Fin 2) :=
        fun a b => (φ a b)⁻¹ * fLow a b
      let fTilde := PureComplex.d0 (repComplex K 1 (by omega))
        (fun x => h (coreOf x) x * gTilde (coreOf x))
      PureComplex.cochain1Dist (repComplex K 1 (by omega)) f fTilde ≠
        (repComplex K 1 (by omega)).faceNorm
          (((repComplex K 1 (by omega)).facesOfDim 1).filter (fun e =>
            ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
              ψ (coreOf u) (u ∩ v) = (φ (coreOf v) (u ∩ v))⁻¹ * ψ (coreOf v) (u ∩ v) *
                φ (coreOf v) (u ∩ v))) := by
  classical
  let K : PureComplex (Fin 3) 2 :=
    { toComplex :=
        { faces := {σ : Finset (Fin 3) | σ.Nonempty}
          isRelLowerSet_faces := fun _ h => ⟨h, fun _ _ hne => hne⟩ }
      finite_faces := Set.toFinite _
      card_le := fun σ _ => by
        have := Finset.card_le_univ σ
        simpa using this
      exists_top_superset := fun σ _ =>
        ⟨Finset.univ, Finset.univ_nonempty, by simp, Finset.subset_univ σ⟩
      exists_top := ⟨Finset.univ, Finset.univ_nonempty, by simp⟩ }
  let coreOf : Finset (Fin 3) → Finset (Fin 3) := fun u =>
    if h : u.Nonempty then {h.choose} else ∅
  refine ⟨K, 1, fun _ _ => 1, fun _ => 1, coreOf, ?_, ?_, ?_⟩
  · intro u v _; simp
  · intro u hu
    have hne : u.Nonempty := Finset.card_pos.mp (by rw [((K.mem_facesOfDim 1).mp hu).2]; omega)
    simp only [coreOf, hne, dite_true, mem_powersetCard, singleton_subset_iff, card_singleton,
      and_true]
    exact hne.choose_spec
  · dsimp only
    have hfTilde : PureComplex.d0 (repComplex K 1 (by omega))
        (fun _ => (1 : Equiv.Perm (Fin 2)) * 1) = 1 := by
      ext u v huv
      rw [PureComplex.d0_apply_of_adj _ _ huv, TauCeti.Cochain.one_apply]
      simp
    rw [hfTilde, PureComplex.cochain1Dist_self]
    have h1 : attachmentMap K 0 (by omega) (fun _ _ => (1 : Equiv.Perm (Fin 2))) = 1 := by
      ext a b hadj
      rw [attachmentMap_apply_of_adj K 0 (by omega) _ hadj, TauCeti.Cochain.one_apply]
      simp
    have h2 : PureComplex.d0 (repComplex K 0 (by omega))
        (fun _ => (1 : Equiv.Perm (Fin 2))) = 1 := by
      ext a b hadj
      rw [PureComplex.d0_apply_of_adj _ _ hadj, TauCeti.Cochain.one_apply]
      simp
    have hfilt :
        ((repComplex K 1 (by omega)).facesOfDim 1).filter (fun e =>
            ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
              ((PureComplex.d0 (repComplex K 0 (by omega))
                  (fun _ => (1 : Equiv.Perm (Fin 2)))) (coreOf u) (u ∩ v))⁻¹ *
                attachmentMap K 0 (by omega)
                  (fun _ _ => (1 : Equiv.Perm (Fin 2))) (coreOf u) (u ∩ v) =
              ((PureComplex.d0 (repComplex K 0 (by omega))
                  (fun _ => (1 : Equiv.Perm (Fin 2)))) (coreOf v) (u ∩ v))⁻¹ *
                (((PureComplex.d0 (repComplex K 0 (by omega))
                    (fun _ => (1 : Equiv.Perm (Fin 2)))) (coreOf v) (u ∩ v))⁻¹ *
                  attachmentMap K 0 (by omega)
                    (fun _ _ => (1 : Equiv.Perm (Fin 2))) (coreOf v) (u ∩ v)) *
                (PureComplex.d0 (repComplex K 0 (by omega))
                  (fun _ => (1 : Equiv.Perm (Fin 2)))) (coreOf v) (u ∩ v)) =
          (repComplex K 1 (by omega)).facesOfDim 1 := by
      ext e
      simp only [mem_filter, and_iff_left_iff_imp]
      intro _ u _ v _ _
      simp [h1, h2]
    rw [hfilt, (repComplex K 1 (by omega)).faceNorm_eq_sum,
      (repComplex K 1 (by omega)).sum_weight_facesOfDim (by omega)]
    norm_num

/-! ### Repaired `2k / (k + 1)` Distance Bound (Appendix A.3) -/

/-- Repaired Lemma `main.tex:2462-2485`:
given a cocycle `f ∈ Z¹(R̂^{k'+1}(K); G)` with local potentials `h`, attachment map `f̌`, and a
coboundary `φ = d₀ g̃` on `R̂^{k'}(K)`, there is a coboundary `f̃ ∈ B¹(R̂^{k'+1}(K); G)` such that
`dist_{R̂^{k'+1}}(f, f̃) ≤ 2 * ((k' + 1) / (k' + 2)) * dist_{R̂^{k'}}(f̌, φ)`
(repairing the statement typo `2k/(k-1)` in `main.tex:2467` to `2k/(k+1)` as proved in
`main.tex:2479`). -/
theorem cochain1Dist_le_two_mul_ratio [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' + 2 ≤ d)
    {f : TauCeti.Cochain (repComplex K (k' + 1) (by omega)).toTwoComplex G}
    (h : Finset V → Finset V → G)
    (hh : ∀ u v, (repComplex K (k' + 1) (by omega)).toTwoComplex.Adj u v →
      f u v = h (u ∩ v) u * (h (u ∩ v) v)⁻¹)
    (gTilde : Finset V → G) :
    PureComplex.cochain1DistToCoboundary (repComplex K (k' + 1) (by omega)) f ≤
      (2 * ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) *
        PureComplex.cochain1Dist (repComplex K k' (by omega))
          (attachmentMap K k' (by omega) h)
          (PureComplex.d0 (repComplex K k' (by omega)) gTilde) := by
  classical
  let fLow := attachmentMap K k' (by omega) h
  let φ := PureComplex.d0 (repComplex K k' (by omega)) gTilde
  obtain ⟨coreOf, hcore, hcore_bound⟩ := exists_canonicalCores_le K (by omega) fLow φ
  let fTilde := PureComplex.d0 (repComplex K (k' + 1) (by omega))
    (fun x => h (coreOf x) x * gTilde (coreOf x))
  refine (PureComplex.cochain1DistToCoboundary_le _ f fTilde
    ((PureComplex.isOneCoboundary_iff_exists_d0 _ _).mpr ⟨_, rfl⟩)).trans ?_
  -- Embed the disagreeing edges of `(f, fTilde)` into the union over `u` and bad cores `c`.
  let Ediff := ((repComplex K (k' + 1) (by omega)).facesOfDim 1).filter
    (fun e => ∃ u ∈ e, ∃ v ∈ e, f u v ≠ fTilde u v)
  let badEdges : Finset V → Finset V → Finset (Finset (Finset V)) := fun u c =>
    ((K.facesOfDim (k' + 1)).filter
      (fun u' => (repComplex K (k' + 1) (by omega)).toTwoComplex.Adj u u' ∧ u ∩ u' = c)).image
      (fun u' => ({u, u'} : Finset (Finset V)))
  let badForU : Finset V → Finset (Finset (Finset V)) := fun u =>
    ((u.powersetCard (k' + 1)).filter
      (fun c => c ≠ coreOf u ∧ fLow (coreOf u) c ≠ φ (coreOf u) c)).biUnion (badEdges u)
  have hsub : Ediff ⊆ (K.facesOfDim (k' + 1)).biUnion badForU := by
    intro e he
    obtain ⟨he1, u, hu, v, hv, hne⟩ := mem_filter.mp he
    have huv_ne : u ≠ v := by rintro rfl; exact hne (by simp)
    have hadj := (repComplex K (k' + 1) (by omega)).toTwoComplex.adj_of_mem_edges
      ((repComplex K (k' + 1) (by omega)).toTwoComplex_edges ▸ he1) hu hv huv_ne
    have hcard : e.card = 2 := ((repComplex K (k' + 1) (by omega)).mem_facesOfDim 1).mp he1 |>.2
    have he_eq : e = {u, v} := (Finset.eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hu, singleton_subset_iff.mpr hv⟩)
      (by rw [hcard, Finset.card_pair huv_ne])).symm
    have ⟨_, hu_dim, hv_dim, _, hinter_card⟩ := (repComplex_adj_iff K (by omega)).mp hadj
    have hdisj := first_connection_between_psi_f_and_tilde_f K (by omega) h hh gTilde coreOf hcore
      hadj hne
    rcases hdisj with hbad_u | hbad_v
    · have hne_c : u ∩ v ≠ coreOf u := by
        intro heqc; rw [heqc] at hbad_u; exact hbad_u (by simp)
      refine mem_biUnion.mpr ⟨u, hu_dim, mem_biUnion.mpr ⟨u ∩ v, mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨inter_subset_left, hinter_card⟩, hne_c, hbad_u⟩,
        mem_image.mpr ⟨v, mem_filter.mpr ⟨hv_dim, hadj, rfl⟩, he_eq.symm⟩⟩⟩
    · have hne_c : u ∩ v ≠ coreOf v := by
        intro heqc; rw [heqc] at hbad_v; exact hbad_v (by simp)
      refine mem_biUnion.mpr ⟨v, hv_dim, mem_biUnion.mpr ⟨u ∩ v, mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨inter_subset_right, hinter_card⟩, hne_c, hbad_v⟩,
        mem_image.mpr ⟨u, mem_filter.mpr ⟨hu_dim, hadj.symm, inter_comm v u⟩,
          by rw [pair_comm v u, he_eq]⟩⟩⟩
  rw [PureComplex.cochain1Dist_eq]
  calc (repComplex K (k' + 1) (by omega)).faceNorm Ediff
      ≤ (repComplex K (k' + 1) (by omega)).faceNorm ((K.facesOfDim (k' + 1)).biUnion badForU) :=
        (repComplex K (k' + 1) (by omega)).faceNorm_mono hsub
    _ ≤ ∑ u ∈ K.facesOfDim (k' + 1), (repComplex K (k' + 1) (by omega)).faceNorm (badForU u) :=
        (repComplex K (k' + 1) (by omega)).faceNorm_biUnion_le (K.facesOfDim (k' + 1)) badForU
    _ ≤ ∑ u ∈ K.facesOfDim (k' + 1),
          ∑ c ∈ (u.powersetCard (k' + 1)).filter
              (fun c => c ≠ coreOf u ∧ fLow (coreOf u) c ≠ φ (coreOf u) c),
            ((k' + 1 : ℕ) : ℝ) * (repComplex K k' (by omega)).weight {coreOf u, c} := by
        refine Finset.sum_le_sum fun u hu => ?_
        calc (repComplex K (k' + 1) (by omega)).faceNorm (badForU u)
            ≤ ∑ c ∈ (u.powersetCard (k' + 1)).filter
                  (fun c => c ≠ coreOf u ∧ fLow (coreOf u) c ≠ φ (coreOf u) c),
                (repComplex K (k' + 1) (by omega)).faceNorm (badEdges u c) :=
              (repComplex K (k' + 1) (by omega)).faceNorm_biUnion_le _ (badEdges u)
          _ ≤ ∑ c ∈ (u.powersetCard (k' + 1)).filter
                  (fun c => c ≠ coreOf u ∧ fLow (coreOf u) c ≠ φ (coreOf u) c),
                ((k' + 1 : ℕ) : ℝ) * (repComplex K k' (by omega)).weight {coreOf u, c} := by
              refine Finset.sum_le_sum fun c hc => ?_
              obtain ⟨hc_pc, hne_c, _⟩ := mem_filter.mp hc
              rw [PureComplex.faceNorm_eq_sum]
              calc ∑ e ∈ badEdges u c, (repComplex K (k' + 1) (by omega)).weight e
                  ≤ ∑ u' ∈ (K.facesOfDim (k' + 1)).filter
                        (fun u' => (repComplex K (k' + 1) (by omega)).toTwoComplex.Adj u u' ∧
                          u ∩ u' = c),
                      (repComplex K (k' + 1) (by omega)).weight {u, u'} :=
                    Finset.sum_image_le_of_nonneg fun _ _ =>
                      (repComplex K (k' + 1) (by omega)).weight_nonneg _
                _ = ((k' + 1 : ℕ) : ℝ) * (repComplex K k' (by omega)).weight {coreOf u, c} :=
                    sum_weight_edges_with_core_eq K hk hu (hcore u hu) hc_pc hne_c.symm
    _ = ((k' + 1 : ℕ) : ℝ) * ∑ u ∈ K.facesOfDim (k' + 1),
          ∑ c ∈ (u.powersetCard (k' + 1)).filter
              (fun c => c ≠ coreOf u ∧ fLow (coreOf u) c ≠ φ (coreOf u) c),
            (repComplex K k' (by omega)).weight {coreOf u, c} := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    _ ≤ ((k' + 1 : ℕ) : ℝ) * ((2 / ((k' + 2 : ℕ) : ℝ)) *
          PureComplex.cochain1Dist (repComplex K k' (by omega)) fLow φ) :=
        mul_le_mul_of_nonneg_left hcore_bound (by positivity)
    _ = (2 * ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) *
          PureComplex.cochain1Dist (repComplex K k' (by omega)) fLow φ := by ring

/-! ### Empty-Triangle and Full-Triangle Identities for Attachment Maps (Appendix A.4) -/

/-- Lemma `empty-triangles-of-attachment-map` (Appendix A.4, `main.tex:2508-2520`):
every attachment map `f̌_h ∈ C¹(R̂^{k'}(K); G)` has zero empty-triangle error
(`ε_△^{k'}(f̌_h) = 0`). -/
theorem emptyTriangleError_attachmentMap [DecidableEq V] (K : PureComplex V d) {k' : ℕ}
    (hk : k' ≤ d) (h : Finset V → Finset V → G) :
    emptyTriangleError K k' hk (attachmentMap K k' hk h) = 0 := by
  cases k' with
  | zero => exact emptyTriangleError_zero K _
  | succ k'' =>
    classical
    rw [emptyTriangleError_succ_eq, PureComplex.faceNorm_eq_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨ht2, a, ha, b, hb, c, hc, hab, hbc, hca, hne⟩ := mem_filter.mp ht
    have htcard : t.card = 3 := ((repComplex K k'' (by omega)).mem_facesOfDim 2).mp ht2 |>.2
    have hteq : t = {a, b, c} := (Finset.eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb, singleton_subset_iff.mpr hc⟩⟩)
      (by rw [htcard, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_pair hbc])).symm
    have hET := isEmptyTriangle_of_lowerTriangle K hk (hteq ▸ ht2) hab hbc hca
    have hET_u := (isEmptyTriangle_iff K hk).mp hET.2.2.2.2
    have hu1 : (a ∪ b) ∪ (b ∪ c) = a ∪ b ∪ c := by ext x; simp
    have hu2 : (b ∪ c) ∪ (c ∪ a) = a ∪ b ∪ c := by ext x; simp [or_left_comm, or_comm]
    have hu3 : (c ∪ a) ∪ (a ∪ b) = a ∪ b ∪ c := by ext x; simp [or_assoc, or_comm]
    apply absurd _ hne
    rw [TauCeti.Cochain.holonomy_def,
      attachmentMap_apply_of_adj K (k'' + 1) hk h hET_u.1,
      attachmentMap_apply_of_adj K (k'' + 1) hk h hET_u.2.1,
      attachmentMap_apply_of_adj K (k'' + 1) hk h hET_u.2.2.1,
      hu1, hu2, hu3]
    group

/-- Lemma `full-triangles-of-attachment-map` (Appendix A.4, `main.tex:2553-2570`):
for a cocycle `f ∈ Z¹(R̂^{k'+1}(K); G)` with local potentials `h` and attachment map `f̌_h`,
`‖d₁ f̌_h‖_{R̂^{k'}} = ε_△^{k'+1}(f)`. -/
theorem cochain2NormD1_attachmentMap_eq_emptyTriangleError [DecidableEq V] (K : PureComplex V d)
    {k' : ℕ} (hk : k' + 1 ≤ d)
    {f : TauCeti.Cochain (repComplex K (k' + 1) hk).toTwoComplex G}
    (h : Finset V → Finset V → G)
    (hh : ∀ u v, (repComplex K (k' + 1) hk).toTwoComplex.Adj u v →
      f u v = h (u ∩ v) u * (h (u ∩ v) v)⁻¹) :
    PureComplex.cochain2NormD1 (repComplex K k' (by omega)) (attachmentMap K k' (by omega) h) =
      emptyTriangleError K (k' + 1) hk f := by
  classical
  rw [PureComplex.cochain2NormD1_eq, emptyTriangleError_succ_eq]
  congr 1
  ext t
  simp only [mem_filter]
  refine and_congr_right fun ht => ?_
  have htcard : t.card = 3 := ((repComplex K k' (by omega)).mem_facesOfDim 2).mp ht |>.2
  have hhol_iff : ∀ {a b c : Finset V}, a ∈ t → b ∈ t → c ∈ t →
      a ≠ b → b ≠ c → c ≠ a →
      ((attachmentMap K k' (by omega) h).holonomy a b c ≠ 1 ↔
        f.holonomy (a ∪ b) (b ∪ c) (c ∪ a) ≠ 1) := by
    intro a b c ha hb hc hab hbc hca
    have hteq : t = {a, b, c} := (Finset.eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb, singleton_subset_iff.mpr hc⟩⟩)
      (by rw [htcard, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
        Finset.card_pair hbc])).symm
    have hET := isEmptyTriangle_of_lowerTriangle K hk (hteq ▸ ht) hab hbc hca
    have hET_u := (isEmptyTriangle_iff K hk).mp hET.2.2.2.2
    have htri := (repComplex K k' (by omega)).toTwoComplex_triangles ▸ ht
    have hadj_ab := (repComplex K k' (by omega)).toTwoComplex.adj_of_mem_triangles htri ha hb hab
    have hadj_bc := (repComplex K k' (by omega)).toTwoComplex.adj_of_mem_triangles htri hb hc hbc
    have hadj_ca := (repComplex K k' (by omega)).toTwoComplex.adj_of_mem_triangles htri hc ha hca
    have hconj : f.holonomy (a ∪ b) (b ∪ c) (c ∪ a) =
        h a (a ∪ b) * (attachmentMap K k' (by omega) h).holonomy a b c * (h a (a ∪ b))⁻¹ := by
      rw [TauCeti.Cochain.holonomy_def, TauCeti.Cochain.holonomy_def,
        attachmentMap_apply_of_adj K k' (by omega) h hadj_ab,
        attachmentMap_apply_of_adj K k' (by omega) h hadj_bc,
        attachmentMap_apply_of_adj K k' (by omega) h hadj_ca,
        hh _ _ hET_u.1, hh _ _ hET_u.2.1, hh _ _ hET_u.2.2.1,
        hET.1, hET.2.1, hET.2.2.1]
      group
    rw [hconj, not_iff_not]
    constructor
    · intro h1; rw [h1, mul_one, mul_inv_cancel]
    · intro h1
      have := congrArg (fun x => (h a (a ∪ b))⁻¹ * x * h a (a ∪ b)) h1
      simpa [mul_assoc] using this
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hne⟩
    have hab : a ≠ b := by
      rintro rfl; exact hne ((attachmentMap K k' (by omega) h).holonomy_self_left _ _)
    have hbc : b ≠ c := by
      rintro rfl; exact hne ((attachmentMap K k' (by omega) h).holonomy_self_right _ _)
    have hca : c ≠ a := by
      rintro rfl; exact hne ((attachmentMap K k' (by omega) h).holonomy_self_left_right _ _)
    exact ⟨a, ha, b, hb, c, hc, hab, hbc, hca, (hhol_iff ha hb hc hab hbc hca).mp hne⟩
  · rintro ⟨a, ha, b, hb, c, hc, hab, hbc, hca, hne⟩
    exact ⟨a, ha, b, hb, c, hc, (hhol_iff ha hb hc hab hbc hca).mpr hne⟩

/-! ### Recursive Bound `e_k`, Explicit Closed Form, and Coboundary Testability -/

/-- Recursive linear bound `e_k(ε_▲, ε_△)` from Lemma `e_k-bounds-the-distance` and Lemma
`explicit-e_k` (`main.tex:2572-2645`). -/
noncomputable def coboundaryTestBound (γ : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, ε_full, _ => ε_full / γ
  | k' + 1, ε_full, ε_empty =>
      ε_full / γ +
        (2 * ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) *
          coboundaryTestBound γ k' (ε_empty + 3 * ε_full / γ) 0

/-- Monotonicity of `coboundaryTestBound` in `ε_full` and `ε_empty` for `γ > 0`. -/
theorem coboundaryTestBound_mono {γ : ℝ} (hγ : 0 < γ) :
    ∀ k {a₁ a₂ b₁ b₂ : ℝ}, a₁ ≤ a₂ → b₁ ≤ b₂ →
      coboundaryTestBound γ k a₁ b₁ ≤ coboundaryTestBound γ k a₂ b₂
  | 0, _, _, _, _, ha, _ => div_le_div_of_nonneg_right ha hγ.le
  | k' + 1, a₁, a₂, b₁, b₂, ha, hb => by
    unfold coboundaryTestBound
    have h1 : a₁ / γ ≤ a₂ / γ := div_le_div_of_nonneg_right ha hγ.le
    have h2 : b₁ + 3 * a₁ / γ ≤ b₂ + 3 * a₂ / γ :=
      add_le_add hb (div_le_div_of_nonneg_right (by linarith) hγ.le)
    exact add_le_add h1 (mul_le_mul_of_nonneg_left
      (coboundaryTestBound_mono hγ k' h2 le_rfl) (by positivity))

/-- Repaired Lemma `explicit-e_k` (`main.tex:2606-2646`): closed-form formula for
`coboundaryTestBound γ k ε_full ε_empty` with exact summation ranges `range (k + 1)` and
`range k` (repairing the off-by-one upper limits `k` and `k - 1` in `main.tex:2609`). -/
theorem coboundaryTestBound_closed_form {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) (ε_full ε_empty : ℝ) :
    coboundaryTestBound γ k ε_full ε_empty =
      (1 / γ) * (∑ i ∈ Finset.range (k + 1),
        (((k + 1 - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (6 / γ) ^ i) * ε_full +
      (2 / γ) * (∑ i ∈ Finset.range k,
        (((k - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (6 / γ) ^ i) * ε_empty := by
  -- First prove the `ε_empty = 0` case by induction on `k`.
  have hzero : ∀ n x : ℝ, ∀ m : ℕ, n = γ →
      coboundaryTestBound γ m x 0 =
        (1 / γ) * (∑ i ∈ Finset.range (m + 1),
          (((m + 1 - i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (6 / γ) ^ i) * x := by
    intro _ x m _
    induction m generalizing x with
    | zero =>
      simp [coboundaryTestBound]
      ring
    | succ m ih =>
      simp only [coboundaryTestBound, zero_add]
      rw [ih (3 * x / γ)]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, pow_zero, mul_one]
      have hdiv2 : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) = 1 :=
        div_self (by exact_mod_cast (by omega : m + 1 + 1 ≠ 0))
      rw [hdiv2]
      have hshift :
          (2 * ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
            ((1 / γ) * (∑ i ∈ Finset.range (m + 1),
              (((m + 1 - i : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (6 / γ) ^ i) * (3 * x / γ)) =
          (1 / γ) * (∑ i ∈ Finset.range (m + 1),
            (((m + 1 + 1 - (i + 1) : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) * (6 / γ) ^ (i + 1)) * x := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : m + 1 + 1 - (i + 1) = m + 1 - i := by omega
        rw [hsub, pow_succ]
        field_simp [hγ, hm1, hm2]
        ring
      rw [hshift]
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
      rw [hcast]
      ring
  cases k with
  | zero =>
    simp [coboundaryTestBound]
    ring
  | succ k' =>
    unfold coboundaryTestBound
    rw [hzero γ (ε_empty + 3 * ε_full / γ) k' rfl]
    have hk1 : ((k' + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk2 : ((k' + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, pow_zero, mul_one]
    have hdiv2 : ((k' + 1 + 1 : ℕ) : ℝ) / ((k' + 1 + 1 : ℕ) : ℝ) = 1 :=
      div_self (by exact_mod_cast (by omega : k' + 1 + 1 ≠ 0))
    rw [hdiv2]
    have hsplit :
        (2 * ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) *
          ((1 / γ) * (∑ i ∈ Finset.range (k' + 1),
            (((k' + 1 - i : ℕ) : ℝ) / ((k' + 1 : ℕ) : ℝ)) * (6 / γ) ^ i) *
            (ε_empty + 3 * ε_full / γ)) =
        (1 / γ) * (∑ i ∈ Finset.range (k' + 1),
            (((k' + 1 + 1 - (i + 1) : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) * (6 / γ) ^ (i + 1)) *
            ε_full +
        (2 / γ) * (∑ i ∈ Finset.range (k' + 1),
            (((k' + 1 - i : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) * (6 / γ) ^ i) * ε_empty := by
      rw [mul_add, mul_add, add_comm]
      congr 1
      · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsub : k' + 1 + 1 - (i + 1) = k' + 1 - i := by omega
        rw [hsub, pow_succ]
        field_simp [hγ, hk1, hk2]
        ring
      · rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hγ, hk1, hk2]
    have hcast : ((k' + 1 + 1 : ℕ) : ℝ) = ((k' + 2 : ℕ) : ℝ) := by norm_cast
    rw [hcast] at hsplit ⊢
    linarith [hsplit, show ε_full / γ = (1 / γ) * 1 * ε_full by ring]

/-- Counterexample showing that the literal off-by-one summation upper limits `k` and `k - 1`
printed in Lemma `explicit-e_k` (`main.tex:2609`) and Lemma
`empty-triangle-test-tests-co-boundaries` (`main.tex:2651`) fail at `k = 0` (giving `0` instead
of `ε_full / γ`) and drop the `ε_empty` term at `k = 1`. -/
theorem explicit_e_k_literal_false :
    let literal (γ : ℝ) (k : ℕ) (ε_full ε_empty : ℝ) : ℝ :=
      (1 / γ) * (∑ i ∈ Finset.Icc 1 k,
        (((k + 2 - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (6 / γ) ^ (i - 1)) * ε_full +
      (2 / γ) * (∑ i ∈ Finset.Icc 1 (k - 1),
        (((k + 1 - i : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * (6 / γ) ^ (i - 1)) * ε_empty
    literal 1 0 1 0 ≠ coboundaryTestBound 1 0 1 0 ∧
      literal 1 1 0 1 ≠ coboundaryTestBound 1 1 0 1 := by
  dsimp only
  simp [coboundaryTestBound]

/-- Lemma `e_k-bounds-the-distance` (Appendix A.4, `main.tex:2572-2604`):
if `K` is a `γ`-coboundary expander with finite `G` and `k + 2 ≤ d`, then for every `1`-cochain
`f ∈ C¹(R̂ᵏ(K); G)`,
`dist(f, B¹(R̂ᵏ(K); G)) ≤ coboundaryTestBound γ k ‖d₁ f‖_{R̂ᵏ} (ε_△^k(f))`. -/
theorem cochain1DistToCoboundary_le_coboundaryTestBound [DecidableEq V] [Finite G]
    (K : PureComplex V d) {γ : ℝ} (hK : PureComplex.IsCoboundaryExpander K G γ) :
    ∀ (k : ℕ) (hk : k + 2 ≤ d)
      (f : TauCeti.Cochain (repComplex K k (by omega)).toTwoComplex G),
      PureComplex.cochain1DistToCoboundary (repComplex K k (by omega)) f ≤
        coboundaryTestBound γ k
          (PureComplex.cochain2NormD1 (repComplex K k (by omega)) f)
          (emptyTriangleError K k (by omega) f)
  | 0, hk, f => by
    have hγ : 0 < γ := ((PureComplex.isCoboundaryExpander_iff K G γ).mp hK).1
    have h0le : (∅ : Finset V).card ≤ d := by simp
    have hlink0 := ((PureComplex.isCoboundaryExpander_iff K G γ).mp hK).2 ∅ (Or.inl rfl)
      (by simpa using hk)
    -- `K.link ∅ ≅ K ≅ R̂⁰(K)`.
    have hK_exp1 : PureComplex.ExpandsDim1 K G γ := by
      have e_empty : PureComplex.SimplicialIso
          (K.link ∅ (Or.inl rfl) h0le).toComplex K.toComplex :=
        PureComplex.simplicialIsoOfVertexEquiv id id (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ hσ => by
            have h := (K.mem_link_iff (Or.inl rfl) h0le).mp hσ
            simpa using h.2.2)
          (fun σ hσ => by
            rw [Finset.image_id]
            exact (K.mem_link_iff (Or.inl rfl) h0le).mpr
              ⟨(K.toComplex.isRelLowerSet_faces hσ).1, disjoint_empty_right _, by simpa using hσ⟩)
      exact PureComplex.expandsDim1_of_simplicialIso e_empty hlink0.2
    have hR0_exp1 := expandsDim1_repComplex_zero K G hK_exp1
    have hstep := (PureComplex.expandsDim1_iff _ G γ).mp hR0_exp1 f
    unfold coboundaryTestBound
    exact (le_div_iff₀' hγ).mpr hstep
  | k' + 1, hk, f => by
    have hγ : 0 < γ := ((PureComplex.isCoboundaryExpander_iff K G γ).mp hK).1
    -- Step 1: approximate `f` by a closest `1`-cocycle `z` (`dist(f, z) ≤ ‖d₁ f‖ / γ`).
    obtain ⟨z, hz_coc, hz_dist⟩ :=
      PureComplex.exists_cochain1Dist_eq_distToCocycle (repComplex K (k' + 1) (by omega)) f
    have hfz : PureComplex.cochain1Dist (repComplex K (k' + 1) (by omega)) f z ≤
        PureComplex.cochain2NormD1 (repComplex K (k' + 1) (by omega)) f / γ := by
      rw [hz_dist]
      exact (le_div_iff₀' hγ).mpr (repComplex_expands_dim1 K hk hK f)
    -- Step 2: empty-triangle error of `z` is at most `ε_△(f) + 3 * ‖d₁ f‖ / γ`.
    have hz_empty : emptyTriangleError K (k' + 1) (by omega) z ≤
        emptyTriangleError K (k' + 1) (by omega) f +
          3 * PureComplex.cochain2NormD1 (repComplex K (k' + 1) (by omega)) f / γ := by
      calc emptyTriangleError K (k' + 1) (by omega) z
          ≤ emptyTriangleError K (k' + 1) (by omega) f +
              3 * PureComplex.cochain1Dist (repComplex K (k' + 1) (by omega)) f z :=
            emptyTriangleError_le_add_three_mul_dist K (by omega) f z
        _ ≤ emptyTriangleError K (k' + 1) (by omega) f +
              3 * (PureComplex.cochain2NormD1 (repComplex K (k' + 1) (by omega)) f / γ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hfz (by norm_num))
        _ = emptyTriangleError K (k' + 1) (by omega) f +
              3 * PureComplex.cochain2NormD1 (repComplex K (k' + 1) (by omega)) f / γ := by ring
    -- Step 3: construct local potentials `h` and attachment map `zLow` on `R̂^{k'}(K)`.
    obtain ⟨h, hh⟩ := exists_localCoboundaryFamily K hk hK hz_coc
    let zLow := attachmentMap K k' (by omega) h
    have hzLow_full : PureComplex.cochain2NormD1 (repComplex K k' (by omega)) zLow =
        emptyTriangleError K (k' + 1) (by omega) z :=
      cochain2NormD1_attachmentMap_eq_emptyTriangleError K (by omega) h hh
    have hzLow_empty : emptyTriangleError K k' (by omega) zLow = 0 :=
      emptyTriangleError_attachmentMap K (by omega) h
    -- Step 4: apply the induction hypothesis to `zLow` on `R̂^{k'}(K)`.
    have hIH := cochain1DistToCoboundary_le_coboundaryTestBound K hK k' (by omega) zLow
    rw [hzLow_full, hzLow_empty] at hIH
    -- Step 5: lift a closest coboundary `φ = d₀ gTilde` of `zLow` back to a coboundary near `z`.
    obtain ⟨φ, hφ_cob, hφ_dist⟩ :=
      PureComplex.exists_cochain1Dist_eq_distToCoboundary (repComplex K k' (by omega)) zLow
    obtain ⟨gTilde, rfl⟩ := (PureComplex.isOneCoboundary_iff_exists_d0 _ _).mp hφ_cob
    have hz_cob_dist : PureComplex.cochain1DistToCoboundary (repComplex K (k' + 1) (by omega)) z ≤
        (2 * ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) *
          coboundaryTestBound γ k'
            (emptyTriangleError K (k' + 1) (by omega) f +
              3 * PureComplex.cochain2NormD1 (repComplex K (k' + 1) (by omega)) f / γ) 0 := by
      calc PureComplex.cochain1DistToCoboundary (repComplex K (k' + 1) (by omega)) z
          ≤ (2 * ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) *
              PureComplex.cochain1Dist (repComplex K k' (by omega)) zLow
                (PureComplex.d0 (repComplex K k' (by omega)) gTilde) :=
            cochain1Dist_le_two_mul_ratio K (by omega : k' + 2 ≤ d) h hh gTilde
        _ = (2 * ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) *
              PureComplex.cochain1DistToCoboundary (repComplex K k' (by omega)) zLow := by
            rw [hφ_dist]
        _ ≤ (2 * ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) *
              coboundaryTestBound γ k' (emptyTriangleError K (k' + 1) (by omega) z) 0 :=
            mul_le_mul_of_nonneg_left hIH (by positivity)
        _ ≤ (2 * ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ)) *
              coboundaryTestBound γ k'
                (emptyTriangleError K (k' + 1) (by omega) f +
                  3 * PureComplex.cochain2NormD1 (repComplex K (k' + 1) (by omega)) f / γ) 0 :=
            mul_le_mul_of_nonneg_left (coboundaryTestBound_mono hγ k' hz_empty le_rfl)
              (by positivity)
    -- Step 6: triangle inequality `dist(f, B¹) ≤ dist(f, z) + dist(z, B¹)`.
    obtain ⟨ψ, hψ_cob, hψ_dist⟩ :=
      PureComplex.exists_cochain1Dist_eq_distToCoboundary (repComplex K (k' + 1) (by omega)) z
    have htri : PureComplex.cochain1DistToCoboundary (repComplex K (k' + 1) (by omega)) f ≤
        PureComplex.cochain1Dist (repComplex K (k' + 1) (by omega)) f z +
          PureComplex.cochain1DistToCoboundary (repComplex K (k' + 1) (by omega)) z := by
      calc PureComplex.cochain1DistToCoboundary (repComplex K (k' + 1) (by omega)) f
          ≤ PureComplex.cochain1Dist (repComplex K (k' + 1) (by omega)) f ψ :=
            PureComplex.cochain1DistToCoboundary_le _ f ψ hψ_cob
        _ ≤ PureComplex.cochain1Dist (repComplex K (k' + 1) (by omega)) f z +
              PureComplex.cochain1Dist (repComplex K (k' + 1) (by omega)) z ψ :=
            PureComplex.cochain1Dist_triangle _ f z ψ
        _ = PureComplex.cochain1Dist (repComplex K (k' + 1) (by omega)) f z +
              PureComplex.cochain1DistToCoboundary (repComplex K (k' + 1) (by omega)) z := by
            rw [hψ_dist]
    unfold coboundaryTestBound
    exact htri.trans (add_le_add hfz hz_cob_dist)

/-- Rejection probability of Algorithm `alg:empty-triangle-test` (Appendix A, `main.tex:2170-2178`,
`main.tex:2503`): `0.5 * (‖d₁ f‖_{R̂ᵏ} + ε_△^k(f))`. -/
noncomputable def emptyTriangleTestRejProb [DecidableEq V] (K : PureComplex V d) {k : ℕ}
    (hk : k ≤ d) (f : TauCeti.Cochain (repComplex K k hk).toTwoComplex G) : ℝ :=
  (1 / 2 : ℝ) *
    (PureComplex.cochain2NormD1 (repComplex K k hk) f + emptyTriangleError K k hk f)

/-- Unfolding lemma for `emptyTriangleTestRejProb`. -/
theorem emptyTriangleTestRejProb_eq [DecidableEq V] (K : PureComplex V d) {k : ℕ}
    (hk : k ≤ d) (f : TauCeti.Cochain (repComplex K k hk).toTwoComplex G) :
    emptyTriangleTestRejProb K hk f =
      (1 / 2 : ℝ) *
        (PureComplex.cochain2NormD1 (repComplex K k hk) f + emptyTriangleError K k hk f) := by rfl

/-- Explicit coboundary testability constant `η(γ, k) = 2 * e_k(1, 1)` from Lemma
`empty-triangle-test-tests-co-boundaries` (`main.tex:2651`) and Lemma
`co-boundaries-in-representation-complex-are-testable` (`main.tex:1236-1241`). -/
noncomputable def coboundaryTestConst (γ : ℝ) (k : ℕ) : ℝ :=
  2 * coboundaryTestBound γ k 1 1

theorem coboundaryTestConst_pos {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    0 < coboundaryTestConst γ k := by
  unfold coboundaryTestConst
  have hpos : ∀ m : ℕ, 0 < coboundaryTestBound γ m 1 1 := by
    intro m
    induction m with
    | zero =>
      unfold coboundaryTestBound
      positivity
    | succ m ih =>
      unfold coboundaryTestBound
      have h0 : 0 ≤ coboundaryTestBound γ m 0 0 := by
        have h := coboundaryTestBound_closed_form hγ.ne' m 0 0
        rw [h]; norm_num
      have h1 : 0 ≤ coboundaryTestBound γ m (1 + 3 * 1 / γ) 0 :=
        h0.trans (coboundaryTestBound_mono hγ m (by positivity) le_rfl)
      positivity
  linarith [hpos k]

theorem emptyTriangleTestRejProb_nonneg [DecidableEq V] (K : PureComplex V d) {k : ℕ}
    (hk : k ≤ d) (f : TauCeti.Cochain (repComplex K k hk).toTwoComplex G) :
    0 ≤ emptyTriangleTestRejProb K hk f := by
  unfold emptyTriangleTestRejProb
  have h1 := PureComplex.cochain2NormD1_nonneg (repComplex K k hk) f
  have h2 := emptyTriangleError_nonneg K hk f
  linarith

/-- Completeness of Algorithm `alg:empty-triangle-test`: every `1`-coboundary on `R̂ᵏ(K)` passes
with probability `1` (rejection probability `0`). -/
theorem emptyTriangleTest_completeness [DecidableEq V] (K : PureComplex V d) {k : ℕ}
    (hk : k ≤ d) {f : TauCeti.Cochain (repComplex K k hk).toTwoComplex G}
    (hf : PureComplex.IsOneCoboundary (repComplex K k hk) f) :
    emptyTriangleTestRejProb K hk f = 0 := by
  unfold emptyTriangleTestRejProb
  have h1 : PureComplex.cochain2NormD1 (repComplex K k hk) f = 0 :=
    (PureComplex.cochain2NormD1_eq_zero_iff _).mpr
      (PureComplex.isOneCocycle_of_isOneCoboundary _ hf)
  have h2 : emptyTriangleError K k hk f = 0 := emptyTriangleError_of_isOneCoboundary K hk hf
  rw [h1, h2]
  ring

/-- Helper: homogeneity `e_k(c * x, c * y) = c * e_k(x, y)`. -/
theorem coboundaryTestBound_mul {γ : ℝ} (hγ : γ ≠ 0) (k : ℕ) (c x y : ℝ) :
    coboundaryTestBound γ k (c * x) (c * y) = c * coboundaryTestBound γ k x y := by
  rw [coboundaryTestBound_closed_form hγ k (c * x) (c * y),
    coboundaryTestBound_closed_form hγ k x y]
  ring

/-- Lemma `empty-triangle-test-tests-co-boundaries` (Appendix A.4, `main.tex:2648-2664`) and
Lemma `co-boundaries-in-representation-complex-are-testable` (Section 3, `main.tex:1236-1241`):
if `K` is a `γ`-coboundary expander over a finite group `G` and `k + 2 ≤ d`, then for every
`1`-cochain `f ∈ C¹(R̂ᵏ(K); G)`,
`dist(f, B¹(R̂ᵏ(K); G)) ≤ coboundaryTestConst γ k * emptyTriangleTestRejProb K _ f`. -/
theorem emptyTriangleTest_soundness [DecidableEq V] [Finite G] (K : PureComplex V d) {k : ℕ}
    (hk : k + 2 ≤ d) {γ : ℝ} (hK : PureComplex.IsCoboundaryExpander K G γ)
    (f : TauCeti.Cochain (repComplex K k (by omega)).toTwoComplex G) :
    PureComplex.cochain1DistToCoboundary (repComplex K k (by omega)) f ≤
      coboundaryTestConst γ k * emptyTriangleTestRejProb K (by omega) f := by
  have hγ : 0 < γ := ((PureComplex.isCoboundaryExpander_iff K G γ).mp hK).1
  set ε := emptyTriangleTestRejProb K (by omega) f
  have hfull_le : PureComplex.cochain2NormD1 (repComplex K k (by omega)) f ≤ 2 * ε := by
    have h2 := emptyTriangleError_nonneg K (by omega) f
    simp only [ε, emptyTriangleTestRejProb]
    linarith
  have hempty_le : emptyTriangleError K k (by omega) f ≤ 2 * ε := by
    have h1 := PureComplex.cochain2NormD1_nonneg (repComplex K k (by omega)) f
    simp only [ε, emptyTriangleTestRejProb]
    linarith
  calc PureComplex.cochain1DistToCoboundary (repComplex K k (by omega)) f
      ≤ coboundaryTestBound γ k
          (PureComplex.cochain2NormD1 (repComplex K k (by omega)) f)
          (emptyTriangleError K k (by omega) f) :=
        cochain1DistToCoboundary_le_coboundaryTestBound K hK k hk f
    _ ≤ coboundaryTestBound γ k (2 * ε) (2 * ε) :=
        coboundaryTestBound_mono hγ k hfull_le hempty_le
    _ = coboundaryTestBound γ k ((2 * ε) * 1) ((2 * ε) * 1) := by ring_nf
    _ = (2 * ε) * coboundaryTestBound γ k 1 1 :=
        coboundaryTestBound_mul hγ.ne' k (2 * ε) 1 1
    _ = coboundaryTestConst γ k * ε := by unfold coboundaryTestConst; ring

end AttachmentMap

end Papers.arxiv_2210_15714
