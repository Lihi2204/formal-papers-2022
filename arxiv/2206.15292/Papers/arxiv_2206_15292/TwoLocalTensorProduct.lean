module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huangjun Zhu, Yunting Li, Tianyi Chen,
   "Efficient Verification of Ground States of Frustration-Free Hamiltonians", arXiv:2206.15292
   (v1), https://arxiv.org/abs/2206.15292, DOI: https://doi.org/10.22331/q-2024-01-10-1221.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_15292.MainTheorems
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unconditional Eq. (37) for Genuine Tensor-Product Two-Local Hamiltonians

This module formalizes the tensor-product locality condition of Section 2.4 and Section 4.2 of
Zhu, Li, and Chen (`arXiv:2206.15292v3`, `EVGS.tex:605, 849-857`) under standard Lean axioms.

In an abstract `FrustrationFreeHam` where disjoint edges only satisfy algebraic commutation
(`Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂)`), `ham.spectralGap` can grow with
`|E(G')|` even at `Δ(G') = 2` (`exists_highGap_spectralGap_div_six_counterexample` in
`MainTheorems.lean`). When the Hilbert space is a genuine multi-site tensor product
`⨂_{v ∈ V} ℂ^(dim v)` (`EuclideanSpace ℂ (∀ w : V, Fin (dim w))`) and each edge projector
`ham.proj e` acts trivially off `e` (commuting with all single-site operators `singleSiteOp v A`
for `v ∉ e.1`), the Hamiltonian spectral gap unconditionally satisfies `γ(H) ≤ Δ(G')`
(`genuine_twoLocal_spectralGap_le_maxDegree`). Consequently, for all `2 ≤ Δ(G')`,
`γ(H) ≤ Δ(G') ≤ (2 Δ(G') - 2)²` holds automatically, making Eq. (37) (`EVGS.tex:850`) and its
Vizing corollaries (`EVGS.tex:854-856`) unconditional on genuine tensor-product 2-local systems.

## Main declarations

- `singleSiteOp`, `singleSiteOp_apply`: lifting a local single-site operator on site `v` to
  `⨂_{w ∈ V} ℂ^(dim w)`.
- `invariant_under_singleSiteOp_trivial`: irreducibility of `⨂_{w ∈ V} ℂ^(dim w)` under all
  single-site operators (any simultaneously invariant subspace is `⊥` or `⊤`).
- `genuine_twoLocal_spectralGap_le_maxDegree`: unconditional bound `γ(H) ≤ Δ(G')` for genuine
  tensor-product 2-local frustration-free Hamiltonians.
- `matchingVerificationOp_spectralGap_genuineTwoLocal_ge`,
  `matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge`,
  `exists_optimal_matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge`: unconditional
  Eq. (37) and Vizing corollaries (`EVGS.tex:850, 853-857`) for genuine tensor-product 2-local
  Hamiltonians.
- `genuine_twoLocal_nonvacuity_witness`: unconditional joint non-vacuity witness on a 3-qubit
  path graph (`Δ = 2`, `0 < γ ≤ 2`).

## Source correspondence

- Section 2.4 (`EVGS.tex:605`): `singleSiteOp`.
- Section 4.2 (`EVGS.tex:849-857`): `genuine_twoLocal_spectralGap_le_maxDegree`,
  `matchingVerificationOp_spectralGap_genuineTwoLocal_ge`,
  `matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge`,
  `exists_optimal_matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge`.

## Formalization Notes

Even on genuine tensor-product 2-local Hamiltonians, `γ(H) ≤ Δ(G')` allows `γ(H) > 1` and
`γ(H) > g(H)²` (for instance on `K_{1, 8}` with `Δ = 8`, `g = 1`, `γ > 6`), so the intermediate
`γ ≤ 1` assertion at `EVGS.tex:952` remains false; however, `γ(H) ≤ Δ(G') ≤ (2 Δ(G') - 2)²` for
all `2 ≤ Δ(G')` rescues Eq. (37) (`EVGS.tex:850`) unconditionally in the tensor-product setting.
-/

public section

open scoped Finset Hypergraph

namespace Papers.arxiv_2206_15292

section GenuineTwoLocal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Lift a single-site bounded linear operator `A` at site `v : V` to the tensor-product Hilbert
space `EuclideanSpace ℂ (∀ w : V, Fin (dim w))` (`EVGS.tex:605`). -/
@[expose]
noncomputable def singleSiteOp {dim : V → ℕ} (v : V)
    (A : EuclideanSpace ℂ (Fin (dim v)) →L[ℂ] EuclideanSpace ℂ (Fin (dim v))) :
    EuclideanSpace ℂ (∀ w : V, Fin (dim w)) →L[ℂ]
      EuclideanSpace ℂ (∀ w : V, Fin (dim w)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun c ↦
        A (WithLp.toLp 2 fun a ↦ ψ (Function.update c v a)) (c v)
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext c
        change (A (WithLp.toLp 2 fun a ↦ ψ₁ (Function.update c v a) + ψ₂ (Function.update c v a)))
            (c v) =
          (A (WithLp.toLp 2 fun a ↦ ψ₁ (Function.update c v a))) (c v) +
            (A (WithLp.toLp 2 fun a ↦ ψ₂ (Function.update c v a))) (c v)
        have hadd :
            (WithLp.toLp 2 fun a ↦ ψ₁ (Function.update c v a) + ψ₂ (Function.update c v a)) =
              (WithLp.toLp 2 fun a ↦ ψ₁ (Function.update c v a)) +
              (WithLp.toLp 2 fun a ↦ ψ₂ (Function.update c v a)) := by
          ext a; rfl
        rw [hadd, map_add, PiLp.add_apply]
      map_smul' := fun α ψ ↦ by
        ext c
        change (A (WithLp.toLp 2 fun a ↦ α * ψ (Function.update c v a))) (c v) =
          α * (A (WithLp.toLp 2 fun a ↦ ψ (Function.update c v a))) (c v)
        have hsmul : (WithLp.toLp 2 fun a ↦ α * ψ (Function.update c v a)) =
            α • (WithLp.toLp 2 fun a ↦ ψ (Function.update c v a)) := by
          ext a; rfl
        rw [hsmul, map_smul, PiLp.smul_apply, smul_eq_mul] }

/-- Entrywise evaluation of `singleSiteOp`. -/
@[simp]
theorem singleSiteOp_apply {dim : V → ℕ} (v : V)
    (A : EuclideanSpace ℂ (Fin (dim v)) →L[ℂ] EuclideanSpace ℂ (Fin (dim v)))
    (ψ : EuclideanSpace ℂ (∀ w : V, Fin (dim w))) (c : ∀ w : V, Fin (dim w)) :
    singleSiteOp v A ψ c = A (WithLp.toLp 2 fun a ↦ ψ (Function.update c v a)) (c v) := by
  rfl

private noncomputable def singleSiteTransfer {dim : V → ℕ} (v : V) (a b : Fin (dim v)) :
    EuclideanSpace ℂ (∀ w : V, Fin (dim w)) →L[ℂ]
      EuclideanSpace ℂ (∀ w : V, Fin (dim w)) :=
  singleSiteOp v (InnerProductSpace.rankOne ℂ
    (EuclideanSpace.single b (1 : ℂ)) (EuclideanSpace.single a (1 : ℂ)))

private lemma singleSiteTransfer_apply {dim : V → ℕ} (v : V) (a b : Fin (dim v))
    (ψ : EuclideanSpace ℂ (∀ w : V, Fin (dim w))) (c : ∀ w : V, Fin (dim w)) :
    singleSiteTransfer v a b ψ c = if c v = b then ψ (Function.update c v a) else 0 := by
  rw [singleSiteTransfer, singleSiteOp_apply, InnerProductSpace.rankOne_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
  have hinner : inner ℂ (PiLp.single 2 a (1 : ℂ))
      (WithLp.toLp 2 fun x ↦ ψ (Function.update c v x)) = ψ (Function.update c v a) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single a]
    · simp
    · intro x _ hxa; simp [hxa]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hinner]
  split_ifs
  · simp
  · simp

/-- Irreducibility of the tensor-product Hilbert space `⨂_{w ∈ V} ℂ^(dim w)` under single-site
operators: any subspace invariant under all `singleSiteOp v A` is `⊥` or `⊤`. -/
theorem invariant_under_singleSiteOp_trivial {dim : V → ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (∀ w : V, Fin (dim w))))
    (hinv : ∀ (v : V)
      (A : EuclideanSpace ℂ (Fin (dim v)) →L[ℂ] EuclideanSpace ℂ (Fin (dim v)))
      (x : EuclideanSpace ℂ (∀ w : V, Fin (dim w))), x ∈ W → singleSiteOp v A x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    have hex : ∃ x ∈ W, x ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (eq_bot_iff.mpr fun x hx ↦ h x hx)
    obtain ⟨x, hxW, hx0⟩ := hex
    have hcoord : ∃ c₀ : ∀ w : V, Fin (dim w), x c₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx0 (by ext c; exact h c)
    obtain ⟨c₀, hc₀⟩ := hcoord
    have hproj_step : ∀ (S : Finset V),
        (WithLp.toLp 2 fun c' : ∀ w : V, Fin (dim w) ↦
          if ∀ v ∈ S, c' v = c₀ v then x c' else 0) ∈ W := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have : (WithLp.toLp 2 fun c' : ∀ w : V, Fin (dim w) ↦
            if ∀ v ∈ (∅ : Finset V), c' v = c₀ v then x c' else 0) = x := by
          ext c'; simp
        rw [this]; exact hxW
      | @insert v S hv ih =>
        have hstep := hinv v (InnerProductSpace.rankOne ℂ
          (EuclideanSpace.single (c₀ v) (1 : ℂ))
          (EuclideanSpace.single (c₀ v) (1 : ℂ))) _ ih
        have heq : singleSiteTransfer v (c₀ v) (c₀ v)
            (WithLp.toLp 2 fun c' ↦ if ∀ w ∈ S, c' w = c₀ w then x c' else 0) =
            WithLp.toLp 2 fun c' ↦ if ∀ w ∈ insert v S, c' w = c₀ w then x c' else 0 := by
          ext c'
          rw [singleSiteTransfer_apply]
          by_cases hcv : c' v = c₀ v
          · simp only [hcv, ↓reduceIte]
            have hupd : Function.update c' v (c₀ v) = c' := by
              funext w; by_cases hw : w = v
              · subst hw; simp [hcv]
              · simp [Function.update_of_ne hw]
            rw [hupd]
            congr 1; exact propext ⟨fun h w hw ↦ by
              rcases Finset.mem_insert.mp hw with rfl | hwS
              · exact hcv
              · exact h w hwS,
              fun h w hw ↦ h w (Finset.mem_insert_of_mem hw)⟩
          · simp only [hcv, ↓reduceIte]
            symm
            exact ite_eq_right_iff.mpr fun h ↦ absurd (h v (Finset.mem_insert_self v S)) hcv
        rw [← heq]; exact hstep
    have hsingle_c0 : EuclideanSpace.single c₀ (1 : ℂ) ∈ W := by
      have hfull := hproj_step Finset.univ
      have heq :
          (WithLp.toLp 2 fun c' ↦ if ∀ v ∈ Finset.univ, c' v = c₀ v then x c' else 0) =
          x c₀ • EuclideanSpace.single c₀ (1 : ℂ) := by
        ext c'
        simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply]
        by_cases h : c' = c₀
        · subst h; simp
        · have hneg : ¬ ∀ v ∈ (Finset.univ : Finset V), c' v = c₀ v :=
            fun hall ↦ h (funext fun v ↦ hall v (Finset.mem_univ v))
          rw [ite_eq_right_iff.mpr fun hall ↦ absurd hall hneg,
            ite_eq_right_iff.mpr fun hc ↦ absurd hc h, mul_zero]
      rw [heq] at hfull
      have := W.smul_mem (x c₀)⁻¹ hfull
      rwa [smul_smul, inv_mul_cancel₀ hc₀, one_smul] at this
    have hbasis : ∀ c : ∀ w : V, Fin (dim w), EuclideanSpace.single c (1 : ℂ) ∈ W := by
      intro c
      have htransf : ∀ (S : Finset V),
          EuclideanSpace.single (fun w ↦ if w ∈ S then c w else c₀ w) (1 : ℂ) ∈ W := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using hsingle_c0
        | @insert v S hv ih =>
          have hstep := hinv v (InnerProductSpace.rankOne ℂ
            (EuclideanSpace.single (c v) (1 : ℂ))
            (EuclideanSpace.single (c₀ v) (1 : ℂ))) _ ih
          have heq : singleSiteTransfer v (c₀ v) (c v)
              (EuclideanSpace.single (fun w ↦ if w ∈ S then c w else c₀ w) (1 : ℂ)) =
              EuclideanSpace.single (fun w ↦ if w ∈ insert v S then c w else c₀ w)
                (1 : ℂ) := by
            ext c'
            rw [singleSiteTransfer_apply]
            simp only [EuclideanSpace.single, PiLp.single_apply]
            by_cases hcv : c' v = c v
            · simp only [hcv, ↓reduceIte]
              congr 1; apply propext; constructor
              · intro h; funext w
                by_cases hw : w = v
                · subst hw; simp [hcv]
                · have hthis := congrFun h w
                  simp only [Finset.mem_insert, hw, false_or, Function.update_of_ne hw] at hthis ⊢
                  exact hthis
              · intro h; funext w
                by_cases hw : w = v
                · subst hw; simp [hv]
                · have hthis := congrFun h w
                  simp only [Finset.mem_insert, hw, false_or, Function.update_of_ne hw] at hthis ⊢
                  exact hthis
            · simp only [hcv, ↓reduceIte]
              symm
              refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hcv
              have := congrFun h v
              simpa using this
          rw [← heq]; exact hstep
      simpa using htransf Finset.univ
    intro y _
    have hy : y = ∑ c : ∀ w : V, Fin (dim w), y c • EuclideanSpace.single c (1 : ℂ) := by
      ext c
      simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    rw [hy]
    exact W.sum_mem fun c _ ↦ W.smul_mem (y c) (hbasis c)

/-- Universal spectral-gap upper bound `γ(H) ≤ Δ(G')` for any genuine tensor-product 2-local
frustration-free Hamiltonian whose edge projectors commute with off-edge single-site operators. -/
theorem genuine_twoLocal_spectralGap_le_maxDegree {dim : V → ℕ}
    (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')]
    (ham : FrustrationFreeHam E(hypergraphOfSimpleGraph G')
      (EuclideanSpace ℂ (∀ w : V, Fin (dim w))))
    (hloc : ∀ (e : E(hypergraphOfSimpleGraph G')) (v : V), v ∉ e.1 →
      ∀ A, Commute (ham.proj e) (singleSiteOp v A))
    (hne : ham.groundProjector ≠ 1) :
    ham.spectralGap ≤ (G'.maxDegree : ℝ) := by
  classical
  have hne_bot : ham.groundSpace ≠ ⊥ := ham.nontrivial_groundSpace
  have hne_top : ham.groundSpace ≠ ⊤ := by
    intro htop
    apply hne
    apply ContinuousLinearMap.ext
    intro x
    change ham.groundSpace.starProjection x = x
    rw [htop]
    exact Submodule.starProjection_eq_self_iff.mpr trivial
  have hex : ∃ (v : V)
      (A : EuclideanSpace ℂ (Fin (dim v)) →L[ℂ] EuclideanSpace ℂ (Fin (dim v)))
      (ψ : EuclideanSpace ℂ (∀ w : V, Fin (dim w))),
      ψ ∈ ham.groundSpace ∧ singleSiteOp v A ψ ∉ ham.groundSpace := by
    by_contra h
    push Not at h
    rcases invariant_under_singleSiteOp_trivial ham.groundSpace h with hbot | htop
    · exact hne_bot hbot
    · exact hne_top htop
  obtain ⟨v, A, ψ, hψ_mem, hAψ_not⟩ := hex
  let φ := (1 - ham.groundProjector) (singleSiteOp v A ψ)
  have hφ_orth : φ ∈ ham.groundSpaceᗮ := by
    change (1 - ham.groundSpace.starProjection) (singleSiteOp v A ψ) ∈ ham.groundSpaceᗮ
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hsub : (1 - ham.groundSpace.starProjection) (singleSiteOp v A ψ) =
        singleSiteOp v A ψ - ham.groundSpace.starProjection (singleSiteOp v A ψ) := rfl
    rw [hsub, inner_sub_right]
    have hfix : ham.groundSpace.starProjection u = u :=
      Submodule.starProjection_eq_self_iff.mpr hu
    have hadj : inner ℂ u (ham.groundSpace.starProjection (singleSiteOp v A ψ)) =
        inner ℂ (ham.groundSpace.starProjection u) (singleSiteOp v A ψ) := by
      have hsa : ContinuousLinearMap.adjoint ham.groundSpace.starProjection =
          ham.groundSpace.starProjection :=
        (isOrthProj_starProjection ham.groundSpace).1
      rw [← ContinuousLinearMap.adjoint_inner_left, hsa]
    rw [hadj, hfix, sub_self]
  have hφ_ne : φ ≠ 0 := by
    intro h0
    apply hAψ_not
    have heq : ham.groundSpace.starProjection (singleSiteOp v A ψ) = singleSiteOp v A ψ := by
      have : singleSiteOp v A ψ - ham.groundSpace.starProjection (singleSiteOp v A ψ) = 0 := h0
      exact (sub_eq_zero.mp this).symm
    exact Submodule.starProjection_eq_self_iff.mp heq
  have hφ_norm_pos : 0 < ‖φ‖ ^ 2 := by positivity
  have hPe_zero : ∀ e : E(hypergraphOfSimpleGraph G'), v ∉ e.1 → ham.proj e φ = 0 := by
    intro e hv
    have hPψ : ham.proj e ψ = 0 := (Submodule.mem_iInf _).mp hψ_mem e
    have hPQ0 : ham.proj e * ham.groundProjector = 0 := ham.proj_mul_groundProjector e
    calc ham.proj e φ
        = (ham.proj e * (1 - ham.groundProjector)) (singleSiteOp v A ψ) := rfl
      _ = ham.proj e (singleSiteOp v A ψ) := by
          rw [mul_sub, mul_one, hPQ0, sub_zero]
      _ = (ham.proj e * singleSiteOp v A) ψ := rfl
      _ = (singleSiteOp v A * ham.proj e) ψ := by rw [(hloc e v hv A).eq]
      _ = singleSiteOp v A (ham.proj e ψ) := rfl
      _ = 0 := by rw [hPψ, map_zero]
  have hRay := ham.spectralGap_mul_norm_sq_le hφ_orth
  have hHφ : (inner ℂ φ (ham.op φ)).re =
      ∑ e : E(hypergraphOfSimpleGraph G'), ‖ham.proj e φ‖ ^ 2 := by
    rw [ham.op_def, FunLike.coe_sum, Finset.sum_apply, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact ((ham.isOrthProj_proj e).norm_sq_eq_re_inner φ).symm
  let incEdges : Finset E(hypergraphOfSimpleGraph G') :=
    Finset.univ.filter fun e ↦ v ∈ e.1
  have hsum_le : ∑ e : E(hypergraphOfSimpleGraph G'), ‖ham.proj e φ‖ ^ 2 ≤
      (incEdges.card : ℝ) * ‖φ‖ ^ 2 := by
    calc ∑ e : E(hypergraphOfSimpleGraph G'), ‖ham.proj e φ‖ ^ 2
        = ∑ e ∈ incEdges, ‖ham.proj e φ‖ ^ 2 := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot ↦ ?_
          have hv : v ∉ e.1 := by simpa [incEdges] using hnot
          rw [hPe_zero e hv, norm_zero, zero_pow two_ne_zero]
      _ ≤ ∑ _e ∈ incEdges, ‖φ‖ ^ 2 := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have h1 := (ham.isOrthProj_proj e).norm_apply_le φ
          nlinarith [norm_nonneg (ham.proj e φ), norm_nonneg φ]
      _ = (incEdges.card : ℝ) * ‖φ‖ ^ 2 := by simp
  have hcard_le : incEdges.card ≤ G'.degree v := by
    let f : V → Set V := fun w ↦ {v, w}
    have hsub : incEdges.image (fun e : E(hypergraphOfSimpleGraph G') ↦ e.1) ⊆
        (G'.neighborFinset v).image f := by
      intro s hs
      rw [Finset.mem_image] at hs ⊢
      obtain ⟨e, he_inc, rfl⟩ := hs
      have hv : v ∈ e.1 := (Finset.mem_filter.mp he_inc).2
      rcases e.2 with ⟨a, b, hab, heq⟩
      rw [heq] at hv
      rcases hv with rfl | rfl
      · exact ⟨b, (G'.mem_neighborFinset v b).mpr hab, heq.symm⟩
      · refine ⟨a, (G'.mem_neighborFinset v a).mpr hab.symm, ?_⟩
        rw [heq, Set.pair_comm]
    calc incEdges.card
        = (incEdges.image (fun e : E(hypergraphOfSimpleGraph G') ↦ e.1)).card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective]
      _ ≤ ((G'.neighborFinset v).image f).card := Finset.card_le_card hsub
      _ ≤ (G'.neighborFinset v).card := Finset.card_image_le
      _ = G'.degree v := rfl
  have hdeg_le : G'.degree v ≤ G'.maxDegree := G'.degree_le_maxDegree v
  have hle_tot : ham.spectralGap * ‖φ‖ ^ 2 ≤ (G'.maxDegree : ℝ) * ‖φ‖ ^ 2 := by
    calc ham.spectralGap * ‖φ‖ ^ 2
        ≤ (inner ℂ φ (ham.op φ)).re := hRay
      _ = ∑ e : E(hypergraphOfSimpleGraph G'), ‖ham.proj e φ‖ ^ 2 := hHφ
      _ ≤ (incEdges.card : ℝ) * ‖φ‖ ^ 2 := hsum_le
      _ ≤ (G'.maxDegree : ℝ) * ‖φ‖ ^ 2 := by
          gcongr; exact_mod_cast le_trans hcard_le hdeg_le
  exact le_of_mul_le_mul_right hle_tot hφ_norm_pos

/-- Unconditional Eq. (37) (`EVGS.tex:850`) for genuine tensor-product 2-local Hamiltonians:
because `γ(H) ≤ Δ(G') ≤ (2 Δ(G') - 2)²` whenever `2 ≤ Δ(G')`, no extra upper-bound hypothesis on
`γ(H)` is needed. -/
theorem matchingVerificationOp_spectralGap_genuineTwoLocal_ge {dim : V → ℕ}
    (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')]
    {ham : FrustrationFreeHam E(hypergraphOfSimpleGraph G')
      (EuclideanSpace ℂ (∀ w : V, Fin (dim w)))}
    {Ω_bond : E(hypergraphOfSimpleGraph G') →
      (EuclideanSpace ℂ (∀ w : V, Fin (dim w)) →L[ℂ]
        EuclideanSpace ℂ (∀ w : V, Fin (dim w)))}
    (hprot : IsLocalBondProtocol (hypergraphOfSimpleGraph G') ham Ω_bond)
    (hloc : ∀ (e : E(hypergraphOfSimpleGraph G')) (v : V), v ∉ e.1 →
      ∀ A, Commute (ham.proj e) (singleSiteOp v A))
    {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') m M)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex)
    (hΔ : 2 ≤ G'.maxDegree) :
    minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
        (24 * (m : ℝ) * ((G'.maxDegree : ℝ) - 1) ^ 2) ≤
      subspaceSpectralGap ham.groundProjector
        (uniformMatchingVerificationOp (hypergraphOfSimpleGraph G') Ω_bond M) := by
  have hγΔ : ham.spectralGap ≤ (G'.maxDegree : ℝ) :=
    genuine_twoLocal_spectralGap_le_maxDegree G' ham hloc hne
  have hΔR : (2 : ℝ) ≤ (G'.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hγ_sq : ham.spectralGap ≤ (2 * (G'.maxDegree : ℝ) - 2) ^ 2 := by nlinarith
  exact matchingVerificationOp_spectralGap_twoLocal_ge G' hprot hM hne hg hΔ hγ_sq

/-- Unconditional Vizing-based 2-local corollary (`EVGS.tex:853-857`) for genuine tensor-product
2-local Hamiltonians with `m ≤ G'.maxDegree + 1`. -/
theorem matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge {dim : V → ℕ}
    (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')]
    {ham : FrustrationFreeHam E(hypergraphOfSimpleGraph G')
      (EuclideanSpace ℂ (∀ w : V, Fin (dim w)))}
    {Ω_bond : E(hypergraphOfSimpleGraph G') →
      (EuclideanSpace ℂ (∀ w : V, Fin (dim w)) →L[ℂ]
        EuclideanSpace ℂ (∀ w : V, Fin (dim w)))}
    (hprot : IsLocalBondProtocol (hypergraphOfSimpleGraph G') ham Ω_bond)
    (hloc : ∀ (e : E(hypergraphOfSimpleGraph G')) (v : V), v ∉ e.1 →
      ∀ A, Commute (ham.proj e) (singleSiteOp v A))
    {m : ℕ} {M : Fin m → Set (Set V)}
    (hM : IsHypergraphMatchingCover (hypergraphOfSimpleGraph G') m M)
    (hm_le : m ≤ G'.maxDegree + 1)
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex)
    (hΔ : 2 ≤ G'.maxDegree) :
    minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
        (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) ≤
      subspaceSpectralGap ham.groundProjector
        (uniformMatchingVerificationOp (hypergraphOfSimpleGraph G') Ω_bond M) ∧
      minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
          (24 * (G'.maxDegree : ℝ) ^ 3) ≤
        minBondSpectralGap (hypergraphOfSimpleGraph G') ham Ω_bond * ham.spectralGap /
          (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) := by
  have hγΔ : ham.spectralGap ≤ (G'.maxDegree : ℝ) :=
    genuine_twoLocal_spectralGap_le_maxDegree G' ham hloc hne
  have hΔR : (2 : ℝ) ≤ (G'.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hγ_sq : ham.spectralGap ≤ (2 * (G'.maxDegree : ℝ) - 2) ^ 2 := by nlinarith
  exact matchingVerificationOp_spectralGap_twoLocal_vizing_ge G' hprot hM hm_le hne hg hΔ hγ_sq

/-- Unconditional existential optimal-coloring realization of the 2-local Vizing bound
(`EVGS.tex:853-857`) for genuine tensor-product 2-local Hamiltonians. -/
theorem exists_optimal_matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge
    {dim : V → ℕ} (G' : SimpleGraph V) [DecidableRel G'.Adj]
    [Fintype E(hypergraphOfSimpleGraph G')]
    {ham : FrustrationFreeHam E(hypergraphOfSimpleGraph G')
      (EuclideanSpace ℂ (∀ w : V, Fin (dim w)))}
    {Ω_bond : E(hypergraphOfSimpleGraph G') →
      (EuclideanSpace ℂ (∀ w : V, Fin (dim w)) →L[ℂ]
        EuclideanSpace ℂ (∀ w : V, Fin (dim w)))}
    (hprot : IsLocalBondProtocol (hypergraphOfSimpleGraph G') ham Ω_bond)
    (hloc : ∀ (e : E(hypergraphOfSimpleGraph G')) (v : V), v ∉ e.1 →
      ∀ A, Commute (ham.proj e) (singleSiteOp v A))
    (hne : ham.groundProjector ≠ 1) (hg : 1 ≤ ham.nonCommuteIndex)
    (hΔ : 2 ≤ G'.maxDegree) :
    let G := hypergraphOfSimpleGraph G'
    let m := G.chromaticIndex
    ∃ M : Fin m → Set (Set V),
      m ≤ G'.maxDegree + 1 ∧
      IsHypergraphMatchingCover G m M ∧
      (Pairwise fun l₁ l₂ ↦ Disjoint (M l₁) (M l₂)) ∧
      minBondSpectralGap G ham Ω_bond * ham.spectralGap /
          (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) ≤
        subspaceSpectralGap ham.groundProjector (uniformMatchingVerificationOp G Ω_bond M) ∧
      minBondSpectralGap G ham Ω_bond * ham.spectralGap / (24 * (G'.maxDegree : ℝ) ^ 3) ≤
        minBondSpectralGap G ham Ω_bond * ham.spectralGap /
          (24 * ((G'.maxDegree : ℝ) + 1) * ((G'.maxDegree : ℝ) - 1) ^ 2) := by
  have hγΔ : ham.spectralGap ≤ (G'.maxDegree : ℝ) :=
    genuine_twoLocal_spectralGap_le_maxDegree G' ham hloc hne
  have hΔR : (2 : ℝ) ≤ (G'.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hγ_sq : ham.spectralGap ≤ (2 * (G'.maxDegree : ℝ) - 2) ^ 2 := by nlinarith
  exact exists_optimal_matchingVerificationOp_spectralGap_twoLocal_vizing_ge
    G' hprot hne hg hΔ hγ_sq

end GenuineTwoLocal

section NonVacuity

/-- Three-vertex path graph `0 - 1 - 2` used for `genuine_twoLocal_nonvacuity_witness`. -/
def pathGraph3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun w h ↦ by fin_cases w <;> simp at h⟩

private noncomputable def qubitProj01 :
    EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) →L[ℂ] EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun c ↦ if c 0 = 1 ∧ c 1 = 1 then ψ c else 0
      map_add' := fun ψ₁ ψ₂ ↦ by ext c; by_cases h : c 0 = 1 ∧ c 1 = 1 <;> simp [h]
      map_smul' := fun α ψ ↦ by ext c; by_cases h : c 0 = 1 ∧ c 1 = 1 <;> simp [h] }

private lemma qubitProj01_apply (ψ : EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2)) (c : Fin 3 → Fin 2) :
    qubitProj01 ψ c = if c 0 = 1 ∧ c 1 = 1 then ψ c else 0 := rfl

private noncomputable def qubitProj12 :
    EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) →L[ℂ] EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun c ↦
        if c 2 = 1 then ((1 / 2 : ℝ) : ℂ) * (ψ (Function.update c 1 0) + ψ (Function.update c 1 1))
        else 0
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext c; by_cases h : c 2 = 1
        · simp [h]; ring
        · simp [h]
      map_smul' := fun α ψ ↦ by
        ext c; by_cases h : c 2 = 1
        · simp [h]; ring
        · simp [h] }

private lemma qubitProj12_apply (ψ : EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2)) (c : Fin 3 → Fin 2) :
    qubitProj12 ψ c =
      if c 2 = 1 then ((1 / 2 : ℝ) : ℂ) * (ψ (Function.update c 1 0) + ψ (Function.update c 1 1))
      else 0 := rfl

private lemma isOrthProj_qubitProj01 : IsOrthProj qubitProj01 := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, ?_⟩
  · change inner ℂ (qubitProj01 x) y = inner ℂ x (qubitProj01 y)
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [qubitProj01_apply, qubitProj01_apply]
    by_cases h : c 0 = 1 ∧ c 1 = 1 <;> simp [h]
  · ext ψ c
    change qubitProj01 (qubitProj01 ψ) c = qubitProj01 ψ c
    rw [qubitProj01_apply, qubitProj01_apply]
    by_cases h : c 0 = 1 ∧ c 1 = 1 <;> simp [h]

private lemma isOrthProj_qubitProj12 : IsOrthProj qubitProj12 := by
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_, ?_⟩
  · change inner ℂ (qubitProj12 x) y = inner ℂ x (qubitProj12 y)
    rw [PiLp.inner_apply, PiLp.inner_apply]
    let e : (∀ _w : Fin 3, Fin 2) ≃ (Fin 2 × Fin 2) × Fin 2 :=
      { toFun := fun c ↦ ((c 0, c 2), c 1)
        invFun := fun p w ↦ match w with
          | ⟨0, _⟩ => p.1.1
          | ⟨1, _⟩ => p.2
          | ⟨2, _⟩ => p.1.2
        left_inv := fun c ↦ funext fun ⟨w, hw⟩ ↦ by
          rcases w with _ | _ | _ | _ <;> [rfl; rfl; rfl; omega]
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
    have hsum : ∀ f : (∀ _w : Fin 3, Fin 2) → ℂ,
        (∑ c, f c) = ∑ ac : Fin 2 × Fin 2, (f (e.symm (ac, 0)) + f (e.symm (ac, 1))) :=
      fun f ↦ by
        rw [← e.symm.sum_comp f, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ac _ ↦ by simp [Fin.sum_univ_two]
    rw [hsum, hsum]
    refine Finset.sum_congr rfl fun ac _ ↦ ?_
    have hupd0 : ∀ b : Fin 2, Function.update (e.symm (ac, b)) 1 0 = e.symm (ac, 0) :=
      fun b ↦ funext fun ⟨w, hw⟩ ↦ by rcases w with _ | _ | _ | _ <;> [rfl; rfl; rfl; omega]
    have hupd1 : ∀ b : Fin 2, Function.update (e.symm (ac, b)) 1 1 = e.symm (ac, 1) :=
      fun b ↦ funext fun ⟨w, hw⟩ ↦ by rcases w with _ | _ | _ | _ <;> [rfl; rfl; rfl; omega]
    have hc2 : ∀ b : Fin 2, e.symm (ac, b) 2 = ac.2 := fun _ ↦ rfl
    simp only [qubitProj12_apply, hc2, hupd0, hupd1]
    by_cases h2 : ac.2 = 1
    · simp only [h2, ↓reduceIte, RCLike.inner_apply, map_add, map_mul, Complex.conj_ofReal]
      ring
    · simp [h2]
  · ext ψ c
    change qubitProj12 (qubitProj12 ψ) c = qubitProj12 ψ c
    simp only [qubitProj12_apply, Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    have hu : ∀ x y : Fin 2,
        Function.update (Function.update c 1 x) 1 y = Function.update c 1 y :=
      fun x y ↦ funext fun w ↦ by fin_cases w <;> simp
    simp only [hu]
    by_cases h2 : c 2 = 1
    · simp only [h2, ↓reduceIte]
      push_cast
      ring
    · simp [h2]

/-- **Joint non-vacuity witness** for `TwoLocalTensorProduct`: on the 3-qubit path graph
`0 - 1 - 2` (`dim _ = 2`, `Δ = 2`, `m = 2`), the frustration-free Hamiltonian
`H = |11⟩⟨11|₀₁ ⊗ I₂ + I₀ ⊗ |+⟩⟨+|₁ ⊗ |1⟩⟨1|₂` satisfies every hypothesis of
`genuine_twoLocal_spectralGap_le_maxDegree`,
`matchingVerificationOp_spectralGap_genuineTwoLocal_ge`, and
`exists_optimal_matchingVerificationOp_spectralGap_genuineTwoLocal_vizing_ge` simultaneously,
with `0 < γ ≤ Δ = 2` and `1 ≤ g`. -/
theorem genuine_twoLocal_nonvacuity_witness :
    let G' := pathGraph3
    let dim : Fin 3 → ℕ := fun _ ↦ 2
    let H := EuclideanSpace ℂ (∀ w : Fin 3, Fin (dim w))
    ∃ (instDec : DecidableRel G'.Adj) (inst : Fintype E(hypergraphOfSimpleGraph G'))
      (ham : @FrustrationFreeHam E(hypergraphOfSimpleGraph G') inst H _ _ _)
      (Ω_bond : E(hypergraphOfSimpleGraph G') → (H →L[ℂ] H)),
      let _instD := instDec
      let _instF := inst
      IsLocalBondProtocol (hypergraphOfSimpleGraph G') ham Ω_bond ∧
      (∀ (e : E(hypergraphOfSimpleGraph G')) (v : Fin 3), v ∉ e.1 →
        ∀ A, Commute (ham.proj e) (singleSiteOp v A)) ∧
      ham.groundProjector ≠ 1 ∧
      1 ≤ ham.nonCommuteIndex ∧
      G'.maxDegree = 2 ∧
      0 < ham.spectralGap ∧
      ham.spectralGap ≤ (G'.maxDegree : ℝ) := by
  classical
  let G' := pathGraph3
  let instDec : DecidableRel G'.Adj := Classical.decRel _
  let G := hypergraphOfSimpleGraph G'
  let inst : Fintype E(G) := Fintype.ofFinite E(G)
  let e01 : Set (Fin 3) := {(0 : Fin 3), 1}
  let e12 : Set (Fin 3) := {(1 : Fin 3), 2}
  have he01_ne_e12 : e01 ≠ e12 := fun h ↦ by
    have : (0 : Fin 3) ∈ e12 := h ▸ Set.mem_insert 0 {1}
    simp [e12] at this
  let projFn : E(G) →
      (EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) →L[ℂ] EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2)) :=
    fun e ↦ if e.1 = e01 then qubitProj01 else qubitProj12
  let ψ0 : EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) := EuclideanSpace.single (fun _ ↦ 0) (1 : ℂ)
  have hψ0_ne : ψ0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) ↦ f (fun _ ↦ 0)) h
    simp [ψ0, EuclideanSpace.single] at h0
  have hψ0_ker : ∀ e : E(G), ψ0 ∈ (projFn e).ker := fun e ↦ by
    change projFn e ψ0 = 0
    ext c
    dsimp [projFn]
    split_ifs
    · rw [qubitProj01_apply]
      by_cases h01 : c 0 = 1 ∧ c 1 = 1
      · have hne : c ≠ fun _ ↦ 0 := fun heq ↦ by
          have := congrFun heq 0; rw [h01.1] at this; exact absurd this (by decide)
        simp [ψ0, h01, EuclideanSpace.single, hne]
      · simp [h01]
    · rw [qubitProj12_apply]
      by_cases h2 : c 2 = 1
      · have hne0 : Function.update c 1 0 ≠ fun _ ↦ 0 := fun heq ↦ by
          have := congrFun heq 2
          rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), h2] at this
          exact absurd this (by decide)
        have hne1 : Function.update c 1 1 ≠ fun _ ↦ 0 := fun heq ↦ by
          have := congrFun heq 2
          rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), h2] at this
          exact absurd this (by decide)
        simp [ψ0, h2, EuclideanSpace.single, hne0, hne1]
      · simp [h2]
  let ham : @FrustrationFreeHam E(G) inst (EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2)) _ _ _ :=
    ⟨projFn, fun e ↦ by
        dsimp [projFn]; split_ifs
        · exact isOrthProj_qubitProj01
        · exact isOrthProj_qubitProj12,
      fun hbot ↦ by
        have hm : ψ0 ∈ (⨅ e : E(G), (projFn e).ker) := (Submodule.mem_iInf _).mpr hψ0_ker
        rw [hbot, Submodule.mem_bot] at hm
        exact hψ0_ne hm⟩
  have he_cases : ∀ e : E(G), e.1 = e01 ∨ e.1 = e12 := fun e ↦ by
    obtain ⟨u, v, huv, he⟩ := e.2
    change (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl he
    · exact Or.inl (he.trans (Set.pair_comm 1 0))
    · exact Or.inr he
    · exact Or.inr (he.trans (Set.pair_comm 2 1))
  have hdisj_false : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → False := fun e₁ e₂ hd ↦ by
    have h1 : (1 : Fin 3) ∈ e₁.1 := by
      rcases he_cases e₁ with h | h <;> simp [h, e01, e12]
    have h2 : (1 : Fin 3) ∈ e₂.1 := by
      rcases he_cases e₂ with h | h <;> simp [h, e01, e12]
    exact Set.disjoint_left.mp hd h1 h2
  have hcomm : ∀ ⦃e₁ e₂ : E(G)⦄, Disjoint e₁.1 e₂.1 → Commute (ham.proj e₁) (ham.proj e₂) :=
    fun _ _ hd ↦ False.elim (hdisj_false hd)
  have hloc :
      ∀ (e : E(G)) (v : Fin 3), v ∉ e.1 → ∀ A, Commute (ham.proj e) (singleSiteOp v A) := by
    intro e v hv A
    rcases he_cases e with he_eq | he_eq
    · have hv2 : v = 2 := by fin_cases v <;> simp_all [e01]
      subst hv2
      have hpe : ham.proj e = qubitProj01 := by change projFn e = _; simp [projFn, he_eq]
      rw [hpe]; ext ψ c
      change qubitProj01 (singleSiteOp 2 A ψ) c = singleSiteOp 2 A (qubitProj01 ψ) c
      simp only [qubitProj01_apply, singleSiteOp_apply,
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      by_cases h01 : c 0 = 1 ∧ c 1 = 1
      · simp [h01]
      · simp only [h01, ↓reduceIte]
        have hz : (WithLp.toLp 2 fun _ : Fin 2 ↦ (0 : ℂ)) = 0 := by ext; rfl
        rw [hz, map_zero, PiLp.zero_apply]
    · have hv0 : v = 0 := by fin_cases v <;> simp_all [e12]
      subst hv0
      have hpe : ham.proj e = qubitProj12 := by
        change projFn e = _; simp [projFn, he_eq, he01_ne_e12.symm]
      rw [hpe]; ext ψ c
      change qubitProj12 (singleSiteOp 0 A ψ) c = singleSiteOp 0 A (qubitProj12 ψ) c
      simp only [qubitProj12_apply, singleSiteOp_apply,
        Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1)]
      by_cases h2 : c 2 = 1
      · simp only [h2, ↓reduceIte]
        have hslice_eq :
            (WithLp.toLp 2 fun a ↦ ((1 / 2 : ℝ) : ℂ) *
              (ψ (Function.update (Function.update c 0 a) 1 0) +
                ψ (Function.update (Function.update c 0 a) 1 1))) =
            ((1 / 2 : ℝ) : ℂ) •
              ((WithLp.toLp 2 fun a ↦ ψ (Function.update (Function.update c 1 0) 0 a)) +
               (WithLp.toLp 2 fun a ↦ ψ (Function.update (Function.update c 1 1) 0 a))) := by
          ext a
          have hu : ∀ b : Fin 2, Function.update (Function.update c 0 a) 1 b =
              Function.update (Function.update c 1 b) 0 a := fun b ↦
            funext fun w ↦ by fin_cases w <;> simp
          change ((1 / 2 : ℝ) : ℂ) *
              (ψ (Function.update (Function.update c 0 a) 1 0) +
                ψ (Function.update (Function.update c 0 a) 1 1)) =
            ((1 / 2 : ℝ) : ℂ) *
              (ψ (Function.update (Function.update c 1 0) 0 a) +
                ψ (Function.update (Function.update c 1 1) 0 a))
          rw [hu 0, hu 1]
        rw [hslice_eq, map_smul, map_add, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      · simp only [h2, ↓reduceIte]
        have hz : (WithLp.toLp 2 fun _ : Fin 2 ↦ (0 : ℂ)) = 0 := by ext; rfl
        rw [hz, map_zero, PiLp.zero_apply]
  let e01_edge : E(G) := ⟨e01, ⟨0, 1, Or.inl ⟨rfl, rfl⟩, rfl⟩⟩
  let e12_edge : E(G) := ⟨e12, ⟨1, 2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩⟩
  let ψ1 : EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) := EuclideanSpace.single (fun _ ↦ 1) (1 : ℂ)
  have hψ1_ne : ψ1 ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f : EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) ↦ f (fun _ ↦ 1)) h
    simp [ψ1, EuclideanSpace.single] at h1
  have he01_ψ1 : ham.proj e01_edge ψ1 = ψ1 := by
    change projFn e01_edge ψ1 = ψ1
    have hq : projFn e01_edge = qubitProj01 := by simp [projFn, e01_edge]
    rw [hq]; ext c
    rw [qubitProj01_apply]
    by_cases h01 : c 0 = 1 ∧ c 1 = 1
    · simp [h01]
    · have hne : c ≠ fun _ ↦ 1 := fun heq ↦ h01 ⟨by simp [heq], by simp [heq]⟩
      simp [ψ1, h01, EuclideanSpace.single, hne]
  have hne_Q₀ : ham.groundProjector ≠ 1 := fun h1 ↦ by
    have hm : ψ1 ∈ ham.groundSpace := by
      have h := ham.groundSpace.starProjection_apply_mem ψ1
      change ham.groundProjector ψ1 ∈ ham.groundSpace at h; rwa [h1, one_apply_eq_self] at h
    have hz : ham.proj e01_edge ψ1 = 0 := (Submodule.mem_iInf _).mp hm e01_edge
    rw [he01_ψ1] at hz
    exact hψ1_ne hz
  let c101 : ∀ _w : Fin 3, Fin 2 := fun w ↦ if w = 1 then 0 else 1
  let c111 : ∀ _w : Fin 3, Fin 2 := fun _ ↦ 1
  let ψ101 : EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) := EuclideanSpace.single c101 (1 : ℂ)
  have hnc : ham.proj e01_edge * ham.proj e12_edge ≠
      ham.proj e12_edge * ham.proj e01_edge := fun heq ↦ by
    have hc := congrArg
      (fun T : EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) →L[ℂ]
        EuclideanSpace ℂ (∀ _w : Fin 3, Fin 2) ↦ T ψ101 c111) heq
    have hL : (ham.proj e01_edge * ham.proj e12_edge) ψ101 c111 = ((1 / 2 : ℝ) : ℂ) := by
      have h1 : projFn e01_edge = qubitProj01 := by simp [projFn, e01_edge]
      have h2 : projFn e12_edge = qubitProj12 := by simp [projFn, e12_edge, he01_ne_e12.symm]
      change (projFn e01_edge (projFn e12_edge ψ101)) c111 = _
      rw [h1, h2, qubitProj01_apply, qubitProj12_apply]
      have hc0 : Function.update c111 1 0 = c101 :=
        funext fun w ↦ by fin_cases w <;> simp [c101, c111]
      have hc1 : Function.update c111 1 1 = c111 :=
        funext fun w ↦ by fin_cases w <;> simp [c111]
      have hne : c111 ≠ c101 := fun h ↦ by
        have := congrFun h 1; simp [c111, c101] at this
      rw [hc0, hc1]
      simp [ψ101, EuclideanSpace.single, hne, c111]
    have hR : (ham.proj e12_edge * ham.proj e01_edge) ψ101 c111 = 0 := by
      have h1 : projFn e01_edge = qubitProj01 := by simp [projFn, e01_edge]
      have h2 : projFn e12_edge = qubitProj12 := by simp [projFn, e12_edge, he01_ne_e12.symm]
      change (projFn e12_edge (projFn e01_edge ψ101)) c111 = 0
      rw [h1, h2]
      have h01_zero : qubitProj01 ψ101 = 0 := by
        ext c
        rw [qubitProj01_apply]
        by_cases h01 : c 0 = 1 ∧ c 1 = 1
        · have hne : c ≠ c101 := fun h ↦ by
            have := congrFun h 1; rw [h01.2] at this; simp [c101] at this
          simp [ψ101, h01, EuclideanSpace.single, hne]
        · simp [h01]
      rw [h01_zero, map_zero, PiLp.zero_apply]
    rw [hL, hR] at hc
    norm_num at hc
  have hg : 1 ≤ ham.nonCommuteIndex := by
    rw [FrustrationFreeHam.nonCommuteIndex_def]
    refine le_trans (by simp : 1 ≤ #({e01_edge} : Finset E(G)))
      (le_trans ?_ (Finset.le_sup (Finset.mem_univ e12_edge)))
    refine Finset.card_le_card fun j hj ↦ ?_
    rw [Finset.mem_singleton.mp hj]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ he01_ne_e12 (congrArg Subtype.val h), hnc⟩
  have hmaxDeg : G'.maxDegree = 2 := by
    have hadj : ∀ w z : Fin 3, G'.Adj w z →
        (w = 0 ∧ z = 1) ∨ (w = 1 ∧ z = 0) ∨ (w = 1 ∧ z = 2) ∨ (w = 2 ∧ z = 1) :=
      fun _ _ h ↦ h
    refine le_antisymm (G'.maxDegree_le_of_forall_degree_le _ fun w ↦ by
      rw [← G'.card_neighborFinset_eq_degree]
      fin_cases w
      · refine (Finset.card_le_card (t := {(1 : Fin 3)}) fun z hz ↦ ?_).trans (by simp)
        have h := hadj 0 z ((G'.mem_neighborFinset 0 z).mp hz); simp_all
      · refine (Finset.card_le_card (t := {(0 : Fin 3), 2}) fun z hz ↦ ?_).trans
          Finset.card_le_two
        have h := hadj 1 z ((G'.mem_neighborFinset 1 z).mp hz); simp_all
      · refine (Finset.card_le_card (t := {(1 : Fin 3)}) fun z hz ↦ ?_).trans (by simp)
        have h := hadj 2 z ((G'.mem_neighborFinset 2 z).mp hz); simp_all) ?_
    refine le_trans (le_of_eq (Finset.card_pair (by decide : (0 : Fin 3) ≠ 2)).symm)
      (le_trans ?_ (G'.degree_le_maxDegree 1))
    rw [← G'.card_neighborFinset_eq_degree]
    refine Finset.card_le_card fun z hz ↦ ?_
    rw [G'.mem_neighborFinset]
    change (1 = 0 ∧ z = 1) ∨ (1 = 1 ∧ z = 0) ∨ (1 = 1 ∧ z = 2) ∨ (1 = 2 ∧ z = 1)
    fin_cases z <;> simp_all
  exact ⟨instDec, inst, ham, fun e ↦ 1 - ham.proj e, isLocalBondProtocol_ideal G ham hcomm,
    hloc, hne_Q₀, hg, hmaxDeg, (spectralGap_pos_iff_groundProjector_ne_one ham).mpr hne_Q₀,
    genuine_twoLocal_spectralGap_le_maxDegree G' ham hloc hne_Q₀⟩

end NonVacuity

end Papers.arxiv_2206_15292
