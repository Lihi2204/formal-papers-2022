module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Peltre, "Local Max-Entropy and Free
   Energy Principles Solved by Belief Propagation", arXiv:2207.00841 (v1),
   https://arxiv.org/abs/2207.00841. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00841.SpectrumAndExamples

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Two-Loop Diamond Ising Model and Zero-Homology Graph Uniqueness

This module formalizes the two-loop Ising example from Section 4 / Conclusion (Figure 1) of
`arXiv:2207.00841v1` and clarifies the contrast between zero-homology uniqueness on graphs and
multi-equilibrium degeneracy at positive coupling:

1. **Zero-homology uniqueness on graph hypergraphs**:
   `gibbsMap_zeta_image_zero_graph_subsingleton`, `energy_image_zero_graph_subsingleton`, and
   `energySpectrum_zero_subsingleton` show that on any graph hypergraph
   (`\forall a \in K, |a| \le 2`), every potential in `[0] \cap \mathrm{Fix}^1` induces the unique
   uniform belief `p_{\mathrm{unif}}`, so the belief and energy images at `\beta = 0` are singletons
   (whereas `[0] \cap \mathrm{Fix}^1` itself is infinite whenever `H^1(K) \neq 0` or
   `\delta C_1 \neq 0`, as shown in `conclusion_zero_energy_spectrum_cardinal_counterexample`).
2. **Two-loop diamond Ising model (`diamondGraphHypergraph`)**:
   On the `4`-vertex, `5`-edge diamond graph (`2` independent loops) with ferromagnetic Ising
   coupling `J = \ln 16` and symmetry-breaking vertex field `B_0 = \ln(11/10)`,
   `two_loop_ising_three_equilibria` constructs three distinct consistent conservative potentials
   `v_1, v_2, v_3 \in [h] \cap \mathrm{Fix}^1`, three distinct critical Gibbs beliefs
   `p_1, p_2, p_3 \in \Gamma_0` of `\check{\mathcal{F}}^1(\cdot, \zeta h)`, and three strictly
   ordered Bethe–Kikuchi mean energies `U_3 < U_1 < U_2` in `\bar{\mathcal{U}}_h(1)`
   (`3 \le \mathrm{encard}(\bar{\mathcal{U}}_h(1))`).

## Main declarations

* `Papers.arxiv_2207_00841.diamondGraphHypergraph`,
  `Papers.arxiv_2207_00841.isIntersectionClosed_diamondGraphHypergraph`,
  `Papers.arxiv_2207_00841.card_le_two_diamondGraphHypergraph`.
* `Papers.arxiv_2207_00841.gibbsMap_zeta_image_zero_graph_subsingleton`,
  `Papers.arxiv_2207_00841.energy_image_zero_graph_subsingleton`,
  `Papers.arxiv_2207_00841.energySpectrum_zero_subsingleton`,
  `Papers.arxiv_2207_00841.conclusion_zero_energy_spectrum_cardinal_counterexample`.
* `Papers.arxiv_2207_00841.diamondIsingPotential`,
  `Papers.arxiv_2207_00841.two_loop_ising_three_equilibria`.

## Source correspondence

* `conclusion.tex` and
  `fig1.tex`, in `arXiv:2207.00841v1`.

## Formalization Notes

* In `conclusion.tex` (`arXiv:2207.00841v1`), Figure 1 is described
  as illustrating a case where `\bar{\mathcal{U}}_h(0)` and `[0] \cap \mathrm{Fix}` are degenerate
  of cardinal `\ge 3` on a graph with two loops. For any graph hypergraph (`|a| \le 2`), every
  potential in `[0] \cap \mathrm{Fix}^1` induces the uniform belief (`\mathrm{ncard} = 1` in belief
  and energy space, and `energySpectrum K E h 0` is a singleton `{ \langle p_{\mathrm{unif}}, h
  \rangle }`), while `[0] \cap \mathrm{Fix}^1` itself is infinite
  (`conclusion_zero_energy_spectrum_cardinal_counterexample`); genuine multiplicity `\ge 3` in
  belief and energy space arises at `\beta > 0` (`two_loop_ising_three_equilibria`).
-/

@[expose] public section

namespace Papers.arxiv_2207_00841

section ZeroHomologyGraphUniqueness

variable {Ω : Type*}

/-- On any graph hypergraph (`\forall a \in K, |a| \le 2`), the image of `[0] \cap \mathrm{Fix}^1`
under `v \mapsto \rho^1(\zeta v)` is contained in `{ p_{\mathrm{unif}} }`. -/
theorem gibbsMap_zeta_image_zero_graph_subsingleton [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (hK : ∀ a ∈ K, a.card ≤ 2) :
    { p : C0Dual K E | ∃ v ∈ homologyClass K E 0 ∩ consistentManifoldOne K E,
        gibbsMap K E 1 (zetaTransform K E v) = p } ⊆
      { fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹ } := by
  rintro p ⟨v, hv, rfl⟩
  exact gibbsMap_zeta_eq_uniform_of_mem_homologyClass_zero_graph K E hK one_ne_zero hv

/-- On any graph hypergraph (`\forall a \in K, |a| \le 2`), the image of `[0] \cap \mathrm{Fix}^1`
under `v \mapsto \langle \rho^1(\zeta v), h \rangle` is contained in
`{ \langle p_{\mathrm{unif}}, h \rangle }`. -/
theorem energy_image_zero_graph_subsingleton [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] [∀ i, Nonempty (E i)]
    (hK : ∀ a ∈ K, a.card ≤ 2) (h : C0 K E) :
    { U : ℝ | ∃ v ∈ homologyClass K E 0 ∩ consistentManifoldOne K E,
        pairing0 K E (gibbsMap K E 1 (zetaTransform K E v)) h = U } ⊆
      { pairing0 K E (fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹) h } := by
  rintro U ⟨v, hv, rfl⟩
  have hp := gibbsMap_zeta_image_zero_graph_subsingleton K E hK ⟨v, hv, rfl⟩
  rw [Set.mem_singleton_iff] at hp ⊢
  rw [hp]

/-- At `\beta = 0`, `energySpectrum K E h 0` is always a subset of
`{ \langle p_{\mathrm{unif}}, h \rangle }`. -/
theorem energySpectrum_zero_subsingleton [DecidableEq Ω] (K : Finset (Finset Ω))
    (E : Ω → Type*) [∀ i, Fintype (E i)] (h : C0 K E) :
    energySpectrum K E h 0 ⊆
      { pairing0 K E (fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹) h } := by
  rintro U hU
  obtain ⟨v, _, rfl⟩ := (mem_energySpectrum_iff K E h 0 U).mp hU
  have hg : gibbsMap K E 0 (zetaTransform K E v) =
      fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹ := by
    ext a x
    simp [gibbsMap_apply, localGibbsState_def, localPartitionFn_apply]
  rw [hg]
  exact Set.mem_singleton _

end ZeroHomologyGraphUniqueness

section TwoLoopDiamondGraph

/-- The `2`-loop diamond graph hypergraph on `4` vertices `{0, 1, 2, 3}` with `5` edges
`{0, 1}`, `{1, 2}`, `{0, 2}`, `{0, 3}`, `{2, 3}`, all `4` vertex singletons, and `\emptyset`. -/
def diamondGraphHypergraph : Finset (Finset (Fin 4)) :=
  {{0, 1}, {1, 2}, {0, 2}, {0, 3}, {2, 3}, {0}, {1}, {2}, {3}, ∅}

/-- `diamondGraphHypergraph` is closed under intersections. -/
theorem isIntersectionClosed_diamondGraphHypergraph :
    IsIntersectionClosed diamondGraphHypergraph := by
  rw [isIntersectionClosed_iff]
  decide

/-- Every region of `diamondGraphHypergraph` has cardinality at most `2`. -/
theorem card_le_two_diamondGraphHypergraph :
    ∀ a ∈ diamondGraphHypergraph, a.card ≤ 2 := by
  decide

/-- Counterexample for the remark in `conclusion.tex` (`arXiv:2207.00841v1`): on the `2`-loop
diamond graph (`K = diamondGraphHypergraph`, binary spins `Bool`), `[0] \cap \mathrm{Fix}^1` is
infinite, while both its Gibbs belief image and its mean-energy image (for every `h \in C_0`) have
cardinality `1` (and `energySpectrum K E h 0` has cardinality `1`), rather than `\ge 3`. -/
theorem conclusion_zero_energy_spectrum_cardinal_counterexample :
    let K := diamondGraphHypergraph
    let E : Fin 4 → Type := fun _ ↦ Bool
    IsIntersectionClosed K ∧
    (∀ a ∈ K, a.card ≤ 2) ∧
    Set.Infinite (homologyClass K E 0 ∩ consistentManifoldOne K E) ∧
    ∀ h : C0 K E,
      { p : C0Dual K E | ∃ v ∈ homologyClass K E 0 ∩ consistentManifoldOne K E,
          gibbsMap K E 1 (zetaTransform K E v) = p }.ncard = 1 ∧
      { U : ℝ | ∃ v ∈ homologyClass K E 0 ∩ consistentManifoldOne K E,
          pairing0 K E (gibbsMap K E 1 (zetaTransform K E v)) h = U }.ncard = 1 ∧
      (energySpectrum K E h 0).ncard = 1 := by
  let K := diamondGraphHypergraph
  let E : Fin 4 → Type := fun _ ↦ Bool
  have hunif_cons :
      (fun (a : K) (_ : RegionState E a.1) ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹) ∈
        consistentBeliefs K E := by
    rw [mem_consistentBeliefs_iff]
    refine ⟨fun a ↦ ⟨fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos), ?_⟩, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := RegionState E a.1)).ne')
    · ext e x_b
      rcases e with ⟨⟨a, b⟩, hba⟩
      rw [coboundary_apply, Pi.zero_apply, Pi.zero_apply, sub_eq_zero, marginalProj_apply]
      have hcard_a : (Fintype.card (RegionState E a.1) : ℝ) = 2 ^ a.1.card := by
        simp [E, Fintype.card_pi]
      have hcard_b : (Fintype.card (RegionState E b.1) : ℝ) = 2 ^ b.1.card := by
        simp [E, Fintype.card_pi]
      have hfib :
          (Finset.univ.filter (fun x : RegionState E a.1 ↦ restrictState hba.le x = x_b)).card =
          2 ^ (a.1.card - b.1.card) := by
        let e_ab : RegionState E a.1 ≃ RegionState E b.1 × RegionState E (a.1 \ b.1) :=
          { toFun := fun x ↦ (restrictState hba.le x, restrictState Finset.sdiff_subset x)
            invFun := fun p i ↦
              if hi : i.1 ∈ b.1 then p.1 ⟨i.1, hi⟩
              else p.2 ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
            left_inv := fun x ↦ by
              ext i
              by_cases hi : i.1 ∈ b.1
              · exact dite_eq_left hi
              · exact dite_eq_right hi
            right_inv := fun p ↦ by
              ext i
              · exact dite_eq_left i.2
              · exact dite_eq_right (Finset.mem_sdiff.mp i.2).2 }
        have hbij :
            (Finset.univ.filter (fun x : RegionState E a.1 ↦ restrictState hba.le x = x_b)).card =
            (Finset.univ.filter (fun p : RegionState E b.1 × RegionState E (a.1 \ b.1) ↦
              p.1 = x_b)).card := by
          refine Finset.card_bij (fun x _ ↦ e_ab x)
            (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
            (fun x₁ _ x₂ _ heq ↦ e_ab.injective heq) ?_
          intro p hp
          refine ⟨e_ab.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            e_ab.apply_symm_apply p⟩
          have h1 : restrictState hba.le (e_ab.symm p) = (e_ab (e_ab.symm p)).1 := rfl
          rw [h1, e_ab.apply_symm_apply]
          exact (Finset.mem_filter.mp hp).2
        rw [hbij]
        have hfilt : Finset.univ.filter (fun p : RegionState E b.1 × RegionState E (a.1 \ b.1) ↦
            p.1 = x_b) = ({x_b} : Finset (RegionState E b.1)) ×ˢ Finset.univ := by
          ext ⟨p1, p2⟩; simp [eq_comm]
        rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
          Fintype.card_pi]
        simp [E, Finset.card_sdiff_of_subset hba.le]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hfib, hcard_a, hcard_b]
      have hsub : b.1.card ≤ a.1.card := Finset.card_le_card hba.le
      rw [Nat.cast_pow, Nat.cast_ofNat]
      field_simp
      rw [← pow_add, Nat.add_sub_cancel' hsub]
  have h0_mem : (0 : C0 K E) ∈ homologyClass K E 0 ∩ consistentManifoldOne K E := by
    refine ⟨⟨0, by simp⟩, (mem_consistentManifold_iff K E 1 0).mpr ?_⟩
    have hunif : gibbsMap K E 1 (zetaTransform K E (0 : C0 K E)) =
        fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹ := by
      ext a x; simp [gibbsMap_apply, localGibbsState_def, localPartitionFn_apply]
    rw [hunif]; exact hunif_cons
  have hinf : Set.Infinite (homologyClass K E 0 ∩ consistentManifoldOne K E) := by
    let e₀₁ : RegionEdge K := ⟨(⟨{0, 1}, by decide⟩, ⟨{0}, by decide⟩), by decide⟩
    let φ₀ : C1 K E := fun e _ ↦ if e = e₀₁ then 1 else 0
    let f : ℝ → C0 K E := fun r ↦ boundary K E (r • φ₀)
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective (f := f) ?_)
    · rintro _ ⟨r, rfl⟩
      refine ⟨⟨r • φ₀, by simp [f]⟩, (mem_consistentManifold_iff K E 1 _).mpr ?_⟩
      let c_reg : K → ℝ := fun a ↦ f r a (fun _ ↦ true)
      have hf_const : f r = fun a x ↦ (0 : C0 K E) a x + c_reg a := by
        ext a x
        simp only [c_reg, f, map_smul, Pi.smul_apply, smul_eq_mul, boundary_apply, φ₀,
          Pi.zero_apply, zero_add]
      rw [hf_const, gibbsMap_zeta_add_regionConst]
      exact (mem_consistentManifold_iff K E 1 0).mp h0_mem.2
    · intro r₁ r₂ hr
      have hev := congr_fun (congr_fun hr ⟨{0, 1}, by decide⟩) (fun _ ↦ true)
      have hval : ∀ r : ℝ, f r ⟨{0, 1}, by decide⟩ (fun _ ↦ true) = -r := by
        intro r
        simp only [f, map_smul, Pi.smul_apply, smul_eq_mul, boundary_apply]
        have h1 : (∑ d : K, if h : ({0, 1} : Finset (Fin 4)) ⊂ d.1 then
            φ₀ ⟨(d, ⟨{0, 1}, by decide⟩), h⟩ (fun _ ↦ true) else 0) = 0 := by
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          split_ifs with hd
          · exfalso; rcases d with ⟨d_val, hd_mem⟩
            change ({0, 1} : Finset (Fin 4)) ⊂ d_val at hd
            fin_cases hd_mem <;> exact absurd hd (by decide)
          · rfl
        have h2 : (∑ c : K, if h : c.1 ⊂ ({0, 1} : Finset (Fin 4)) then
            φ₀ ⟨(⟨{0, 1}, by decide⟩, c), h⟩ (restrictState h.le (fun _ ↦ true)) else 0) = 1 := by
          rw [Finset.sum_eq_single ⟨{0}, by decide⟩]
          · rw [dite_eq_left (by decide : ({0} : Finset (Fin 4)) ⊂ {0, 1})]; simp [φ₀, e₀₁]
          · intro c _ hc
            split_ifs with hcd
            · exact ite_eq_right fun he ↦ hc (congrArg (fun e' : RegionEdge K ↦ e'.1.2) he)
            · rfl
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [h1, h2]; ring
      rw [hval r₁, hval r₂] at hev
      linarith
  refine ⟨isIntersectionClosed_diamondGraphHypergraph, card_le_two_diamondGraphHypergraph, hinf, ?_⟩
  have hncard1 : ∀ {α : Type} {S : Set α} {y : α}, S ⊆ {y} → S.Nonempty → S.ncard = 1 := by
    intro α S y hsub ⟨x₀, hx₀⟩
    have hx₀_eq := Set.mem_singleton_iff.mp (hsub hx₀)
    have hseq : S = {x₀} := by
      ext x
      exact ⟨fun hx ↦
          Set.mem_singleton_iff.mpr ((Set.mem_singleton_iff.mp (hsub hx)).trans hx₀_eq.symm),
        fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hx₀⟩
    rw [hseq, Set.ncard_singleton]
  intro h
  refine ⟨?_, ?_, ?_⟩
  · exact hncard1
      (gibbsMap_zeta_image_zero_graph_subsingleton K E card_le_two_diamondGraphHypergraph)
      ⟨_, ⟨0, h0_mem, rfl⟩⟩
  · exact hncard1 (energy_image_zero_graph_subsingleton K E card_le_two_diamondGraphHypergraph h)
      ⟨_, ⟨0, h0_mem, rfl⟩⟩
  · refine hncard1 (energySpectrum_zero_subsingleton K E h)
      ⟨_, (mem_energySpectrum_iff K E h 0 _).mpr ⟨h, ⟨⟨0, by simp⟩, ?_⟩, rfl⟩⟩
    rw [mem_consistentManifold_iff]
    have hunif : gibbsMap K E 0 (zetaTransform K E h) =
        fun a _ ↦ (Fintype.card (RegionState E a.1) : ℝ)⁻¹ := by
      ext a x; simp [gibbsMap_apply, localGibbsState_def, localPartitionFn_apply]
    rw [hunif]; exact hunif_cons

end TwoLoopDiamondGraph

section TwoLoopIsingMultiEquilibrium

private def boolPairEquiv {a : Finset (Fin 4)} {i j : Fin 4} (hij : i ≠ j)
    (ha : a = {i, j}) : RegionState (fun _ : Fin 4 ↦ Bool) a ≃ Bool × Bool where
  toFun x := (x ⟨i, ha ▸ Finset.mem_insert_self i {j}⟩,
    x ⟨j, ha ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
  invFun p k := if k.1 = i then p.1 else p.2
  left_inv x := by
    ext k
    rcases k with ⟨k_val, hk_mem⟩
    rw [ha, Finset.mem_insert, Finset.mem_singleton] at hk_mem
    rcases hk_mem with rfl | rfl
    · simp
    · simp [hij.symm]
  right_inv p := by
    rcases p with ⟨b1, b2⟩
    ext <;> simp [hij.symm]

private def boolSingEquiv {a : Finset (Fin 4)} {i : Fin 4} (ha : a = {i}) :
    RegionState (fun _ : Fin 4 ↦ Bool) a ≃ Bool where
  toFun x := x ⟨i, ha ▸ Finset.mem_singleton_self i⟩
  invFun b _ := b
  left_inv x := by
    ext k
    have hk : k = ⟨i, ha ▸ Finset.mem_singleton_self i⟩ :=
      Subtype.ext (Finset.mem_singleton.mp (ha ▸ k.2))
    subst hk
    rfl
  right_inv _ := rfl

private lemma isingEdge_marginal_eq {a b : Finset (Fin 4)} {i j : Fin 4}
    (hij : i ≠ j) (ha : a = {i, j}) (hb : b = {i}) (hba : b ⊆ a)
    {p_a : RegionState (fun _ : Fin 4 ↦ Bool) a → ℝ}
    {p_b : RegionState (fun _ : Fin 4 ↦ Bool) b → ℝ}
    {μ_i μ_j M_i : ℝ} (hμ_i : 0 < μ_i) (hμ_j : 0 < μ_j) (hM_i : 0 < M_i)
    (hpa : ∀ b1 b2 : Bool,
      p_a ((boolPairEquiv hij ha).symm (b1, b2)) =
        ((if b1 = b2 then 16 else 1) * (if b1 then μ_i else 1) * (if b2 then μ_j else 1)) /
          (μ_i * (16 * μ_j + 1) + (μ_j + 16)))
    (hpb : ∀ b1 : Bool,
      p_b ((boolSingEquiv hb).symm b1) = (if b1 then M_i else 1) / (M_i + 1))
    (hfix : M_i = μ_i * (16 * μ_j + 1) / (μ_j + 16)) :
    marginalProj hba p_a = p_b := by
  ext x_b
  rw [marginalProj_apply]
  rw [Fintype.sum_equiv (boolPairEquiv hij ha)
    (fun x ↦ if restrictState hba x = x_b then p_a x else 0)
    (fun q ↦ if restrictState hba ((boolPairEquiv hij ha).symm q) = x_b then
      p_a ((boolPairEquiv hij ha).symm q) else 0)
    (fun x ↦ by
      have h1 : (boolPairEquiv hij ha).symm (boolPairEquiv hij ha x) = x :=
        (boolPairEquiv hij ha).left_inv x
      rw [h1]),
    Fintype.sum_prod_type]
  have hcond : ∀ b1 b2 : Bool,
      (restrictState hba ((boolPairEquiv hij ha).symm (b1, b2)) = x_b) ↔
        b1 = boolSingEquiv hb x_b := by
    intro b1 b2
    constructor
    · intro h
      have hev := congr_fun h ⟨i, hb ▸ Finset.mem_singleton_self i⟩
      simpa [restrictState_apply, boolPairEquiv, boolSingEquiv] using hev
    · intro h
      ext k
      have hk : k = ⟨i, hb ▸ Finset.mem_singleton_self i⟩ :=
        Subtype.ext (Finset.mem_singleton.mp (hb ▸ k.2))
      subst hk
      simpa [restrictState_apply, boolPairEquiv, boolSingEquiv] using h
  have hsum_eq :
      (∑ b1 : Bool, ∑ b2 : Bool,
        if restrictState hba ((boolPairEquiv hij ha).symm (b1, b2)) = x_b then
          p_a ((boolPairEquiv hij ha).symm (b1, b2)) else 0) =
      ∑ b1 : Bool, ∑ b2 : Bool,
        if b1 = boolSingEquiv hb x_b then
          p_a ((boolPairEquiv hij ha).symm (b1, b2)) else 0 := by
    refine Finset.sum_congr rfl fun b1 _ ↦ Finset.sum_congr rfl fun b2 _ ↦ ?_
    by_cases h1 : b1 = boolSingEquiv hb x_b
    · rw [ite_eq_left ((hcond b1 b2).mpr h1), ite_eq_left h1]
    · rw [ite_eq_right (fun h ↦ h1 ((hcond b1 b2).mp h)), ite_eq_right h1]
  rw [hsum_eq]
  simp_rw [hpa]
  have hx_eq : x_b = (boolSingEquiv hb).symm (boolSingEquiv hb x_b) :=
    ((boolSingEquiv hb).left_inv x_b).symm
  have hden1 : μ_i * (16 * μ_j + 1) + (μ_j + 16) ≠ 0 := by positivity
  have hden2 : M_i + 1 ≠ 0 := by positivity
  have hden3 : μ_j + 16 ≠ 0 := by positivity
  cases hbx : boolSingEquiv hb x_b <;>
    · rw [hx_eq, hbx, hpb]
      simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, hfix]
      field_simp [hden1, hden2, hden3]
      ring

private def evalAt (s : Finset (Fin 4)) (i : Fin 4)
    (st : RegionState (fun _ : Fin 4 ↦ Bool) s) : Bool :=
  if hi : i ∈ s then st ⟨i, hi⟩ else false

/-- Ferromagnetic Ising potential on `diamondGraphHypergraph` with coupling `J = \ln 16` on
all `5` edges and vertex external field `B_0 = \ln(11 / 10)` on `{0}`. -/
noncomputable def diamondIsingPotential :
    C0 diamondGraphHypergraph (fun _ : Fin 4 ↦ Bool) :=
  fun a x ↦
    if a.1.card = 2 then
      (if ∀ i : Fin 4, i ∈ a.1 → ∀ j : Fin 4, j ∈ a.1 →
          (if hi : i ∈ a.1 then x ⟨i, hi⟩ else false) =
            (if hj : j ∈ a.1 then x ⟨j, hj⟩ else false) then
        -Real.log 16 else 0)
    else if a.1 = {0} then
      (if (if h0 : (0 : Fin 4) ∈ a.1 then x ⟨0, h0⟩ else false) then -Real.log (11 / 10) else 0)
    else 0

private noncomputable def cavF (t : ℝ) : ℝ := (16 * t + 1) / (t + 16)

private noncomputable def cavFinv (t : ℝ) : ℝ := (16 * t - 1) / (16 - t)

private noncomputable def cavU (z : ℝ) : ℝ := cavFinv z / ((11 / 10) * cavF (cavF z ^ 2))

private noncomputable def cavW (z : ℝ) : ℝ := cavFinv (cavU z)

private noncomputable def cavG (z : ℝ) : ℝ :=
  cavW z - cavF (cavF z * cavF ((11 / 10) * cavU z ^ 2))

private lemma cavF_pos {t : ℝ} (ht : 0 < t) : 0 < cavF t := by
  dsimp only [cavF]
  positivity

private lemma cavFinv_pos_lt {t : ℝ} (ht1 : 1 / 16 < t) (ht2 : t < 16) :
    0 < cavFinv t := by
  dsimp only [cavFinv]
  have hnum : 0 < 16 * t - 1 := by linarith
  have hden : 0 < 16 - t := by linarith
  exact div_pos hnum hden

private lemma cavF_cavFinv {t : ℝ} (ht : t ≠ 16) : cavF (cavFinv t) = t := by
  have h16 : 16 - t ≠ 0 := sub_ne_zero.mpr ht.symm
  dsimp only [cavF, cavFinv]
  field_simp [h16]
  ring

private noncomputable def diamondFluxVal (z : ℝ) (d c : Finset (Fin 4)) (b : Bool) : ℝ :=
  if ¬ b then 0
  else if (0 : Fin 4) ∈ c then
    if ((0 : Fin 4) ∈ d ∧ (1 : Fin 4) ∈ d) ∨ ((0 : Fin 4) ∈ d ∧ (3 : Fin 4) ∈ d) then
      -Real.log (cavU z)
    else if (0 : Fin 4) ∈ d ∧ (2 : Fin 4) ∈ d then
      -Real.log (cavF (cavF z ^ 2))
    else 0
  else if (2 : Fin 4) ∈ c then
    if ((1 : Fin 4) ∈ d ∧ (2 : Fin 4) ∈ d) ∨ ((2 : Fin 4) ∈ d ∧ (3 : Fin 4) ∈ d) then
      -Real.log (cavF z)
    else if (0 : Fin 4) ∈ d ∧ (2 : Fin 4) ∈ d then
      -Real.log (cavF ((11 / 10) * cavU z ^ 2))
    else 0
  else if (1 : Fin 4) ∈ c then
    if (0 : Fin 4) ∈ d ∧ (1 : Fin 4) ∈ d then -Real.log z
    else if (1 : Fin 4) ∈ d ∧ (2 : Fin 4) ∈ d then -Real.log (cavW z)
    else 0
  else if (3 : Fin 4) ∈ c then
    if (0 : Fin 4) ∈ d ∧ (3 : Fin 4) ∈ d then -Real.log z
    else if (2 : Fin 4) ∈ d ∧ (3 : Fin 4) ∈ d then -Real.log (cavW z)
    else 0
  else 0

private noncomputable def diamondCavityFlux (z : ℝ) :
    C1 diamondGraphHypergraph (fun _ : Fin 4 ↦ Bool) :=
  fun e x_c ↦
    diamondFluxVal z e.1.1.1 e.1.2.1
      (evalAt e.1.2.1 0 x_c || evalAt e.1.2.1 1 x_c || evalAt e.1.2.1 2 x_c || evalAt e.1.2.1 3 x_c)

private lemma sum_diamondGraphHypergraph (g : diamondGraphHypergraph → ℝ) :
    (∑ a : diamondGraphHypergraph, g a) =
      g ⟨{0, 1}, by decide⟩ + g ⟨{1, 2}, by decide⟩ + g ⟨{0, 2}, by decide⟩ +
      g ⟨{0, 3}, by decide⟩ + g ⟨{2, 3}, by decide⟩ + g ⟨{0}, by decide⟩ +
      g ⟨{1}, by decide⟩ + g ⟨{2}, by decide⟩ + g ⟨{3}, by decide⟩ + g ⟨∅, by decide⟩ := by
  let gExt : Finset (Fin 4) → ℝ := fun s ↦
    if hs : s ∈ diamondGraphHypergraph then g ⟨s, hs⟩ else 0
  have hgExt : ∀ (s : Finset (Fin 4)) (hs : s ∈ diamondGraphHypergraph), gExt s = g ⟨s, hs⟩ :=
    fun s hs ↦ dite_eq_left hs
  have h1 : (∑ a : diamondGraphHypergraph, g a) = ∑ a : diamondGraphHypergraph, gExt a.1 :=
    Finset.sum_congr rfl fun a _ ↦ (hgExt a.1 a.2).symm
  rw [h1, Finset.sum_coe_sort diamondGraphHypergraph gExt]
  dsimp only [diamondGraphHypergraph]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, hgExt {0, 1} (by decide), hgExt {1, 2} (by decide),
    hgExt {0, 2} (by decide), hgExt {0, 3} (by decide), hgExt {2, 3} (by decide),
    hgExt {0} (by decide), hgExt {1} (by decide), hgExt {2} (by decide),
    hgExt {3} (by decide), hgExt ∅ (by decide)]
  abel

private lemma diamond_empty_gibbs {V : C0 diamondGraphHypergraph (fun _ : Fin 4 ↦ Bool)}
    {a : diamondGraphHypergraph} (ha : a.1 = ∅)
    (x : RegionState (fun _ : Fin 4 ↦ Bool) a.1) :
    gibbsMap diamondGraphHypergraph (fun _ : Fin 4 ↦ Bool) 1 V a x = 1 := by
  let _inst : Unique (RegionState (fun _ : Fin 4 ↦ Bool) a.1) :=
    { default := x
      uniq := fun y ↦ by
        ext i
        exact False.elim (Finset.notMem_empty i.1 (ha ▸ i.2)) }
  rw [gibbsMap_apply, localGibbsState_def, localPartitionFn_apply, Fintype.sum_unique]
  exact div_self (Real.exp_ne_zero _)

private lemma diamond_ising_edge_gibbs {i j : Fin 4} (hij : i ≠ j)
    {a : diamondGraphHypergraph} (ha : a.1 = {i, j})
    {V : RegionState (fun _ : Fin 4 ↦ Bool) a.1 → ℝ} {μ_i μ_j : ℝ}
    (hV : ∀ b1 b2 : Bool,
      Real.exp (-1 * V ((boolPairEquiv hij ha).symm (b1, b2))) =
        (if b1 = b2 then 16 else 1) * (if b1 then μ_i else 1) * (if b2 then μ_j else 1)) :
    ∀ b1 b2 : Bool,
      localGibbsState (fun _ : Fin 4 ↦ Bool) 1 V ((boolPairEquiv hij ha).symm (b1, b2)) =
        ((if b1 = b2 then 16 else 1) * (if b1 then μ_i else 1) * (if b2 then μ_j else 1)) /
          (μ_i * (16 * μ_j + 1) + (μ_j + 16)) := fun b1 b2 ↦ by
  rw [localGibbsState_def, hV b1 b2, localPartitionFn_apply,
    Fintype.sum_equiv (boolPairEquiv hij ha) _
      (fun q ↦ Real.exp (-1 * V ((boolPairEquiv hij ha).symm q)))
      (fun x ↦ congrArg (fun y ↦ Real.exp (-1 * V y)) ((boolPairEquiv hij ha).left_inv x).symm),
    Fintype.sum_prod_type]
  have hsum : (∑ x1 : Bool, ∑ x2 : Bool, Real.exp (-1 * V ((boolPairEquiv hij ha).symm (x1, x2)))) =
      μ_i * (16 * μ_j + 1) + (μ_j + 16) := by
    simp_rw [hV]
    simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]; ring
  rw [hsum]

private lemma diamond_ising_sing_gibbs {i : Fin 4}
    {a : diamondGraphHypergraph} (ha : a.1 = {i})
    {V : RegionState (fun _ : Fin 4 ↦ Bool) a.1 → ℝ} {M_i : ℝ}
    (hV : ∀ b1 : Bool,
      Real.exp (-1 * V ((boolSingEquiv ha).symm b1)) = if b1 then M_i else 1) :
    ∀ b1 : Bool,
      localGibbsState (fun _ : Fin 4 ↦ Bool) 1 V ((boolSingEquiv ha).symm b1) =
        (if b1 then M_i else 1) / (M_i + 1) := fun b1 ↦ by
  rw [localGibbsState_def, hV b1, localPartitionFn_apply, Fintype.sum_equiv (boolSingEquiv ha) _
    (fun q ↦ Real.exp (-1 * V ((boolSingEquiv ha).symm q)))
    (fun x ↦ congrArg (fun y ↦ Real.exp (-1 * V y)) ((boolSingEquiv ha).left_inv x).symm),
    Fintype.sum_bool]
  simp_rw [hV]; simp only [Bool.false_eq_true, ↓reduceIte]

private lemma sum_insert_ne {α : Type} [DecidableEq α] {x : α} {s : Finset α}
    (h : decide (x ∉ s) = true) (f : α → ℝ) :
    (∑ y ∈ Insert.insert x s, f y) = f x + ∑ y ∈ s, f y :=
  Finset.sum_insert (of_decide_eq_true h)

private noncomputable def diamondPotTerm (b : Finset (Fin 4)) (f : Fin 4 → Bool) : ℝ :=
  if (0 : Fin 4) ∈ b ∧ (1 : Fin 4) ∈ b then (if f 0 = f 1 then -Real.log 16 else 0)
  else if (1 : Fin 4) ∈ b ∧ (2 : Fin 4) ∈ b then (if f 1 = f 2 then -Real.log 16 else 0)
  else if (0 : Fin 4) ∈ b ∧ (2 : Fin 4) ∈ b then (if f 0 = f 2 then -Real.log 16 else 0)
  else if (0 : Fin 4) ∈ b ∧ (3 : Fin 4) ∈ b then (if f 0 = f 3 then -Real.log 16 else 0)
  else if (2 : Fin 4) ∈ b ∧ (3 : Fin 4) ∈ b then (if f 2 = f 3 then -Real.log 16 else 0)
  else if (0 : Fin 4) ∈ b then (if f 0 then -Real.log (11 / 10) else 0)
  else 0

private noncomputable def diamondFluxTerm (z : ℝ) (p : Finset (Fin 4) × Finset (Fin 4))
    (f : Fin 4 → Bool) : ℝ :=
  diamondFluxVal z p.2 p.1
    ((0 ∈ p.1 && f 0) || (1 ∈ p.1 && f 1) || (2 ∈ p.1 && f 2) || (3 ∈ p.1 && f 3))

private lemma evalAt_pair {i j : Fin 4} (hij : i ≠ j) {s : Finset (Fin 4)} (hs : s = {i, j})
    (b1 b2 : Bool) (k : Fin 4) :
    evalAt s k ((boolPairEquiv hij hs).symm (b1, b2)) =
      if k = i then b1 else if k = j then b2 else false := by
  subst hs; dsimp only [evalAt, boolPairEquiv]
  by_cases hki : k = i
  · subst hki; rw [dite_eq_left (Finset.mem_insert_self k {j}), ite_eq_left rfl]; simp
  · by_cases hkj : k = j
    · subst hkj
      rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self k)),
        ite_eq_right hki, ite_eq_left rfl]
      simp [hki]
    · have hnot : ¬ k ∈ ({i, j} : Finset (Fin 4)) := by simp [hki, hkj]
      rw [dite_eq_right hnot, ite_eq_right hki, ite_eq_right hkj]

private lemma evalAt_sing {i : Fin 4} {s : Finset (Fin 4)} (hs : s = {i}) (b1 : Bool) (k : Fin 4) :
    evalAt s k ((boolSingEquiv hs).symm b1) = if k = i then b1 else false := by
  subst hs; dsimp only [evalAt, boolSingEquiv]
  by_cases hki : k = i
  · subst hki; rw [dite_eq_left (Finset.mem_singleton_self k), ite_eq_left rfl]; rfl
  · have hnot : ¬ k ∈ ({i} : Finset (Fin 4)) := by simp [hki]
    rw [dite_eq_right hnot, ite_eq_right hki]

private lemma evalAt_restrict {a b : Finset (Fin 4)} (hba : b ⊆ a) (k : Fin 4)
    (st : RegionState (fun _ : Fin 4 ↦ Bool) a) :
    evalAt b k (restrictState hba st) = if k ∈ b then evalAt a k st else false := by
  dsimp only [evalAt]
  by_cases hkb : k ∈ b
  · rw [dite_eq_left hkb, restrictState_apply, ite_eq_left hkb, dite_eq_left (hba hkb)]
  · rw [dite_eq_right hkb, ite_eq_right hkb]

private lemma diamond_zeta_expand (z : ℝ) (a : diamondGraphHypergraph)
    (st : RegionState (fun _ : Fin 4 ↦ Bool) a.1) :
    zetaTransform diamondGraphHypergraph (fun _ : Fin 4 ↦ Bool)
      (diamondIsingPotential + boundary diamondGraphHypergraph (fun _ : Fin 4 ↦ Bool)
        (diamondCavityFlux z)) a st =
    (∑ b ∈ diamondGraphHypergraph.filter (fun b ↦ b ⊆ a.1),
      diamondPotTerm b (fun k ↦ evalAt a.1 k st)) +
    (∑ p ∈ (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ a.1 ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ a.1),
      diamondFluxTerm z p (fun k ↦ evalAt a.1 k st)) := by
  rw [map_add, Pi.add_apply, Pi.add_apply, zetaTransform_apply, zetaTransform_boundary_eq]
  congr 1
  · have h1 :
        (∑ b : diamondGraphHypergraph,
          if hba : b.1 ⊆ a.1 then diamondIsingPotential b (restrictState hba st) else 0) =
        ∑ b : diamondGraphHypergraph,
          if b.1 ⊆ a.1 then diamondPotTerm b.1 (fun k ↦ evalAt a.1 k st) else 0 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hba : b.1 ⊆ a.1
      · rw [dite_eq_left hba, ite_eq_left hba]
        have hst_eval : ∀ (k : Fin 4),
            (if hk : k ∈ b.1 then restrictState hba st ⟨k, hk⟩ else false) =
              if k ∈ b.1 then evalAt a.1 k st else false := fun k ↦ by
          simpa only [evalAt] using evalAt_restrict hba k st
        rcases b with ⟨b_val, hb_mem⟩
        change (if b_val.card = 2 then
          (if ∀ i : Fin 4, i ∈ b_val → ∀ j : Fin 4, j ∈ b_val →
              (if hi : i ∈ b_val then restrictState hba st ⟨i, hi⟩ else false) =
                (if hj : j ∈ b_val then restrictState hba st ⟨j, hj⟩ else false) then
            -Real.log 16 else 0)
          else if b_val = {0} then
            (if (if h0 : (0 : Fin 4) ∈ b_val then restrictState hba st ⟨0, h0⟩ else false) then
              -Real.log (11 / 10) else 0)
          else 0) = diamondPotTerm b_val (fun k ↦ evalAt a.1 k st)
        simp_rw [hst_eval]
        fin_cases hb_mem <;> simp [diamondPotTerm] <;> grind
      · rw [dite_eq_right hba, ite_eq_right hba]
    rw [h1, Finset.sum_coe_sort diamondGraphHypergraph (fun s ↦
      if s ⊆ a.1 then diamondPotTerm s (fun k ↦ evalAt a.1 k st) else 0), Finset.sum_filter]
  · let g2 : Finset (Fin 4) → Finset (Fin 4) → ℝ := fun c d ↦
      if c ≠ ∅ ∧ c ⊆ a.1 ∧ c ⊂ d ∧ ¬ d ⊆ a.1 then
        diamondFluxTerm z (c, d) (fun k ↦ evalAt a.1 k st)
      else 0
    have h2 :
        (∑ c : diamondGraphHypergraph,
          if hca : c.1 ⊆ a.1 then
            ∑ d : diamondGraphHypergraph,
              if hcd : c.1 ⊂ d.1 then
                if ¬ d.1 ⊆ a.1 then
                  diamondCavityFlux z ⟨(d, c), hcd⟩ (restrictState hca st)
                else 0
              else 0
          else 0) =
        ∑ c : diamondGraphHypergraph, ∑ d : diamondGraphHypergraph, g2 c.1 d.1 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hca : c.1 ⊆ a.1
      · rw [dite_eq_left hca]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        dsimp only [g2]
        by_cases hc0 : c.1 = ∅
        · have hnot : ¬ (c.1 ≠ ∅ ∧ c.1 ⊆ a.1 ∧ c.1 ⊂ d.1 ∧ ¬ d.1 ⊆ a.1) := fun h ↦ h.1 hc0
          rw [ite_eq_right hnot]
          split_ifs
          all_goals simp [diamondCavityFlux, diamondFluxVal, hc0, evalAt]
        · by_cases hcd : c.1 ⊂ d.1
          · rw [dite_eq_left hcd]
            by_cases hda : ¬ d.1 ⊆ a.1
            · rw [ite_eq_left hda, ite_eq_left ⟨hc0, hca, hcd, hda⟩]
              dsimp only [diamondCavityFlux, diamondFluxTerm]
              simp_rw [evalAt_restrict hca]
              have hbool : ∀ k : Fin 4,
                  (if k ∈ c.1 then evalAt a.1 k st else false) =
                    (decide (k ∈ c.1) && evalAt a.1 k st) := fun k ↦ by
                by_cases hk : k ∈ c.1 <;> simp [hk]
              simp_rw [hbool]
            · rw [ite_eq_right hda, ite_eq_right (fun h ↦ hda h.2.2.2)]
          · rw [dite_eq_right hcd, ite_eq_right (fun h ↦ hcd h.2.2.1)]
      · rw [dite_eq_right hca]
        exact (Finset.sum_eq_zero fun d _ ↦ by
          dsimp only [g2]; rw [ite_eq_right (fun h ↦ hca h.2.1)]).symm
    have hc2 : (∑ c : diamondGraphHypergraph, ∑ d : diamondGraphHypergraph, g2 c.1 d.1) =
        ∑ c ∈ diamondGraphHypergraph, ∑ d ∈ diamondGraphHypergraph, g2 c d := by
      rw [← Finset.sum_coe_sort diamondGraphHypergraph
        (fun c ↦ ∑ d ∈ diamondGraphHypergraph, g2 c d)]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_coe_sort diamondGraphHypergraph (g2 c.1)
    rw [h2, hc2, ← Finset.sum_product', Finset.sum_filter]

private lemma diamond_zeta_edges {z : ℝ} (hz1 : 1 / 16 < z)
    (hu1 : 1 / 16 < cavU z) (hu2 : cavU z < 16) :
    let K := diamondGraphHypergraph
    let E : Fin 4 → Type := fun _ ↦ Bool
    let v := diamondIsingPotential + boundary K E (diamondCavityFlux z)
    let u := cavU z; let w := cavW z; let y := cavF z
    let m02 := cavF ((11 / 10) * u ^ 2); let m20 := cavF (y ^ 2)
    (∀ (a : K) (ha : a.1 = {0, 1}) (b1 b2 : Bool),
      Real.exp (-1 * zetaTransform K E v a ((boolPairEquiv (by decide : (0 : Fin 4) ≠ 1) ha).symm
        (b1, b2))) =
        (if b1 = b2 then 16 else 1) * (if b1 then (11 / 10) * u * m20 else 1) *
          (if b2 then w else 1)) ∧
    (∀ (a : K) (ha : a.1 = {0, 3}) (b1 b2 : Bool),
      Real.exp (-1 * zetaTransform K E v a ((boolPairEquiv (by decide : (0 : Fin 4) ≠ 3) ha).symm
        (b1, b2))) =
        (if b1 = b2 then 16 else 1) * (if b1 then (11 / 10) * u * m20 else 1) *
          (if b2 then w else 1)) ∧
    (∀ (a : K) (ha : a.1 = {1, 2}) (b1 b2 : Bool),
      Real.exp (-1 * zetaTransform K E v a ((boolPairEquiv (by decide : (1 : Fin 4) ≠ 2) ha).symm
        (b1, b2))) =
        (if b1 = b2 then 16 else 1) * (if b1 then z else 1) *
          (if b2 then y * m02 else 1)) ∧
    (∀ (a : K) (ha : a.1 = {2, 3}) (b1 b2 : Bool),
      Real.exp (-1 * zetaTransform K E v a ((boolPairEquiv (by decide : (2 : Fin 4) ≠ 3) ha).symm
        (b1, b2))) =
        (if b1 = b2 then 16 else 1) * (if b1 then y * m02 else 1) *
          (if b2 then z else 1)) ∧
    (∀ (a : K) (ha : a.1 = {0, 2}) (b1 b2 : Bool),
      Real.exp (-1 * zetaTransform K E v a ((boolPairEquiv (by decide : (0 : Fin 4) ≠ 2) ha).symm
        (b1, b2))) =
        (if b1 = b2 then 16 else 1) * (if b1 then (11 / 10) * u ^ 2 else 1) *
          (if b2 then y ^ 2 else 1)) := by
  have hz_pos : 0 < z := by linarith
  have hu_pos : 0 < cavU z := by linarith
  have hexp_u := Real.exp_log hu_pos
  have hexp_w : Real.exp (Real.log (cavW z)) = cavW z := Real.exp_log (cavFinv_pos_lt hu1 hu2)
  have hexp_y := Real.exp_log (cavF_pos hz_pos)
  have hexp_m02 := Real.exp_log (cavF_pos (mul_pos (by norm_num : (0 : ℝ) < 11 / 10)
    (sq_pos_of_pos hu_pos)))
  have hexp_m20 := Real.exp_log (cavF_pos (sq_pos_of_pos (cavF_pos hz_pos)))
  have hexp_z := Real.exp_log hz_pos
  have hexp_16 := Real.exp_log (by norm_num : (0 : ℝ) < 16)
  have hexp_b0 := Real.exp_log (by norm_num : (0 : ℝ) < 11 / 10)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b1 b2
    obtain rfl : a = ⟨{0, 1}, by decide⟩ := Subtype.ext ha
    rw [diamond_zeta_expand,
      show diamondGraphHypergraph.filter (fun b ↦ b ⊆ {0, 1}) = {{0, 1}, {0}, {1}, ∅} by decide,
      show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ {0, 1} ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ {0, 1}) =
        {({0}, {0, 3}), ({0}, {0, 2}), ({1}, {1, 2})} by decide]
    cases b1 <;> cases b2
    all_goals
      repeat rw [sum_insert_ne rfl]
      simp [diamondPotTerm, diamondFluxTerm, diamondFluxVal,
        evalAt_pair (by decide : (0 : Fin 4) ≠ 1) rfl, Real.exp_add, hexp_u, hexp_w,
        hexp_m20, hexp_16, hexp_b0]
    all_goals ring
  · intro a ha b1 b2
    obtain rfl : a = ⟨{0, 3}, by decide⟩ := Subtype.ext ha
    rw [diamond_zeta_expand,
      show diamondGraphHypergraph.filter (fun b ↦ b ⊆ {0, 3}) = {{0, 3}, {0}, {3}, ∅} by decide,
      show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ {0, 3} ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ {0, 3}) =
        {({0}, {0, 1}), ({0}, {0, 2}), ({3}, {2, 3})} by decide]
    cases b1 <;> cases b2
    all_goals
      repeat rw [sum_insert_ne rfl]
      simp [diamondPotTerm, diamondFluxTerm, diamondFluxVal,
        evalAt_pair (by decide : (0 : Fin 4) ≠ 3) rfl, Real.exp_add, hexp_u, hexp_w,
        hexp_m20, hexp_16, hexp_b0]
    all_goals ring
  · intro a ha b1 b2
    obtain rfl : a = ⟨{1, 2}, by decide⟩ := Subtype.ext ha
    rw [diamond_zeta_expand,
      show diamondGraphHypergraph.filter (fun b ↦ b ⊆ {1, 2}) = {{1, 2}, {1}, {2}, ∅} by decide,
      show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ {1, 2} ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ {1, 2}) =
        {({1}, {0, 1}), ({2}, {2, 3}), ({2}, {0, 2})} by decide]
    cases b1 <;> cases b2
    all_goals
      repeat rw [sum_insert_ne rfl]
      simp [diamondPotTerm, diamondFluxTerm, diamondFluxVal,
        evalAt_pair (by decide : (1 : Fin 4) ≠ 2) rfl, Real.exp_add, hexp_y, hexp_m02,
        hexp_z, hexp_16]
    all_goals ring
  · intro a ha b1 b2
    obtain rfl : a = ⟨{2, 3}, by decide⟩ := Subtype.ext ha
    rw [diamond_zeta_expand,
      show diamondGraphHypergraph.filter (fun b ↦ b ⊆ {2, 3}) = {{2, 3}, {2}, {3}, ∅} by decide,
      show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ {2, 3} ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ {2, 3}) =
        {({2}, {1, 2}), ({2}, {0, 2}), ({3}, {0, 3})} by decide]
    cases b1 <;> cases b2
    all_goals
      repeat rw [sum_insert_ne rfl]
      simp [diamondPotTerm, diamondFluxTerm, diamondFluxVal,
        evalAt_pair (by decide : (2 : Fin 4) ≠ 3) rfl, Real.exp_add, hexp_y, hexp_m02,
        hexp_z, hexp_16]
    all_goals ring
  · intro a ha b1 b2
    obtain rfl : a = ⟨{0, 2}, by decide⟩ := Subtype.ext ha
    rw [diamond_zeta_expand,
      show diamondGraphHypergraph.filter (fun b ↦ b ⊆ {0, 2}) = {{0, 2}, {0}, {2}, ∅} by decide,
      show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ {0, 2} ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ {0, 2}) =
        {({0}, {0, 1}), ({0}, {0, 3}), ({2}, {1, 2}), ({2}, {2, 3})} by decide]
    cases b1 <;> cases b2
    all_goals
      repeat rw [sum_insert_ne rfl]
      simp [diamondPotTerm, diamondFluxTerm, diamondFluxVal,
        evalAt_pair (by decide : (0 : Fin 4) ≠ 2) rfl, Real.exp_add, hexp_u, hexp_y,
        hexp_16, hexp_b0]
    all_goals ring

private lemma diamond_zeta_verts {z : ℝ} (hz1 : 1 / 16 < z)
    (hu1 : 1 / 16 < cavU z) (hu2 : cavU z < 16) :
    let K := diamondGraphHypergraph
    let E : Fin 4 → Type := fun _ ↦ Bool
    let v := diamondIsingPotential + boundary K E (diamondCavityFlux z)
    let u := cavU z; let w := cavW z; let y := cavF z
    let m02 := cavF ((11 / 10) * u ^ 2); let m20 := cavF (y ^ 2)
    (∀ (a : K) (ha : a.1 = {0}) (b1 : Bool),
      Real.exp (-1 * zetaTransform K E v a ((boolSingEquiv ha).symm b1)) =
        if b1 then (11 / 10) * u ^ 2 * m20 else 1) ∧
    (∀ (a : K) (ha : a.1 = {1}) (b1 : Bool),
      Real.exp (-1 * zetaTransform K E v a ((boolSingEquiv ha).symm b1)) =
        if b1 then z * w else 1) ∧
    (∀ (a : K) (ha : a.1 = {2}) (b1 : Bool),
      Real.exp (-1 * zetaTransform K E v a ((boolSingEquiv ha).symm b1)) =
        if b1 then y ^ 2 * m02 else 1) ∧
    (∀ (a : K) (ha : a.1 = {3}) (b1 : Bool),
      Real.exp (-1 * zetaTransform K E v a ((boolSingEquiv ha).symm b1)) =
        if b1 then z * w else 1) := by
  have hz_pos : 0 < z := by linarith
  have hu_pos : 0 < cavU z := by linarith
  have hexp_u := Real.exp_log hu_pos
  have hexp_w : Real.exp (Real.log (cavW z)) = cavW z := Real.exp_log (cavFinv_pos_lt hu1 hu2)
  have hexp_y := Real.exp_log (cavF_pos hz_pos)
  have hexp_m02 := Real.exp_log (cavF_pos (mul_pos (by norm_num : (0 : ℝ) < 11 / 10)
    (sq_pos_of_pos hu_pos)))
  have hexp_m20 := Real.exp_log (cavF_pos (sq_pos_of_pos (cavF_pos hz_pos)))
  have hexp_z := Real.exp_log hz_pos
  have hexp_b0 := Real.exp_log (by norm_num : (0 : ℝ) < 11 / 10)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b1
    obtain rfl : a = ⟨{0}, by decide⟩ := Subtype.ext ha
    rw [diamond_zeta_expand,
      show diamondGraphHypergraph.filter (fun b ↦ b ⊆ {0}) = {{0}, ∅} by decide,
      show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ {0} ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ {0}) =
        {({0}, {0, 1}), ({0}, {0, 3}), ({0}, {0, 2})} by decide]
    cases b1
    all_goals
      repeat rw [sum_insert_ne rfl]
      simp [diamondPotTerm, diamondFluxTerm, diamondFluxVal, evalAt_sing rfl, Real.exp_add,
        hexp_u, hexp_m20, hexp_b0]
    ring
  · intro a ha b1
    obtain rfl : a = ⟨{1}, by decide⟩ := Subtype.ext ha
    rw [diamond_zeta_expand,
      show diamondGraphHypergraph.filter (fun b ↦ b ⊆ {1}) = {{1}, ∅} by decide,
      show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ {1} ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ {1}) =
        {({1}, {0, 1}), ({1}, {1, 2})} by decide]
    cases b1
    all_goals
      repeat rw [sum_insert_ne rfl]
      simp [diamondPotTerm, diamondFluxTerm, diamondFluxVal, evalAt_sing rfl, Real.exp_add,
        hexp_w, hexp_z]
    ring
  · intro a ha b1
    obtain rfl : a = ⟨{2}, by decide⟩ := Subtype.ext ha
    rw [diamond_zeta_expand,
      show diamondGraphHypergraph.filter (fun b ↦ b ⊆ {2}) = {{2}, ∅} by decide,
      show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ {2} ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ {2}) =
        {({2}, {1, 2}), ({2}, {2, 3}), ({2}, {0, 2})} by decide]
    cases b1
    all_goals
      repeat rw [sum_insert_ne rfl]
      simp [diamondPotTerm, diamondFluxTerm, diamondFluxVal, evalAt_sing rfl, Real.exp_add,
        hexp_y, hexp_m02]
    ring
  · intro a ha b1
    obtain rfl : a = ⟨{3}, by decide⟩ := Subtype.ext ha
    rw [diamond_zeta_expand,
      show diamondGraphHypergraph.filter (fun b ↦ b ⊆ {3}) = {{3}, ∅} by decide,
      show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
        (fun p ↦ p.1 ≠ ∅ ∧ p.1 ⊆ {3} ∧ p.1 ⊂ p.2 ∧ ¬ p.2 ⊆ {3}) =
        {({3}, {0, 3}), ({3}, {2, 3})} by decide]
    cases b1
    all_goals
      repeat rw [sum_insert_ne rfl]
      simp [diamondPotTerm, diamondFluxTerm, diamondFluxVal, evalAt_sing rfl, Real.exp_add,
        hexp_w, hexp_z]
    ring

private lemma diamond_consistent_and_energy {z : ℝ} (hz1 : 1 / 16 < z) (hz2 : z < 16)
    (hu1 : 1 / 16 < cavU z) (hu2 : cavU z < 16) (hG : cavG z = 0) :
    let K := diamondGraphHypergraph
    let E : Fin 4 → Type := fun _ ↦ Bool
    let v := diamondIsingPotential + boundary K E (diamondCavityFlux z)
    let u := cavU z
    let w := cavW z
    let y := cavF z
    let m02 := cavF ((11 / 10) * u ^ 2)
    let m20 := cavF (y ^ 2)
    let p0 := ((11 / 10) * u ^ 2 * m20) / ((11 / 10) * u ^ 2 * m20 + 1)
    let esame := fun μ ν : ℝ ↦ 16 * (μ * ν + 1) / (16 * (μ * ν + 1) + μ + ν)
    v ∈ homologyClass K E diamondIsingPotential ∩ consistentManifoldOne K E ∧
    pairing0 K E (gibbsMap K E 1 (zetaTransform K E v)) diamondIsingPotential =
      -Real.log (11 / 10) * p0 -
      Real.log 16 *
        (2 * esame ((11 / 10) * u * m20) w + 2 * esame z (y * m02) +
          esame ((11 / 10) * u ^ 2) (y ^ 2)) := by
  let K := diamondGraphHypergraph
  let E : Fin 4 → Type := fun _ ↦ Bool
  let v := diamondIsingPotential + boundary K E (diamondCavityFlux z)
  let u := cavU z
  let w := cavW z
  let y := cavF z
  let m02 := cavF ((11 / 10) * u ^ 2)
  let m20 := cavF (y ^ 2)
  have hz_pos : 0 < z := by linarith
  have hu_pos : 0 < u := by linarith
  have hw_pos : 0 < w := cavFinv_pos_lt hu1 hu2
  have hy_pos : 0 < y := cavF_pos hz_pos
  have hm02_pos : 0 < m02 := cavF_pos (by positivity)
  have hm20_pos : 0 < m20 := cavF_pos (by positivity)
  obtain ⟨h01, h03, h12, h23, h02⟩ := diamond_zeta_edges hz1 hu1 hu2
  obtain ⟨h0, h1, h2, h3⟩ := diamond_zeta_verts hz1 hu1 hu2
  have hw_eq : w = cavF (y * m02) := sub_eq_zero.mp hG
  have hu_eq : u = cavF w := (cavF_cavFinv hu2.ne).symm
  have hz_eq : z = cavF ((11 / 10) * u * m20) := by
    have hm20_ne : (11 / 10 : ℝ) * m20 ≠ 0 := by positivity
    have hmul : (11 / 10) * u * m20 = cavFinv z := by
      have hudef : u = cavFinv z / ((11 / 10) * m20) := rfl
      rw [hudef]; field_simp [hm20_ne]
    rw [hmul, cavF_cavFinv hz2.ne]
  have hy_eq : y = cavF z := rfl
  have hm02_eq : m02 = cavF ((11 / 10) * u ^ 2) := rfl
  have hm20_eq : m20 = cavF (y ^ 2) := rfl
  have hp_cons : gibbsMap K E 1 (zetaTransform K E v) ∈ consistentBeliefs K E := by
    rw [mem_consistentBeliefs_iff]
    refine ⟨fun a ↦ ⟨fun st ↦ localGibbsState_pos E 1 _ st, sum_localGibbsState_eq_one E 1 _⟩, ?_⟩
    ext e x_b
    rcases e with ⟨⟨a, b⟩, hba⟩
    rw [coboundary_apply, Pi.zero_apply, Pi.zero_apply, sub_eq_zero]
    by_cases hb0 : b.1 = ∅
    · rw [marginalProj_apply]
      have hfilt : ∀ st : RegionState E a.1, restrictState hba.le st = x_b := fun st ↦
        funext fun (i : b.1) ↦ False.elim (Finset.notMem_empty i.1 (hb0 ▸ i.2))
      simp_rw [hfilt]
      simp only [↓reduceIte]
      rw [diamond_empty_gibbs hb0 x_b]
      simp only [gibbsMap_apply]
      exact (sum_localGibbsState_eq_one E 1 _).symm
    · have hsing_eq : ∀ {i : Fin 4} (hi : b.1 = {i}) {j : Fin 4} (hij : i ≠ j)
          (ha : a.1 = {i, j}) {μ_i μ_j M_i : ℝ} (hμ_i : 0 < μ_i) (hμ_j : 0 < μ_j) (hM_i : 0 < M_i)
          (hVa : ∀ b1 b2 : Bool,
            Real.exp (-1 * zetaTransform K E v a ((boolPairEquiv hij ha).symm (b1, b2))) =
              (if b1 = b2 then 16 else 1) * (if b1 then μ_i else 1) * (if b2 then μ_j else 1))
          (hVb : ∀ b1 : Bool,
            Real.exp (-1 * zetaTransform K E v b ((boolSingEquiv hi).symm b1)) =
              if b1 then M_i else 1)
          (hfix : M_i = μ_i * cavF μ_j),
          gibbsMap K E 1 (zetaTransform K E v) b x_b =
            marginalProj hba.le (gibbsMap K E 1 (zetaTransform K E v) a) x_b := by
        intro i hi j hij ha μ_i μ_j M_i hμ_i hμ_j hM_i hVa hVb hfix
        exact (congr_fun (isingEdge_marginal_eq hij ha hi hba.le hμ_i hμ_j hM_i
          (diamond_ising_edge_gibbs hij ha hVa)
          (diamond_ising_sing_gibbs hi hVb)
          (by simpa [cavF, mul_div_assoc] using hfix)) x_b).symm
      have hsing_eq_rev : ∀ {i j : Fin 4} (hij : i ≠ j) (hj : b.1 = {j})
          (ha : a.1 = {i, j}) {μ_i μ_j M_j : ℝ} (hμ_i : 0 < μ_i) (hμ_j : 0 < μ_j) (hM_j : 0 < M_j)
          (hVa : ∀ b1 b2 : Bool,
            Real.exp (-1 * zetaTransform K E v a ((boolPairEquiv hij ha).symm (b1, b2))) =
              (if b1 = b2 then 16 else 1) * (if b1 then μ_i else 1) * (if b2 then μ_j else 1))
          (hVb : ∀ b1 : Bool,
            Real.exp (-1 * zetaTransform K E v b ((boolSingEquiv hj).symm b1)) =
              if b1 then M_j else 1)
          (hfix : M_j = μ_j * cavF μ_i),
          gibbsMap K E 1 (zetaTransform K E v) b x_b =
            marginalProj hba.le (gibbsMap K E 1 (zetaTransform K E v) a) x_b := by
        intro i j hij hj ha μ_i μ_j M_j hμ_i hμ_j hM_j hVa hVb hfix
        have ha' : a.1 = {j, i} := ha.trans (Finset.pair_comm i j)
        have hVa' : ∀ b1 b2 : Bool,
            Real.exp (-1 * zetaTransform K E v a ((boolPairEquiv hij.symm ha').symm (b1, b2))) =
              (if b1 = b2 then 16 else 1) * (if b1 then μ_j else 1) * (if b2 then μ_i else 1) := by
          intro b1 b2
          have heqv : (boolPairEquiv hij.symm ha').symm (b1, b2) =
              (boolPairEquiv hij ha).symm (b2, b1) := by
            ext k; rcases k with ⟨k_val, hk⟩
            rw [ha, Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp [boolPairEquiv, hij, hij.symm]
          rw [heqv, hVa b2 b1]
          cases b1 <;> cases b2 <;> simp; ring
        exact hsing_eq hj hij.symm ha' hμ_j hμ_i hM_j hVa' hVb hfix
      have hpair : (a.1, b.1) ∈ (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
          (fun p ↦ p.2 ≠ ∅ ∧ p.2 ⊂ p.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a.2, b.2⟩, hb0, hba⟩
      rw [show (diamondGraphHypergraph ×ˢ diamondGraphHypergraph).filter
            (fun p ↦ p.2 ≠ ∅ ∧ p.2 ⊂ p.1) =
          {({0, 1}, {0}), ({0, 1}, {1}), ({1, 2}, {1}), ({1, 2}, {2}),
            ({0, 2}, {0}), ({0, 2}, {2}), ({0, 3}, {0}), ({0, 3}, {3}),
            ({2, 3}, {2}), ({2, 3}, {3})} by decide] at hpair
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hpair
      rcases hpair with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ |
          ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · exact hsing_eq hb1 (by decide : (0 : Fin 4) ≠ 1) ha1 (by positivity) hw_pos
          (by positivity) (h01 a ha1) (h0 b hb1) (by rw [← hu_eq]; ring)
      · exact hsing_eq_rev (by decide : (0 : Fin 4) ≠ 1) hb1 ha1 (by positivity) hw_pos
          (by positivity) (h01 a ha1) (h1 b hb1) (by rw [← hz_eq]; ring)
      · exact hsing_eq hb1 (by decide : (1 : Fin 4) ≠ 2) ha1 hz_pos (by positivity)
          (by positivity) (h12 a ha1) (h1 b hb1) (by rw [← hw_eq])
      · exact hsing_eq_rev (by decide : (1 : Fin 4) ≠ 2) hb1 ha1 hz_pos (by positivity)
          (by positivity) (h12 a ha1) (h2 b hb1) (by rw [← hy_eq]; ring)
      · exact hsing_eq hb1 (by decide : (0 : Fin 4) ≠ 2) ha1 (by positivity) (by positivity)
          (by positivity) (h02 a ha1) (h0 b hb1) (by rw [← hm20_eq])
      · exact hsing_eq_rev (by decide : (0 : Fin 4) ≠ 2) hb1 ha1 (by positivity) (by positivity)
          (by positivity) (h02 a ha1) (h2 b hb1) (by rw [← hm02_eq])
      · exact hsing_eq hb1 (by decide : (0 : Fin 4) ≠ 3) ha1 (by positivity) hw_pos
          (by positivity) (h03 a ha1) (h0 b hb1) (by rw [← hu_eq]; ring)
      · exact hsing_eq_rev (by decide : (0 : Fin 4) ≠ 3) hb1 ha1 (by positivity) hw_pos
          (by positivity) (h03 a ha1) (h3 b hb1) (by rw [← hz_eq]; ring)
      · exact hsing_eq hb1 (by decide : (2 : Fin 4) ≠ 3) ha1 (by positivity) hz_pos
          (by positivity) (h23 a ha1) (h2 b hb1) (by rw [← hy_eq]; ring)
      · exact hsing_eq_rev (by decide : (2 : Fin 4) ≠ 3) hb1 ha1 (by positivity) hz_pos
          (by positivity) (h23 a ha1) (h3 b hb1) (by rw [← hw_eq])
  refine ⟨⟨⟨diamondCavityFlux z, rfl⟩, (mem_consistentManifold_iff K E 1 v).mpr hp_cons⟩, ?_⟩
  rw [pairing0_apply, sum_diamondGraphHypergraph]
  have hedge_energy : ∀ {i j : Fin 4} (hij : i ≠ j)
      {a : K} (ha : a.1 = {i, j}) {μ_i μ_j : ℝ} (hμ_i : 0 < μ_i) (hμ_j : 0 < μ_j)
      (hVa : ∀ b1 b2 : Bool,
        Real.exp (-1 * zetaTransform K E v a ((boolPairEquiv hij ha).symm (b1, b2))) =
          (if b1 = b2 then 16 else 1) * (if b1 then μ_i else 1) * (if b2 then μ_j else 1)),
      (∑ st : RegionState E a.1,
        gibbsMap K E 1 (zetaTransform K E v) a st * diamondIsingPotential a st) =
      -Real.log 16 * (16 * (μ_i * μ_j + 1) / (16 * (μ_i * μ_j + 1) + μ_i + μ_j)) := by
    intro i j hij a ha μ_i μ_j hμ_i hμ_j hVa
    have hg := diamond_ising_edge_gibbs hij ha hVa
    rw [Fintype.sum_equiv (boolPairEquiv hij ha) _
      (fun q ↦ gibbsMap K E 1 (zetaTransform K E v) a ((boolPairEquiv hij ha).symm q) *
        diamondIsingPotential a ((boolPairEquiv hij ha).symm q))
      (fun st ↦ congrArg (fun q ↦ gibbsMap K E 1 (zetaTransform K E v) a q *
        diamondIsingPotential a q) ((boolPairEquiv hij ha).left_inv st).symm),
      Fintype.sum_prod_type]
    have hpot : ∀ b1 b2 : Bool,
        diamondIsingPotential a ((boolPairEquiv hij ha).symm (b1, b2)) =
          if b1 = b2 then -Real.log 16 else 0 := by
      intro b1 b2
      dsimp only [diamondIsingPotential]
      have hcard2 : a.1.card = 2 := by rw [ha, Finset.card_pair hij]
      rw [ite_eq_left hcard2]
      have hsame : (∀ k₁ : Fin 4, k₁ ∈ a.1 → ∀ k₂ : Fin 4, k₂ ∈ a.1 →
          (if hk₁ : k₁ ∈ a.1 then (boolPairEquiv hij ha).symm (b1, b2) ⟨k₁, hk₁⟩ else false) =
          (if hk₂ : k₂ ∈ a.1 then (boolPairEquiv hij ha).symm (b1, b2) ⟨k₂, hk₂⟩ else false)) ↔
          b1 = b2 := by
        have ha' : a.1 = {i, j} := ha
        constructor
        · intro h
          have hi : i ∈ a.1 := ha' ▸ Finset.mem_insert_self i {j}
          have hj : j ∈ a.1 := ha' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
          simpa [boolPairEquiv, hi, hj, hij.symm] using h i hi j hj
        · rintro rfl k₁ hk₁ k₂ hk₂
          have hk₁' := hk₁; have hk₂' := hk₂
          rw [ha', Finset.mem_insert, Finset.mem_singleton] at hk₁' hk₂'
          rcases hk₁' with rfl | rfl <;> rcases hk₂' with rfl | rfl <;>
            simp [boolPairEquiv, hk₁, hk₂, hij.symm]
      by_cases h12 : b1 = b2
      · rw [ite_eq_left (hsame.mpr h12), ite_eq_left h12]
      · rw [ite_eq_right (fun h ↦ h12 (hsame.mp h)), ite_eq_right h12]
    simp only [gibbsMap_apply]
    change (∑ b1 : Bool, ∑ b2 : Bool,
      localGibbsState (fun _ : Fin 4 ↦ Bool) 1 (zetaTransform K E v a)
        ((boolPairEquiv hij ha).symm (b1, b2)) *
        diamondIsingPotential a ((boolPairEquiv hij ha).symm (b1, b2))) = _
    simp_rw [hg, hpot]
    have hden : μ_i * (16 * μ_j + 1) + (μ_j + 16) ≠ 0 := by positivity
    simp only [Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
    field_simp [hden]
    ring
  have he01 := hedge_energy (by decide : (0 : Fin 4) ≠ 1) rfl (by positivity) hw_pos
    (h01 ⟨{0, 1}, by decide⟩ rfl)
  have he12 := hedge_energy (by decide : (1 : Fin 4) ≠ 2) rfl hz_pos (by positivity)
    (h12 ⟨{1, 2}, by decide⟩ rfl)
  have he02 := hedge_energy (by decide : (0 : Fin 4) ≠ 2) rfl (by positivity) (by positivity)
    (h02 ⟨{0, 2}, by decide⟩ rfl)
  have he03 := hedge_energy (by decide : (0 : Fin 4) ≠ 3) rfl (by positivity) hw_pos
    (h03 ⟨{0, 3}, by decide⟩ rfl)
  have he23 := hedge_energy (by decide : (2 : Fin 4) ≠ 3) rfl (by positivity) hz_pos
    (h23 ⟨{2, 3}, by decide⟩ rfl)
  have hv0 :
      (∑ st : RegionState E (⟨{0}, by decide⟩ : K).1,
        gibbsMap K E 1 (zetaTransform K E v) ⟨{0}, by decide⟩ st *
          diamondIsingPotential ⟨{0}, by decide⟩ st) =
      -Real.log (11 / 10) *
        (((11 / 10) * u ^ 2 * m20) / ((11 / 10) * u ^ 2 * m20 + 1)) := by
    let a0 : K := ⟨{0}, by decide⟩
    have ha0 : a0.1 = {0} := rfl
    have hg0 := diamond_ising_sing_gibbs ha0 (h0 a0 ha0)
    change (∑ st : RegionState E a0.1,
      gibbsMap K E 1 (zetaTransform K E v) a0 st * diamondIsingPotential a0 st) = _
    rw [Fintype.sum_equiv (boolSingEquiv ha0) _
      (fun b1 ↦ gibbsMap K E 1 (zetaTransform K E v) a0 ((boolSingEquiv ha0).symm b1) *
        diamondIsingPotential a0 ((boolSingEquiv ha0).symm b1))
      (fun st ↦ congrArg (fun q ↦ gibbsMap K E 1 (zetaTransform K E v) a0 q *
        diamondIsingPotential a0 q) ((boolSingEquiv ha0).left_inv st).symm)]
    have hp0 : ∀ b1 : Bool,
        diamondIsingPotential a0 ((boolSingEquiv ha0).symm b1) =
          if b1 then -Real.log (11 / 10) else 0 := fun b1 ↦ by
      dsimp only [diamondIsingPotential]
      rw [ite_eq_right (show ({0} : Finset (Fin 4)).card ≠ 2 by decide), ite_eq_left rfl]
      cases b1 <;> rfl
    simp only [gibbsMap_apply]
    change (∑ b1 : Bool,
      localGibbsState (fun _ : Fin 4 ↦ Bool) 1 (zetaTransform K E v a0)
        ((boolSingEquiv ha0).symm b1) *
        diamondIsingPotential a0 ((boolSingEquiv ha0).symm b1)) = _
    dsimp only [K, E, v]
    simp_rw [hg0, hp0]
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]; ring
  have hv_zero : ∀ {i : Fin 4} (hi : i ≠ 0) (ha : ({i} : Finset (Fin 4)) ∈ K),
      (∑ st : RegionState E (⟨{i}, ha⟩ : K).1,
        gibbsMap K E 1 (zetaTransform K E v) ⟨{i}, ha⟩ st *
          diamondIsingPotential ⟨{i}, ha⟩ st) = 0 := by
    intro i hi ha
    refine Finset.sum_eq_zero fun st _ ↦ ?_
    have hp : diamondIsingPotential ⟨{i}, ha⟩ st = 0 := by
      dsimp only [diamondIsingPotential]
      rw [ite_eq_right (by rw [Finset.card_singleton]; decide),
        ite_eq_right (fun h ↦ hi (Finset.singleton_injective h))]
    rw [hp, mul_zero]
  have hemp :
      (∑ st : RegionState E (⟨∅, by decide⟩ : K).1,
        gibbsMap K E 1 (zetaTransform K E v) ⟨∅, by decide⟩ st *
          diamondIsingPotential ⟨∅, by decide⟩ st) = 0 :=
    Finset.sum_eq_zero fun st _ ↦ by
      have hp : diamondIsingPotential ⟨∅, by decide⟩ st = 0 := by
        dsimp only [diamondIsingPotential]
        rw [ite_eq_right (show (∅ : Finset (Fin 4)).card ≠ 2 by decide),
          ite_eq_right (show (∅ : Finset (Fin 4)) ≠ {0} by decide)]
      rw [hp, mul_zero]
  rw [he01, he12, he02, he03, he23, hv0,
    hv_zero (by decide : (1 : Fin 4) ≠ 0) (by decide),
    hv_zero (by decide : (2 : Fin 4) ≠ 0) (by decide),
    hv_zero (by decide : (3 : Fin 4) ≠ 0) (by decide), hemp,
    show 16 * (y * m02 * z + 1) / (16 * (y * m02 * z + 1) + y * m02 + z) =
      16 * (z * (y * m02) + 1) / (16 * (z * (y * m02) + 1) + z + y * m02) by ring]
  ring

private lemma cavF_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : cavF s ≤ cavF t := by
  dsimp only [cavF]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma cavFinv_mono {s t : ℝ} (hst : s ≤ t) (ht16 : t < 16) : cavFinv s ≤ cavFinv t := by
  dsimp only [cavFinv]; rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma cavU_interval_bounds {a b z : ℝ} (ha0 : 0 < a)
    (ha_z : 1 / 16 < a) (hb_z : b < 16) (hz : z ∈ Set.Icc a b) :
    let y_lo := cavF a
    let y_hi := cavF b
    let m20_lo := cavF (y_lo ^ 2)
    let m20_hi := cavF (y_hi ^ 2)
    y_lo ≤ cavF z ∧ cavF z ≤ y_hi ∧
    m20_lo ≤ cavF (cavF z ^ 2) ∧ cavF (cavF z ^ 2) ≤ m20_hi ∧
    cavFinv a / ((11 / 10) * m20_hi) ≤ cavU z ∧
    cavU z ≤ cavFinv b / ((11 / 10) * m20_lo) := by
  obtain ⟨hza, hzb⟩ := hz
  have hz_pos : 0 < z := lt_of_lt_of_le ha0 hza
  have hy_lo : cavF a ≤ cavF z := cavF_mono ha0.le hza
  have hy_hi : cavF z ≤ cavF b := cavF_mono hz_pos.le hzb
  have hm_lo : cavF (cavF a ^ 2) ≤ cavF (cavF z ^ 2) :=
    cavF_mono (by positivity) (by nlinarith only [cavF_pos ha0, hy_lo])
  have hm_hi : cavF (cavF z ^ 2) ≤ cavF (cavF b ^ 2) :=
    cavF_mono (by positivity) (by nlinarith only [cavF_pos hz_pos, hy_hi])
  have hfi_lo : cavFinv a ≤ cavFinv z := cavFinv_mono hza (lt_of_le_of_lt hzb hb_z)
  have hfi_hi : cavFinv z ≤ cavFinv b := cavFinv_mono hzb hb_z
  have hfi_pos_z : 0 < cavFinv z :=
    cavFinv_pos_lt (lt_of_lt_of_le ha_z hza) (lt_of_le_of_lt hzb hb_z)
  have hfi_pos_b : 0 < cavFinv b := cavFinv_pos_lt (lt_of_lt_of_le ha_z (hza.trans hzb)) hb_z
  exact ⟨hy_lo, hy_hi, hm_lo, hm_hi,
    div_le_div₀ hfi_pos_z.le hfi_lo
      (mul_pos (by norm_num) (cavF_pos (sq_pos_of_pos (cavF_pos hz_pos))))
      (by linarith only [hm_hi]),
    div_le_div₀ hfi_pos_b.le hfi_hi
      (mul_pos (by norm_num) (cavF_pos (sq_pos_of_pos (cavF_pos ha0))))
      (by linarith only [hm_lo])⟩

private lemma continuousOn_cavG_of_bounds {a b : ℝ} (ha0 : 0 < a)
    (ha_z : 1 / 16 < a) (hb_z : b < 16)
    (h_ulo : 1 / 16 < cavFinv a / ((11 / 10) * cavF (cavF b ^ 2)))
    (h_uhi : cavFinv b / ((11 / 10) * cavF (cavF a ^ 2)) < 16) :
    ContinuousOn cavG (Set.Icc a b) := by
  have hu_bnd : ∀ z ∈ Set.Icc a b, 1 / 16 < cavU z ∧ cavU z < 16 := fun z hz ↦ by
    obtain ⟨_, _, _, _, hu1, hu2⟩ := cavU_interval_bounds ha0 ha_z hb_z hz
    exact ⟨lt_of_lt_of_le h_ulo hu1, lt_of_le_of_lt hu2 h_uhi⟩
  have hcont_f : ContinuousOn cavF (Set.Ioi 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
      have : 0 < t := ht; linarith
  have hcont_finv : ContinuousOn cavFinv (Set.Ioo (1 / 16) 16) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ by
      have : t < 16 := ht.2; linarith
  have hcont_y : ContinuousOn cavF (Set.Icc a b) :=
    hcont_f.mono fun z hz ↦ lt_of_lt_of_le ha0 hz.1
  have hcont_m20 : ContinuousOn (fun z ↦ cavF (cavF z ^ 2)) (Set.Icc a b) :=
    hcont_f.comp (hcont_y.pow 2) fun z hz ↦ by
      have : 0 < cavF z := cavF_pos (lt_of_lt_of_le ha0 hz.1)
      change 0 < cavF z ^ 2; positivity
  have hcont_u : ContinuousOn cavU (Set.Icc a b) :=
    (hcont_finv.mono fun z (hz : z ∈ Set.Icc a b) ↦
      ⟨lt_of_lt_of_le ha_z hz.1, lt_of_le_of_lt hz.2 hb_z⟩).div
      (continuousOn_const.mul hcont_m20) fun z hz ↦
        (mul_pos (by norm_num) (cavF_pos (sq_pos_of_pos (cavF_pos (lt_of_lt_of_le ha0 hz.1))))).ne'
  have hcont_w : ContinuousOn cavW (Set.Icc a b) :=
    hcont_finv.comp hcont_u fun z hz ↦ hu_bnd z hz
  have hcont_m02 : ContinuousOn (fun z ↦ cavF ((11 / 10) * cavU z ^ 2)) (Set.Icc a b) :=
    hcont_f.comp (continuousOn_const.mul (hcont_u.pow 2)) fun z hz ↦ by
      have : 0 < cavU z := by linarith [(hu_bnd z hz).1]
      change 0 < (11 / 10) * cavU z ^ 2; positivity
  have hcont_rhs : ContinuousOn (fun z ↦ cavF (cavF z * cavF ((11 / 10) * cavU z ^ 2)))
      (Set.Icc a b) :=
    hcont_f.comp (hcont_y.mul hcont_m02) fun z hz ↦ by
      have hy_p : 0 < cavF z := cavF_pos (lt_of_lt_of_le ha0 hz.1)
      have hu_p : 0 < cavU z := by linarith [(hu_bnd z hz).1]
      have hm_p : 0 < cavF ((11 / 10) * cavU z ^ 2) := cavF_pos (by positivity)
      change 0 < cavF z * cavF ((11 / 10) * cavU z ^ 2); positivity
  exact hcont_w.sub hcont_rhs

private lemma exists_root_cavG_of_opp_signs {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    (ha_z : 1 / 16 < a) (hb_z : b < 16)
    (h_ulo : 1 / 16 < cavFinv a / ((11 / 10) * cavF (cavF b ^ 2)))
    (h_uhi : cavFinv b / ((11 / 10) * cavF (cavF a ^ 2)) < 16)
    (h_signs : (cavG a ≤ 0 ∧ 0 ≤ cavG b) ∨ (cavG b ≤ 0 ∧ 0 ≤ cavG a)) :
    ∃ z ∈ Set.Icc a b,
      (1 / 16 < z ∧ z < 16) ∧ (1 / 16 < cavU z ∧ cavU z < 16) ∧ cavG z = 0 := by
  have hcont := continuousOn_cavG_of_bounds ha0 ha_z hb_z h_ulo h_uhi
  obtain ⟨z, hz_mem, hz_root⟩ : ∃ z ∈ Set.Icc a b, cavG z = 0 := by
    rcases h_signs with ⟨haG, hbG⟩ | ⟨hbG, haG⟩
    · exact intermediate_value_Icc hab hcont ⟨haG, hbG⟩
    · exact intermediate_value_Icc' hab hcont ⟨hbG, haG⟩
  obtain ⟨_, _, _, _, hu1, hu2⟩ := cavU_interval_bounds ha0 ha_z hb_z hz_mem
  exact ⟨z, hz_mem, ⟨lt_of_lt_of_le ha_z hz_mem.1, lt_of_le_of_lt hz_mem.2 hb_z⟩,
    ⟨lt_of_lt_of_le h_ulo hu1, lt_of_le_of_lt hu2 h_uhi⟩, hz_root⟩

private lemma energy_box_bounds {a b z : ℝ} (ha0 : 0 < a) (hab : a ≤ b)
    (ha_z : 1 / 16 < a) (hb_z : b < 16)
    (h_ulo : 1 / 16 < cavFinv a / ((11 / 10) * cavF (cavF b ^ 2)))
    (h_uhi : cavFinv b / ((11 / 10) * cavF (cavF a ^ 2)) < 16)
    (hz : z ∈ Set.Icc a b) :
    let y_lo := cavF a
    let y_hi := cavF b
    let m20_lo := cavF (y_lo ^ 2)
    let m20_hi := cavF (y_hi ^ 2)
    let u_lo := cavFinv a / ((11 / 10) * m20_hi)
    let u_hi := cavFinv b / ((11 / 10) * m20_lo)
    let w_lo := cavFinv u_lo
    let w_hi := cavFinv u_hi
    let m02_lo := cavF ((11 / 10) * u_lo ^ 2)
    let m02_hi := cavF ((11 / 10) * u_hi ^ 2)
    let p0 := ((11 / 10) * cavU z ^ 2 * cavF (cavF z ^ 2)) /
      ((11 / 10) * cavU z ^ 2 * cavF (cavF z ^ 2) + 1)
    let esame := fun μ ν : ℝ ↦ 16 * (μ * ν + 1) / (16 * (μ * ν + 1) + μ + ν)
    let S := 2 * esame ((11 / 10) * cavU z * cavF (cavF z ^ 2)) (cavW z) +
      2 * esame z (cavF z * cavF ((11 / 10) * cavU z ^ 2)) +
      esame ((11 / 10) * cavU z ^ 2) (cavF z ^ 2)
    let esame_lo := fun μ_lo μ_hi ν_lo ν_hi : ℝ ↦
      16 * (μ_lo * ν_lo + 1) / (16 * (μ_hi * ν_hi + 1) + μ_hi + ν_hi)
    let esame_hi := fun μ_lo μ_hi ν_lo ν_hi : ℝ ↦
      16 * (μ_hi * ν_hi + 1) / (16 * (μ_lo * ν_lo + 1) + μ_lo + ν_lo)
    ((11 / 10) * u_lo ^ 2 * m20_lo) / ((11 / 10) * u_hi ^ 2 * m20_hi + 1) ≤ p0 ∧
    p0 ≤ ((11 / 10) * u_hi ^ 2 * m20_hi) / ((11 / 10) * u_lo ^ 2 * m20_lo + 1) ∧
    (2 * esame_lo ((11 / 10) * u_lo * m20_lo) ((11 / 10) * u_hi * m20_hi) w_lo w_hi +
      2 * esame_lo a b (y_lo * m02_lo) (y_hi * m02_hi) +
      esame_lo ((11 / 10) * u_lo ^ 2) ((11 / 10) * u_hi ^ 2) (y_lo ^ 2) (y_hi ^ 2)) ≤ S ∧
    S ≤ (2 * esame_hi ((11 / 10) * u_lo * m20_lo) ((11 / 10) * u_hi * m20_hi) w_lo w_hi +
      2 * esame_hi a b (y_lo * m02_lo) (y_hi * m02_hi) +
      esame_hi ((11 / 10) * u_lo ^ 2) ((11 / 10) * u_hi ^ 2) (y_lo ^ 2) (y_hi ^ 2)) := by
  have hza := hz.1
  have hzb := hz.2
  have hz_pos : 0 < z := lt_of_lt_of_le ha0 hza
  obtain ⟨hy_lo, hy_hi, hm20_lo, hm20_hi, hu_lo, hu_hi⟩ :=
    cavU_interval_bounds ha0 ha_z hb_z hz
  let u_lo_val := cavFinv a / ((11 / 10) * cavF (cavF b ^ 2))
  let u_hi_val := cavFinv b / ((11 / 10) * cavF (cavF a ^ 2))
  change u_lo_val ≤ cavU z at hu_lo
  change cavU z ≤ u_hi_val at hu_hi
  have hy_pos_a : 0 < cavF a := cavF_pos ha0
  have hy_pos_z : 0 < cavF z := cavF_pos hz_pos
  have hm20_lo_pos : 0 < cavF (cavF a ^ 2) := cavF_pos (by positivity)
  have hm20_pos : 0 < cavF (cavF z ^ 2) := cavF_pos (by positivity)
  have hu_lo_pos : 0 < u_lo_val :=
    div_pos (cavFinv_pos_lt ha_z (lt_of_le_of_lt hab hb_z))
      (mul_pos (by norm_num) (cavF_pos (sq_pos_of_pos (cavF_pos (lt_of_lt_of_le ha0 hab)))))
  have hu_pos : 0 < cavU z := lt_of_lt_of_le hu_lo_pos hu_lo
  have hw_lo : cavFinv u_lo_val ≤ cavW z := cavFinv_mono hu_lo (lt_of_le_of_lt hu_hi h_uhi)
  have hw_hi : cavW z ≤ cavFinv u_hi_val := cavFinv_mono hu_hi h_uhi
  have hw_lo_pos : 0 < cavFinv u_lo_val :=
    cavFinv_pos_lt h_ulo (lt_of_le_of_lt (hu_lo.trans hu_hi) h_uhi)
  have hu2_lo : u_lo_val ^ 2 ≤ cavU z ^ 2 := by nlinarith only [hu_lo_pos, hu_lo]
  have hu2_hi : cavU z ^ 2 ≤ u_hi_val ^ 2 := by nlinarith only [hu_pos, hu_hi]
  have hy2_lo : cavF a ^ 2 ≤ cavF z ^ 2 := by nlinarith only [hy_pos_a, hy_lo]
  have hy2_hi : cavF z ^ 2 ≤ cavF b ^ 2 := by nlinarith only [hy_pos_z, hy_hi]
  have hm02_lo : cavF ((11 / 10) * u_lo_val ^ 2) ≤ cavF ((11 / 10) * cavU z ^ 2) :=
    cavF_mono (by positivity) (by linarith only [hu2_lo])
  have hm02_hi : cavF ((11 / 10) * cavU z ^ 2) ≤ cavF ((11 / 10) * u_hi_val ^ 2) :=
    cavF_mono (by positivity) (by linarith only [hu2_hi])
  have hm02_lo_pos : 0 < cavF ((11 / 10) * u_lo_val ^ 2) := cavF_pos (by positivity)
  have hm02_pos : 0 < cavF ((11 / 10) * cavU z ^ 2) := cavF_pos (by positivity)
  have hesame_box : ∀ {μ_lo μ μ_hi ν_lo ν ν_hi : ℝ},
      0 < μ_lo → μ_lo ≤ μ → μ ≤ μ_hi → 0 < ν_lo → ν_lo ≤ ν → ν ≤ ν_hi →
      16 * (μ_lo * ν_lo + 1) / (16 * (μ_hi * ν_hi + 1) + μ_hi + ν_hi) ≤
        16 * (μ * ν + 1) / (16 * (μ * ν + 1) + μ + ν) ∧
      16 * (μ * ν + 1) / (16 * (μ * ν + 1) + μ + ν) ≤
        16 * (μ_hi * ν_hi + 1) / (16 * (μ_lo * ν_lo + 1) + μ_lo + ν_lo) := by
    intro μ_lo μ μ_hi ν_lo ν ν_hi hμ_pos hμ1 hμ2 hν_pos hν1 hν2
    have hμ_p := lt_of_lt_of_le hμ_pos hμ1
    have hν_p := lt_of_lt_of_le hν_pos hν1
    have hμ_hi := lt_of_lt_of_le hμ_p hμ2
    have hν_hi := lt_of_lt_of_le hν_p hν2
    have h1 := mul_le_mul hμ1 hν1 hν_pos.le hμ_p.le
    have h2 := mul_le_mul hμ2 hν2 hν_p.le hμ_hi.le
    have hd_lo : 0 < 16 * (μ_lo * ν_lo + 1) + μ_lo + ν_lo := by positivity
    have hd_mid : 0 < 16 * (μ * ν + 1) + μ + ν := by positivity
    have hd_hi : 0 < 16 * (μ_hi * ν_hi + 1) + μ_hi + ν_hi := by positivity
    exact ⟨(div_le_div_iff₀ hd_hi hd_mid).mpr (by gcongr),
      (div_le_div_iff₀ hd_mid hd_lo).mpr (by gcongr)⟩
  have h11u2_lo : (11 / 10) * u_lo_val ^ 2 ≤ (11 / 10) * cavU z ^ 2 := by linarith only [hu2_lo]
  have h11u2_hi : (11 / 10) * cavU z ^ 2 ≤ (11 / 10) * u_hi_val ^ 2 := by linarith only [hu2_hi]
  have hnum1 := mul_le_mul h11u2_lo hm20_lo hm20_lo_pos.le (by positivity)
  have hnum2 := mul_le_mul h11u2_hi hm20_hi hm20_pos.le (by positivity)
  have hd_lo : 0 < (11 / 10) * u_lo_val ^ 2 * cavF (cavF a ^ 2) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hm20_lo_pos.le) zero_lt_one
  have hd_mid : 0 < (11 / 10) * cavU z ^ 2 * cavF (cavF z ^ 2) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) hm20_pos.le) zero_lt_one
  have hd_hi : 0 < (11 / 10) * u_hi_val ^ 2 * cavF (cavF b ^ 2) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (hm20_pos.le.trans hm20_hi)) zero_lt_one
  have hp0_lo := (div_le_div_of_nonneg_right hnum1 hd_hi.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) hm20_pos.le) hd_mid
      (by linarith only [hnum2]))
  have hp0_hi := (div_le_div_of_nonneg_right hnum2 hd_mid.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (hm20_pos.le.trans hm20_hi))
      hd_lo (by linarith only [hnum1]))
  have h11u_lo : (11 / 10) * u_lo_val ≤ (11 / 10) * cavU z := by linarith only [hu_lo]
  have h11u_hi : (11 / 10) * cavU z ≤ (11 / 10) * u_hi_val := by linarith only [hu_hi]
  have hb01 := hesame_box (mul_pos (mul_pos (by norm_num) hu_lo_pos) hm20_lo_pos)
    (mul_le_mul h11u_lo hm20_lo hm20_lo_pos.le (mul_nonneg (by norm_num) hu_pos.le))
    (mul_le_mul h11u_hi hm20_hi hm20_pos.le (mul_nonneg (by norm_num) (hu_pos.le.trans hu_hi)))
    hw_lo_pos hw_lo hw_hi
  have hb12 := hesame_box ha0 hza hzb (mul_pos hy_pos_a hm02_lo_pos)
    (mul_le_mul hy_lo hm02_lo hm02_lo_pos.le hy_pos_z.le)
    (mul_le_mul hy_hi hm02_hi hm02_pos.le (le_trans hy_pos_z.le hy_hi))
  have hb02 := hesame_box (mul_pos (by norm_num) (sq_pos_of_pos hu_lo_pos)) h11u2_lo h11u2_hi
    (sq_pos_of_pos hy_pos_a) hy2_lo hy2_hi
  exact ⟨hp0_lo, hp0_hi,
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb01.1 (by norm_num))
      (mul_le_mul_of_nonneg_left hb12.1 (by norm_num))) hb02.1,
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left hb01.2 (by norm_num))
      (mul_le_mul_of_nonneg_left hb12.2 (by norm_num))) hb02.2⟩

private noncomputable def p0Term (z : ℝ) : ℝ :=
  ((11 / 10) * cavU z ^ 2 * cavF (cavF z ^ 2)) / ((11 / 10) * cavU z ^ 2 * cavF (cavF z ^ 2) + 1)

private noncomputable def esameTerm (μ ν : ℝ) : ℝ :=
  16 * (μ * ν + 1) / (16 * (μ * ν + 1) + μ + ν)

private noncomputable def sTerm (z : ℝ) : ℝ :=
  2 * esameTerm ((11 / 10) * cavU z * cavF (cavF z ^ 2)) (cavW z) +
    2 * esameTerm z (cavF z * cavF ((11 / 10) * cavU z ^ 2)) +
    esameTerm ((11 / 10) * cavU z ^ 2) (cavF z ^ 2)

/-- Multi-equilibrium theorem for the Ising model on the two-loop diamond graph
(`K = diamondGraphHypergraph`, `E = fun _ ↦ Bool`, `h = diamondIsingPotential`):
at unit inverse temperature `\beta = 1`, `[h] \cap \mathrm{Fix}^1` contains at least three
distinct consistent conservative potentials `v_1, v_2, v_3`, whose Gibbs beliefs
`p_1, p_2, p_3 \in \Gamma_0` are three pairwise distinct critical points of the Bethe–Kikuchi
variational free energy `\check{\mathcal{F}}^1(\cdot, \zeta h)` and whose Bethe–Kikuchi mean
energies satisfy `U_3 < U_1 < U_2` in `\bar{\mathcal{U}}_h(1)`
(`3 \le \mathrm{encard}(\bar{\mathcal{U}}_h(1))`). -/
theorem two_loop_ising_three_equilibria :
    let K := diamondGraphHypergraph
    let E : Fin 4 → Type := fun _ ↦ Bool
    let h := diamondIsingPotential
    ∃ v₁ v₂ v₃ : C0 K E,
      v₁ ∈ homologyClass K E h ∩ consistentManifoldOne K E ∧
      v₂ ∈ homologyClass K E h ∩ consistentManifoldOne K E ∧
      v₃ ∈ homologyClass K E h ∩ consistentManifoldOne K E ∧
      IsCriticalVarFreeEnergy K E 1 h (gibbsMap K E 1 (zetaTransform K E v₁)) ∧
      IsCriticalVarFreeEnergy K E 1 h (gibbsMap K E 1 (zetaTransform K E v₂)) ∧
      IsCriticalVarFreeEnergy K E 1 h (gibbsMap K E 1 (zetaTransform K E v₃)) ∧
      gibbsMap K E 1 (zetaTransform K E v₃) ≠ gibbsMap K E 1 (zetaTransform K E v₁) ∧
      gibbsMap K E 1 (zetaTransform K E v₁) ≠ gibbsMap K E 1 (zetaTransform K E v₂) ∧
      gibbsMap K E 1 (zetaTransform K E v₃) ≠ gibbsMap K E 1 (zetaTransform K E v₂) ∧
      pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₃)) h <
        pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₁)) h ∧
      pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₁)) h <
        pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₂)) h ∧
      (3 : ℕ∞) ≤ (energySpectrum K E h 1).encard := by
  let K := diamondGraphHypergraph
  let E : Fin 4 → Type := fun _ ↦ Bool
  let h := diamondIsingPotential
  have h1_ulo : 1 / 16 < cavFinv (74 / 1000) / ((11 / 10) * cavF (cavF (75 / 1000) ^ 2)) := by
    dsimp only [cavFinv, cavF]; norm_num
  have h1_uhi : cavFinv (75 / 1000) / ((11 / 10) * cavF (cavF (74 / 1000) ^ 2)) < 16 := by
    dsimp only [cavFinv, cavF]; norm_num
  obtain ⟨z₁, hz₁_mem, ⟨hz₁_l, hz₁_u⟩, ⟨hu₁_l, hu₁_u⟩, hG₁⟩ :=
    exists_root_cavG_of_opp_signs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h1_ulo h1_uhi (Or.inl ⟨by dsimp only [cavG, cavW, cavU, cavFinv, cavF]; norm_num,
        by dsimp only [cavG, cavW, cavU, cavFinv, cavF]; norm_num⟩)
  have h2_ulo : 1 / 16 < cavFinv (945 / 1000) / ((11 / 10) * cavF (cavF (946 / 1000) ^ 2)) := by
    dsimp only [cavFinv, cavF]; norm_num
  have h2_uhi : cavFinv (946 / 1000) / ((11 / 10) * cavF (cavF (945 / 1000) ^ 2)) < 16 := by
    dsimp only [cavFinv, cavF]; norm_num
  obtain ⟨z₂, hz₂_mem, ⟨hz₂_l, hz₂_u⟩, ⟨hu₂_l, hu₂_u⟩, hG₂⟩ :=
    exists_root_cavG_of_opp_signs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h2_ulo h2_uhi (Or.inr ⟨by dsimp only [cavG, cavW, cavU, cavFinv, cavF]; norm_num,
        by dsimp only [cavG, cavW, cavU, cavFinv, cavF]; norm_num⟩)
  have h3_ulo :
      1 / 16 < cavFinv (13827 / 1000) / ((11 / 10) * cavF (cavF (13828 / 1000) ^ 2)) := by
    dsimp only [cavFinv, cavF]; norm_num
  have h3_uhi :
      cavFinv (13828 / 1000) / ((11 / 10) * cavF (cavF (13827 / 1000) ^ 2)) < 16 := by
    dsimp only [cavFinv, cavF]; norm_num
  obtain ⟨z₃, hz₃_mem, ⟨hz₃_l, hz₃_u⟩, ⟨hu₃_l, hu₃_u⟩, hG₃⟩ :=
    exists_root_cavG_of_opp_signs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      h3_ulo h3_uhi (Or.inl ⟨by dsimp only [cavG, cavW, cavU, cavFinv, cavF]; norm_num,
        by dsimp only [cavG, cavW, cavU, cavFinv, cavF]; norm_num⟩)
  obtain ⟨hv₁_mem, hU₁_eq⟩ := diamond_consistent_and_energy hz₁_l hz₁_u hu₁_l hu₁_u hG₁
  obtain ⟨hv₂_mem, hU₂_eq⟩ := diamond_consistent_and_energy hz₂_l hz₂_u hu₂_l hu₂_u hG₂
  obtain ⟨hv₃_mem, hU₃_eq⟩ := diamond_consistent_and_energy hz₃_l hz₃_u hu₃_l hu₃_u hG₃
  change pairing0 K E _ h = -Real.log (11 / 10) * p0Term z₁ - Real.log 16 * sTerm z₁ at hU₁_eq
  change pairing0 K E _ h = -Real.log (11 / 10) * p0Term z₂ - Real.log 16 * sTerm z₂ at hU₂_eq
  change pairing0 K E _ h = -Real.log (11 / 10) * p0Term z₃ - Real.log 16 * sTerm z₃ at hU₃_eq
  let v₁ := h + boundary K E (diamondCavityFlux z₁)
  let v₂ := h + boundary K E (diamondCavityFlux z₂)
  let v₃ := h + boundary K E (diamondCavityFlux z₃)
  have hcrit₁ := thm1_forward K E one_pos h hv₁_mem
  have hcrit₂ := thm1_forward K E one_pos h hv₂_mem
  have hcrit₃ := thm1_forward K E one_pos h hv₃_mem
  have hlog_b0_lo : (1 / 11 : ℝ) ≤ Real.log (11 / 10) := by
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10 / 11)
    rw [show (10 / 11 : ℝ) = (11 / 10)⁻¹ by norm_num, Real.log_inv] at h1
    linarith
  have hlog_b0_hi : Real.log (11 / 10) ≤ 1 / 10 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11 / 10)]
  have hlog_16_eq : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have hlog_16_lo : (27725887 / 10000000 : ℝ) < Real.log 16 := by
    rw [hlog_16_eq]; linarith [Real.log_two_gt_d9]
  have hlog_16_hi : Real.log 16 < (27725888 / 10000000 : ℝ) := by
    rw [hlog_16_eq]; linarith [Real.log_two_lt_d9]
  have hb₁ := energy_box_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1_ulo h1_uhi hz₁_mem
  have hb₂ := energy_box_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h2_ulo h2_uhi hz₂_mem
  have hb₃ := energy_box_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h3_ulo h3_uhi hz₃_mem
  change _ ≤ p0Term z₁ ∧ p0Term z₁ ≤ _ ∧ _ ≤ sTerm z₁ ∧ sTerm z₁ ≤ _ at hb₁
  change _ ≤ p0Term z₂ ∧ p0Term z₂ ≤ _ ∧ _ ≤ sTerm z₂ ∧ sTerm z₂ ≤ _ at hb₂
  change _ ≤ p0Term z₃ ∧ p0Term z₃ ≤ _ ∧ _ ≤ sTerm z₃ ∧ sTerm z₃ ≤ _ at hb₃
  have hp3_lo : (997 / 1000 : ℝ) ≤ p0Term z₃ :=
    le_trans (by dsimp only [cavF, cavFinv]; norm_num) hb₃.1
  have hS3_lo : (4972 / 1000 : ℝ) ≤ sTerm z₃ :=
    le_trans (by dsimp only [cavF, cavFinv]; norm_num) hb₃.2.2.1
  have hp1_hi : p0Term z₁ ≤ (2 / 1000 : ℝ) :=
    le_trans hb₁.2.1 (by dsimp only [cavF, cavFinv]; norm_num)
  have hS1_hi : sTerm z₁ ≤ (4978 / 1000 : ℝ) :=
    le_trans hb₁.2.2.2 (by dsimp only [cavF, cavFinv]; norm_num)
  have hp1_lo : (0 : ℝ) ≤ p0Term z₁ :=
    le_trans (by dsimp only [cavF, cavFinv]; norm_num) hb₁.1
  have hS1_lo : (4974 / 1000 : ℝ) ≤ sTerm z₁ :=
    le_trans (by dsimp only [cavF, cavFinv]; norm_num) hb₁.2.2.1
  have hp2_hi : p0Term z₂ ≤ (469 / 1000 : ℝ) :=
    le_trans hb₂.2.1 (by dsimp only [cavF, cavFinv]; norm_num)
  have hS2_hi : sTerm z₂ ≤ (4723 / 1000 : ℝ) :=
    le_trans hb₂.2.2.2 (by dsimp only [cavF, cavFinv]; norm_num)
  have hlt31 : pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₃)) h <
      pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₁)) h := by
    rw [hU₃_eq, hU₁_eq]
    nlinarith only [hlog_b0_lo, hlog_16_lo, hp3_lo, hS3_lo, hlog_b0_hi, hlog_16_hi, hp1_hi, hS1_hi]
  have hlt12 : pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₁)) h <
      pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₂)) h := by
    rw [hU₁_eq, hU₂_eq]
    nlinarith only [hlog_b0_lo, hlog_16_lo, hp1_lo, hS1_lo, hlog_b0_hi, hlog_16_hi, hp2_hi, hS2_hi]
  have hp31_ne : gibbsMap K E 1 (zetaTransform K E v₃) ≠
      gibbsMap K E 1 (zetaTransform K E v₁) := fun eq ↦ by
    rw [eq] at hlt31; exact lt_irrefl _ hlt31
  have hp12_ne : gibbsMap K E 1 (zetaTransform K E v₁) ≠
      gibbsMap K E 1 (zetaTransform K E v₂) := fun eq ↦ by
    rw [eq] at hlt12; exact lt_irrefl _ hlt12
  have hp32_ne : gibbsMap K E 1 (zetaTransform K E v₃) ≠
      gibbsMap K E 1 (zetaTransform K E v₂) := fun eq ↦ by
    rw [eq] at hlt31; linarith
  have hspec1 : pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₁)) h ∈ energySpectrum K E h 1 :=
    (mem_energySpectrum_iff K E h 1 _).mpr ⟨v₁, hv₁_mem, rfl⟩
  have hspec2 : pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₂)) h ∈ energySpectrum K E h 1 :=
    (mem_energySpectrum_iff K E h 1 _).mpr ⟨v₂, hv₂_mem, rfl⟩
  have hspec3 : pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₃)) h ∈ energySpectrum K E h 1 :=
    (mem_energySpectrum_iff K E h 1 _).mpr ⟨v₃, hv₃_mem, rfl⟩
  have hsub3 : { pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₃)) h,
      pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₁)) h,
      pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₂)) h } ⊆ energySpectrum K E h 1 := by
    rintro U (rfl | rfl | rfl)
    · exact hspec3
    · exact hspec1
    · exact hspec2
  have hcard3 : ({ pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₃)) h,
      pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₁)) h,
      pairing0 K E (gibbsMap K E 1 (zetaTransform K E v₂)) h } : Set ℝ).encard = 3 := by
    rw [Set.encard_insert_of_notMem (by
      rintro (h | h)
      · linarith
      · rw [Set.mem_singleton_iff] at h; linarith), Set.encard_pair hlt12.ne]
    norm_num
  exact ⟨v₁, v₂, v₃, hv₁_mem, hv₂_mem, hv₃_mem, hcrit₁, hcrit₂, hcrit₃,
    hp31_ne, hp12_ne, hp32_ne, hlt31, hlt12, hcard3 ▸ Set.encard_le_encard hsub3⟩

end TwoLoopIsingMultiEquilibrium
end Papers.arxiv_2207_00841
