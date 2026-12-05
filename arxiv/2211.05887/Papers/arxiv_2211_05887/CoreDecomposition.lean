module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Slodkowski, "Compact pseudoconcave
   sets", arXiv:2211.05887, https://arxiv.org/abs/2211.05887v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05887.Pseudoconcave
public import Papers.arxiv_2211_05887.FiberConclusion

/-!
# Theorem 2.1(b), Pseudoconcave Core Decomposition, and Corollary 2.2 (`arXiv:2211.05887`)

Formalizes Theorem 2.1(b), the decomposition of the `C^k`-core into pairwise disjoint compact
pseudoconcave Liouville fibers, pseudoconcavity of the `C^k`-core of a compact set, and Corollary
2.2 (Shcherbina's characterization of compact sets admitting a `C^k` strictly plurisubharmonic
function) from Zbigniew Slodkowski, *On compact pseudoconcave sets* (`arXiv:2211.05887v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2211_05887.thm_2_1_b`: every non-singleton plurisubharmonic fiber of a compact
  set `K` is a compact `C^k`-Liouville set, is pseudoconcave, and coincides with its own
  `C^k`-core (Theorem 2.1(b)).
* `Papers.arxiv_2211_05887.mem_pshCore_iff_nontrivial_pshFiber`: `p ∈ pshCore I k K` if and only
  if `p ∈ K` and `pshFiber I k K p` is nontrivial.
* `Papers.arxiv_2211_05887.pshCore_eq_biUnion_pshFiber`,
  `Papers.arxiv_2211_05887.pshFiber_pairwiseDisjoint`,
  `Papers.arxiv_2211_05887.pshCore_fiber_decomposition`: decomposition of `pshCore I k K` into
  pairwise disjoint compact pseudoconcave `C^k`-Liouville fibers.
* `Papers.arxiv_2211_05887.pshCore_isPseudoconcaveSet`: the `C^k`-core `pshCore I k K` of any
  compact subset `K ⊆ M` is pseudoconcave.
* `Papers.arxiv_2211_05887.exists_isSmoothStrictlyPshOnSet_iff_not_exists_pseudoconcave`:
  Corollary 2.2 (Shcherbina's Main Theorem), showing that a compact subset `K ⊆ M` admits a `C^k`
  strictly plurisubharmonic function on a neighborhood if and only if `K` contains no nonempty
  compact pseudoconcave subset.
-/

public section

open Filter Metric Set Topology
open scoped ContDiff ENNReal Manifold

namespace Papers.arxiv_2211_05887

/-! ### Fiber helpers -/

section FiberHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For `p ∈ K`, the plurisubharmonic fiber `pshFiber I k K p` is nontrivial if and only if it is
not the singleton `{p}`. -/
theorem pshFiber_nontrivial_iff_ne_singleton {k : ℕ∞} {K : Set M} {p : M} (hp : p ∈ K) :
    (pshFiber I k K p).Nontrivial ↔ pshFiber I k K p ≠ {p} :=
  Set.nontrivial_iff_ne_singleton (mem_pshFiber_self I hp)

/-- Distinct plurisubharmonic fibers in the core decomposition of `K` are pairwise disjoint. -/
theorem pshFiber_pairwiseDisjoint (k : ℕ∞) (K : Set M) :
    (pshFiber I k K '' pshCore I k K).PairwiseDisjoint id := by
  rintro Y₁ ⟨p, _, rfl⟩ Y₂ ⟨q, _, rfl⟩ hne
  rcases pshFiber_eq_or_disjoint I p q with heq | hdisj
  · exact (hne heq).elim
  · exact hdisj

/-- For any compact `K ⊆ M`, the `C^k`-core `pshCore I k K` is compact. -/
theorem isCompact_pshCore [T2Space M] {k : ℕ∞} {K : Set M} (hK : IsCompact K) :
    IsCompact (pshCore I k K) :=
  hK.of_isClosed_subset (isClosed_pshCore I K hK.isClosed) (pshCore_subset I k K)

end FiberHelpers

/-! ### Theorem 2.1(b), core decomposition, and Corollary 2.2 -/

section CoreDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℂ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M] [T2Space M]

/-- **Theorem 2.1(b).** If `K ⊆ M` is compact, `p ∈ K`, and `Y := pshFiber I k K p` is not a
singleton (`Y.Nontrivial`), then `Y` is a `C^k`-Liouville set, `Y` is pseudoconcave, and
`pshCore I k Y = Y`. -/
theorem thm_2_1_b
    {k : ℕ∞} {K : Set M} (hK : IsCompact K) {p : M} (hp : p ∈ K)
    (hY : (pshFiber I k K p).Nontrivial) :
    IsLiouvilleSet I k (pshFiber I k K p) ∧
      IsPseudoconcaveSet I (pshFiber I k K p) ∧
      pshCore I k (pshFiber I k K p) = pshFiber I k K p := by
  let Y : Set M := pshFiber I k K p
  have hY_comp : IsCompact Y := isCompact_pshFiber I hK p
  have hY_closed : IsClosed Y := isClosed_pshFiber I hK.isClosed p
  have hY_liou : IsLiouvilleSet I k Y := by
    rw [isLiouvilleSet_iff]
    refine ⟨hY_closed, hY, fun u hu _hbdd x hxY y hyY ↦ ?_⟩
    obtain ⟨V, hV_open, hYV, hu_sm⟩ := (isSmoothPshOnSet_iff I).1 hu
    have hu_cont : ContinuousOn u Y := (hu_sm.continuousOn I).mono hYV
    obtain ⟨x_min, hx_min_mem, hx_min⟩ := hY_comp.exists_isMinOn hY.nonempty hu_cont
    obtain ⟨x_max, hx_max_mem, hx_max⟩ := hY_comp.exists_isMaxOn hY.nonempty hu_cont
    let m_min : ℝ := u x_min
    let m_max : ℝ := u x_max
    have hm_le : m_min ≤ m_max := hx_min hx_max_mem
    let V₀ : Set M := V ∩ u ⁻¹' Ioo (m_min - 1) (m_max + 1)
    have hV₀_open : IsOpen V₀ :=
      (hu_sm.continuousOn I).isOpen_inter_preimage hV_open isOpen_Ioo
    have hYV₀ : Y ⊆ V₀ := fun z hz ↦ by
      have hz_min : m_min ≤ u z := hx_min hz
      have hz_max : u z ≤ m_max := hx_max hz
      exact ⟨hYV hz, by linarith, by linarith⟩
    let D : ℝ := (m_max + 1) - (m_min - 1)
    have hD_pos : 0 < D := by dsimp only [D]; linarith
    let a : ℝ := 1 / (4 * D)
    have ha_pos : 0 < a := by positivity
    let v : M → ℝ := fun z ↦ 1 / 2 + a * (u z + -(m_min - 1))
    have hu_V₀ : IsSmoothPshOn I k u V₀ := hu_sm.mono I hV₀_open inter_subset_left
    have hv_sm : IsSmoothPshOn I k v V₀ :=
      (isSmoothPshOn_const I (1 / 2) hV₀_open).add I
        ((hu_V₀.add I (isSmoothPshOn_const I (-(m_min - 1)) hV₀_open)).const_mul I ha_pos.le)
    have hv_bd : ∀ z ∈ V₀, 1 / 2 < v z ∧ v z < 1 := fun z hz ↦ by
      have hz_lo : 0 < u z + -(m_min - 1) := by linarith [hz.2.1]
      have hz_hi : u z + -(m_min - 1) < D := by dsimp only [D]; linarith [hz.2.2]
      have hmul_pos : 0 < a * (u z + -(m_min - 1)) := mul_pos ha_pos hz_lo
      have haD : a * D = 1 / 4 := by dsimp only [a]; field_simp [hD_pos.ne']
      have hmul_lt : a * (u z + -(m_min - 1)) < 1 / 4 := by
        calc a * (u z + -(m_min - 1)) < a * D := mul_lt_mul_of_pos_left hz_hi ha_pos
          _ = 1 / 4 := haD
      dsimp only [v]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨Δ, _, χstar, W_nbd, _, hΔ_pos, hW_open, hKW, _, _, _, _, _, hχ_W, _, hχ_Y⟩ :=
      thm_2_1_conclusion I hK hp hV₀_open hYV₀ hv_sm hv_bd
    have hχ_set : IsSmoothPshOnSet I k K χstar :=
      (isSmoothPshOnSet_iff I).2 ⟨W_nbd, hW_open, hKW, hχ_W⟩
    have hχ_eq : χstar x = χstar y :=
      (((mem_pshFiber_iff I).1 hxY).2 χstar hχ_set).trans
        (((mem_pshFiber_iff I).1 hyY).2 χstar hχ_set).symm
    rw [hχ_Y x hxY, hχ_Y y hyY] at hχ_eq
    have hv_eq : v x = v y := mul_left_cancel₀ (half_pos hΔ_pos).ne' hχ_eq
    dsimp only [v] at hv_eq
    exact add_right_cancel (mul_left_cancel₀ ha_pos.ne' (add_left_cancel hv_eq))
  exact ⟨hY_liou, hY_liou.isPseudoconcaveSet I, hY_liou.pshCore_eq I hY_comp⟩

/-- A point `p` belongs to the `C^k`-core `pshCore I k K` of a compact set `K ⊆ M` if and only
if `p ∈ K` and its plurisubharmonic fiber `pshFiber I k K p` is nontrivial. -/
theorem mem_pshCore_iff_nontrivial_pshFiber
    {k : ℕ∞} {K : Set M} (hK : IsCompact K) {p : M} :
    p ∈ pshCore I k K ↔ p ∈ K ∧ (pshFiber I k K p).Nontrivial := by
  constructor
  · intro hp_core
    have hpK : p ∈ K := pshCore_subset I k K hp_core
    refine ⟨hpK, (pshFiber_nontrivial_iff_ne_singleton I hpK).2 fun hsing ↦ ?_⟩
    exact thm_2_1_a I hK hpK hsing hp_core
  · rintro ⟨hpK, hY⟩
    have hliou := (thm_2_1_b I hK hpK hY).1
    exact hliou.subset_pshCore I hK (pshFiber_subset I k K p) (mem_pshFiber_self I hpK)

/-- The `C^k`-core of a compact set `K ⊆ M` is the union of the plurisubharmonic fibers of its
points. -/
theorem pshCore_eq_biUnion_pshFiber {k : ℕ∞} {K : Set M} (hK : IsCompact K) :
    pshCore I k K = ⋃ p ∈ pshCore I k K, pshFiber I k K p := by
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · intro hx
    exact ⟨x, hx, mem_pshFiber_self I (pshCore_subset I k K hx)⟩
  · rintro ⟨p, hp_core, hxp⟩
    obtain ⟨hpK, hY⟩ := (mem_pshCore_iff_nontrivial_pshFiber I hK).1 hp_core
    exact (thm_2_1_b I hK hpK hY).1.subset_pshCore I hK (pshFiber_subset I k K p) hxp

/-- Decomposition of `pshCore I k K` for compact `K`: the core is the pairwise disjoint union of
the fibers `pshFiber I k K p` (`p ∈ pshCore I k K`), each of which is compact, nontrivial,
`C^k`-Liouville, pseudoconcave, and equal to its own `C^k`-core. -/
theorem pshCore_fiber_decomposition {k : ℕ∞} {K : Set M} (hK : IsCompact K) :
    pshCore I k K = ⋃₀ (pshFiber I k K '' pshCore I k K) ∧
      (pshFiber I k K '' pshCore I k K).PairwiseDisjoint id ∧
      ∀ Y ∈ pshFiber I k K '' pshCore I k K,
        IsCompact Y ∧ Y.Nontrivial ∧ IsLiouvilleSet I k Y ∧
          IsPseudoconcaveSet I Y ∧ pshCore I k Y = Y := by
  refine ⟨?_, pshFiber_pairwiseDisjoint I k K, ?_⟩
  · rw [sUnion_image]
    exact pshCore_eq_biUnion_pshFiber I hK
  · rintro _ ⟨p, hp_core, rfl⟩
    obtain ⟨hpK, hY⟩ := (mem_pshCore_iff_nontrivial_pshFiber I hK).1 hp_core
    obtain ⟨hliou, hpsc, hcore⟩ := thm_2_1_b I hK hpK hY
    exact ⟨isCompact_pshFiber I hK p, hY, hliou, hpsc, hcore⟩

/-- **Pseudoconcavity of the core.** For any compact subset `K ⊆ M`, the `C^k`-core
`pshCore I k K` is pseudoconcave. -/
theorem pshCore_isPseudoconcaveSet {k : ℕ∞} {K : Set M} (hK : IsCompact K) :
    IsPseudoconcaveSet I (pshCore I k K) := by
  let ℱ : Set (Set M) := pshFiber I k K '' pshCore I k K
  have hsUnion : ⋃₀ ℱ = pshCore I k K := by
    dsimp only [ℱ]
    rw [sUnion_image]
    exact (pshCore_eq_biUnion_pshFiber I hK).symm
  have hclosed : IsClosed (⋃₀ ℱ) := by
    rw [hsUnion]
    exact isClosed_pshCore I K hK.isClosed
  have hloc : ∀ X ∈ ℱ, IsLocalMaximumSet I X := by
    rintro _ ⟨p, hp_core, rfl⟩
    obtain ⟨hpK, hY⟩ := (mem_pshCore_iff_nontrivial_pshFiber I hK).1 hp_core
    exact (thm_2_1_b I hK hpK hY).2.1.isLocalMaximumSet
  rw [← hsUnion]
  exact isPseudoconcaveSet_sUnion I hclosed hloc

/-- **Corollary 2.2 (Shcherbina's Main Theorem).** A compact subset `K ⊆ M` admits a `C^k`
strictly plurisubharmonic function on a neighborhood of `K` if and only if `K` contains no
nonempty compact pseudoconcave subset. -/
theorem exists_isSmoothStrictlyPshOnSet_iff_not_exists_pseudoconcave
    {k : ℕ∞} {K : Set M} (hK : IsCompact K) :
    (∃ u : M → ℝ, IsSmoothStrictlyPshOnSet I k K u) ↔
      ¬ ∃ X : Set M, X.Nonempty ∧ IsCompact X ∧ IsPseudoconcaveSet I X ∧ X ⊆ K := by
  constructor
  · intro hu ⟨X, hX_ne, hX_comp, hX_psc, hXK⟩
    have hcore_empty : pshCore I k K = ∅ :=
      (pshCore_eq_empty_iff_exists_isSmoothStrictlyPshOnSet I hK).2 hu
    obtain ⟨Z, hZ_min, hZX⟩ := exists_minimalPseudoconcaveSet_subset I hX_comp hX_ne hX_psc
    obtain ⟨hZ_ne, hZ_psc, _⟩ := (isMinimalPseudoconcaveSet_iff I).1 hZ_min
    have hZ_comp : IsCompact Z := hX_comp.of_isClosed_subset hZ_psc.isClosed hZX
    have hZ_liou : IsLiouvilleSet I k Z := hZ_min.isLiouvilleSet I hZ_comp k
    have hZ_core : Z ⊆ pshCore I k K := hZ_liou.subset_pshCore I hK (hZX.trans hXK)
    obtain ⟨z, hzZ⟩ := hZ_ne
    have hz_core : z ∈ pshCore I k K := hZ_core hzZ
    rw [hcore_empty] at hz_core
    exact hz_core
  · intro hno
    rw [← pshCore_eq_empty_iff_exists_isSmoothStrictlyPshOnSet I hK]
    by_contra hne_empty
    have hcore_ne : (pshCore I k K).Nonempty := nonempty_iff_ne_empty.2 hne_empty
    exact hno ⟨pshCore I k K, hcore_ne, isCompact_pshCore I hK,
      pshCore_isPseudoconcaveSet I hK, pshCore_subset I k K⟩

end CoreDecomposition

end Papers.arxiv_2211_05887
