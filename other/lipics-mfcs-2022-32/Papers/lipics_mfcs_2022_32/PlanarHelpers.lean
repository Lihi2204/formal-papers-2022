module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijia Chen, Jörg Flum, Mingjun Liu, and
   Zhiyang Xun, "On Algorithms Based on Finitely Many Homomorphism Counts", lipics-mfcs-2022-32,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2022.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.lipics_mfcs_2022_32.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Compactness.Compact
import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Topological Planarity Helpers for Theorem 5.2

Supporting lemmas on `SimpleGraph.IsTopologicallyPlanar` used in Section 5 (Theorem 5.2):
- `isTopologicallyPlanar_sum`: the disjoint union `G₁ ⊕g G₂` of two finite topologically planar
  graphs is topologically planar (by horizontal translation in `ℂ`).
- `isTopologicallyPlanar_of_isAcyclic`: every finite acyclic graph (forest) admits a straight-line
  planar drawing in `ℂ` and is therefore topologically planar.
- `exists_nonplanar_with_planar_small_subgraphs`: for every `m : ℕ`, the `(m + 1)`-subdivision of
  `K₅` is non-planar (as `K₅` is a topological minor), while every graph on at most `m` vertices
  admitting a subgraph copy into it is acyclic and hence topologically planar.
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph
open scoped unitInterval

section PlanarGraphHelpers

private lemma exists_drawing_norm_bound {V : Type*} [Finite V] {G : SimpleGraph V}
    {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    ∃ R : ℝ, 0 ≤ R ∧ (∀ u : V, ‖ν u‖ ≤ R) ∧
      ∀ ⦃u v : V⦄ (h : G.Adj u v) (t : unitInterval), ‖γ h t‖ ≤ R := by
  classical
  have := Fintype.ofFinite V
  have hEdgeBound : ∀ p : V × V, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (h : G.Adj p.1 p.2) (t : unitInterval), ‖γ h t‖ ≤ C := by
    intro ⟨u, v⟩
    by_cases h : G.Adj u v
    · obtain ⟨t₀, _, ht₀max⟩ := isCompact_univ.exists_isMaxOn
        ⟨(0 : unitInterval), Set.mem_univ _⟩ (γ h).continuous.norm.continuousOn
      refine ⟨max 0 ‖γ h t₀‖, le_max_left _ _, fun h' t ↦ ?_⟩
      exact le_trans (ht₀max (Set.mem_univ t)) (le_max_right 0 _)
    · exact ⟨0, le_refl 0, fun h' ↦ False.elim (h h')⟩
  choose C hC0 hC using hEdgeBound
  let R₁ : ℝ := ∑ u : V, ‖ν u‖
  let R₂ : ℝ := ∑ p : V × V, C p
  refine ⟨R₁ + R₂, add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun p _ ↦ hC0 p), fun u ↦ ?_, fun u v h t ↦ ?_⟩
  · have h1 : ‖ν u‖ ≤ R₁ := Finset.single_le_sum (fun x _ ↦ norm_nonneg (ν x)) (Finset.mem_univ u)
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (V × V))) (fun p _ ↦ hC0 p)]
  · have h1 : C (u, v) ≤ R₂ :=
      Finset.single_le_sum (fun p _ ↦ hC0 p) (Finset.mem_univ (u, v))
    have h2 : ‖γ h t‖ ≤ C (u, v) := hC (u, v) h t
    linarith [Finset.sum_nonneg (s := (Finset.univ : Finset V)) (fun x _ ↦ norm_nonneg (ν x))]

/-- Disjoint union `G₁ ⊕g G₂` of two finite topologically planar graphs is topologically planar. -/
theorem isTopologicallyPlanar_sum {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTopologicallyPlanar) (h₂ : G₂.IsTopologicallyPlanar) :
    (G₁ ⊕g G₂).IsTopologicallyPlanar := by
  obtain ⟨ν₁, γ₁, hD₁⟩ := SimpleGraph.isTopologicallyPlanar_iff.mp h₁
  obtain ⟨ν₂, γ₂, hD₂⟩ := SimpleGraph.isTopologicallyPlanar_iff.mp h₂
  obtain ⟨R₁, hR₁0, hV₁, hE₁⟩ := exists_drawing_norm_bound (ν := ν₁) (γ := γ₁)
  obtain ⟨R₂, hR₂0, hV₂, hE₂⟩ := exists_drawing_norm_bound (ν := ν₂) (γ := γ₂)
  let shift : ℂ := ((R₁ + R₂ + 1 : ℝ) : ℂ)
  let Φ : ℂ ≃ₜ ℂ := Homeomorph.addRight shift
  have hD₂' := hD₂.map_homeomorph Φ
  let ν₂' : V₂ → ℂ := Φ ∘ ν₂
  let γ₂' : ∀ ⦃u v : V₂⦄, G₂.Adj u v → _root_.Path (ν₂' u) (ν₂' v) :=
    fun _ _ h ↦ (γ₂ h).map Φ.continuous
  have hre₁_v : ∀ u : V₁, (ν₁ u).re ≤ R₁ := fun u ↦ le_trans (Complex.re_le_norm _) (hV₁ u)
  have hre₁_e : ∀ ⦃u v : V₁⦄ (h : G₁.Adj u v) (t : unitInterval), (γ₁ h t).re ≤ R₁ :=
    fun _ _ h t ↦ le_trans (Complex.re_le_norm _) (hE₁ h t)
  have hre₂_v : ∀ u : V₂, R₁ + 1 ≤ (ν₂' u).re := fun u ↦ by
    have h1 : -(ν₂ u).re ≤ R₂ := by
      have := Complex.abs_re_le_norm (ν₂ u)
      have h2 := hV₂ u
      linarith [neg_le_abs (ν₂ u).re]
    have hre : (ν₂' u).re = (ν₂ u).re + (R₁ + R₂ + 1) := by simp [ν₂', Φ, shift]
    linarith
  have hre₂_e : ∀ ⦃u v : V₂⦄ (h : G₂.Adj u v) (t : unitInterval), R₁ + 1 ≤ (γ₂' h t).re :=
    fun _ _ h t ↦ by
      have h1 : -(γ₂ h t).re ≤ R₂ := by
        have := Complex.abs_re_le_norm (γ₂ h t)
        have h2 := hE₂ h t
        linarith [neg_le_abs (γ₂ h t).re]
      have hre : (γ₂' h t).re = (γ₂ h t).re + (R₁ + R₂ + 1) := by
        change (Φ ((γ₂ h) t)).re = (γ₂ h t).re + (R₁ + R₂ + 1)
        simp [Φ, shift]
      linarith
  let ν : V₁ ⊕ V₂ → ℂ := Sum.elim ν₁ ν₂'
  let γ : ∀ ⦃a b : V₁ ⊕ V₂⦄, (G₁ ⊕g G₂).Adj a b → _root_.Path (ν a) (ν b) := by
    rintro (a | a) (b | b) h
    · exact γ₁ h
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact γ₂' h
  rw [SimpleGraph.isTopologicallyPlanar_iff]
  refine ⟨ν, γ, SimpleGraph.isPlanarDrawing_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl (hD₁.injective_vertex hab)
    · have h1 := hre₁_v a; have h2 := hre₂_v b
      have hre := congrArg Complex.re hab; dsimp only [ν, Sum.elim_inl, Sum.elim_inr] at hre
      rw [hre] at h1; linarith
    · have h1 := hre₂_v a; have h2 := hre₁_v b
      have hre := congrArg Complex.re hab; dsimp only [ν, Sum.elim_inl, Sum.elim_inr] at hre
      rw [hre] at h1; linarith
    · exact congrArg Sum.inr (hD₂'.injective_vertex hab)
  · rintro (a | a) (b | b) h
    · exact hD₁.injective_arc h
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact hD₂'.injective_arc h
  · rintro (a | a) (b | b) h
    · exact hD₁.range_symm h
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact hD₂'.range_symm h
  · rintro (a | a) (b | b) h (w | w) ⟨t, ht, htw⟩
    · exact hD₁.vertex_notMem_image_Ioo h w ⟨t, ht, htw⟩
    · have h1 := hre₁_e h t; have h2 := hre₂_v w
      have hre := congrArg Complex.re htw
      dsimp only [ν, γ, Sum.elim_inl, Sum.elim_inr] at hre
      have hre' : ((γ₁ h) t).re = (ν₂' w).re := hre
      linarith
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · have h1 := hre₂_e h t; have h2 := hre₁_v w
      have hre := congrArg Complex.re htw
      dsimp only [ν, γ, Sum.elim_inl, Sum.elim_inr] at hre
      have hre' : ((γ₂' h) t).re = (ν₁ w).re := hre
      linarith
    · exact hD₂'.vertex_notMem_image_Ioo h w ⟨t, ht, htw⟩
  · rintro (a | a) (b | b) (c | c) (d | d) h h' hne
    · refine hD₁.disjoint_image_Ioo h h' fun heq ↦ hne ?_
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]
    · exact False.elim (by simp at h')
    · exact False.elim (by simp at h')
    · refine Set.disjoint_left.mpr fun z ⟨t₁, _, ht₁⟩ ⟨t₂, _, ht₂⟩ ↦ ?_
      have h1 := hre₁_e h t₁; have h2 := hre₂_e h' t₂
      have hre : ((γ₁ h) t₁).re = ((γ₂' h') t₂).re := congrArg Complex.re (ht₁.trans ht₂.symm)
      linarith
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · exact False.elim (by simp at h)
    · refine Set.disjoint_left.mpr fun z ⟨t₁, _, ht₁⟩ ⟨t₂, _, ht₂⟩ ↦ ?_
      have h1 := hre₂_e h t₁; have h2 := hre₁_e h' t₂
      have hre : ((γ₂' h) t₁).re = ((γ₁ h') t₂).re := congrArg Complex.re (ht₁.trans ht₂.symm)
      linarith
    · exact False.elim (by simp at h')
    · exact False.elim (by simp at h')
    · refine hD₂'.disjoint_image_Ioo h h' fun heq ↦ hne ?_
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.eq_swap]

private lemma path_segment_apply_eq (a b : ℂ) (t : unitInterval) :
    _root_.Path.segment a b t = (1 - (t : ℝ)) • a + (t : ℝ) • b := by
  change AffineMap.lineMap a b (t : ℝ) = _
  rw [AffineMap.lineMap_apply_module]

private lemma unitDir_norm (k : ℕ) :
    ‖(((k : ℝ) + Complex.I) / ‖((k : ℝ) + Complex.I : ℂ)‖ : ℂ)‖ = 1 := by
  have hne : ((k : ℝ) + Complex.I : ℂ) ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp at him
  have hpos : (0 : ℝ) < ‖((k : ℝ) + Complex.I : ℂ)‖ := norm_pos_iff.mpr hne
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos), div_self (ne_of_gt hpos)]

private lemma unitDir_injective :
    Function.Injective (fun k : ℕ ↦ (((k : ℝ) + Complex.I) / ‖((k : ℝ) + Complex.I : ℂ)‖ : ℂ)) := by
  intro k₁ k₂ h
  have hne : ∀ k : ℕ, (0 : ℝ) < ‖((k : ℝ) + Complex.I : ℂ)‖ := fun k ↦
    norm_pos_iff.mpr fun h0 ↦ by have := congrArg Complex.im h0; simp at this
  have h1 := hne k₁; have h2 := hne k₂
  have him : 1 / ‖((k₁ : ℝ) + Complex.I : ℂ)‖ = 1 / ‖((k₂ : ℝ) + Complex.I : ℂ)‖ := by
    have := congrArg Complex.im h
    simpa [Complex.div_ofReal_im] using this
  have hnorm : ‖((k₁ : ℝ) + Complex.I : ℂ)‖ = ‖((k₂ : ℝ) + Complex.I : ℂ)‖ :=
    inv_injective (by simpa [one_div] using him)
  have hre : (k₁ : ℝ) / ‖((k₁ : ℝ) + Complex.I : ℂ)‖ = (k₂ : ℝ) / ‖((k₂ : ℝ) + Complex.I : ℂ)‖ := by
    have := congrArg Complex.re h
    simpa [Complex.div_ofReal_re] using this
  rw [hnorm] at hre
  exact Nat.cast_injective ((div_left_inj₀ (ne_of_gt h2)).mp hre)

/-- Helper: if a positive real multiple of `z ≠ 0` equals a positive real multiple of a unit
vector `ζ`, then `z / ‖z‖ = ζ`. -/
private lemma div_norm_eq_of_smul_eq_smul {z ζ : ℂ} {s r : ℝ}
    (hz : z ≠ 0) (hs : 0 < s) (hr : 0 < r) (hζ : ‖ζ‖ = 1) (heq : s • z = r • ζ) :
    z / (‖z‖ : ℂ) = ζ := by
  have hnorm_z : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_eq := congrArg norm heq
  rw [norm_smul, norm_smul, hζ, mul_one, Real.norm_of_nonneg (le_of_lt hs),
    Real.norm_of_nonneg (le_of_lt hr)] at hnorm_eq
  have h1 : (s : ℂ) * z = (r : ℂ) * ζ := by simpa [Complex.real_smul] using heq
  rw [← hnorm_eq] at h1
  have h2 : (s : ℂ) * z = (s : ℂ) * ((‖z‖ : ℂ) * ζ) := by
    simpa [Complex.ofReal_mul, mul_assoc] using h1
  have h3 : z = (‖z‖ : ℂ) * ζ := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hs)) h2
  rw [div_eq_iff (Complex.ofReal_ne_zero.mpr (ne_of_gt hnorm_z)), mul_comm]
  exact h3

/-- Every finite acyclic graph (forest) admits a straight-line planar drawing in `ℂ`. -/
private lemma exists_straightLineDrawing_of_isAcyclic :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n → G.IsAcyclic →
      ∃ ν : V → ℂ, G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  intro n
  induction n with
  | zero =>
    intro V _ G hcard _
    have : IsEmpty V := Fintype.card_eq_zero_iff.mp hcard
    exact ⟨isEmptyElim, SimpleGraph.isPlanarDrawing_iff.mpr
      ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u,
        fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u⟩⟩
  | succ k ih =>
    intro V _ G hcard hAcyc
    classical
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v, hvdeg⟩ := hAcyc.exists_degree_le_one
    let V' := { u : V // u ≠ v }
    let G' : SimpleGraph V' := G.induce { u : V | u ≠ v }
    have hcard' : Fintype.card V' = k := by
      have h1 := Fintype.card_subtype_compl (fun u : V ↦ u = v)
      have h2 : Fintype.card { u : V // u = v } = 1 := Fintype.card_unique
      change Fintype.card { u : V // ¬ u = v } = k
      omega
    obtain ⟨ν', hD'⟩ := ih G' hcard' (hAcyc.induce _)
    have hdeg_cases : G.degree v = 0 ∨ G.degree v = 1 := by omega
    rcases hdeg_cases with hdeg0 | hdeg1
    · have hnoAdj : ∀ u : V, ¬ G.Adj v u := fun u hvu ↦ by
        have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hvu
        have hpos : 0 < G.degree v := by
          rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      let R : ℝ := ∑ u : V', ‖ν' u‖
      have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      have hRbound : ∀ u : V', ‖ν' u‖ ≤ R := fun u ↦
        Finset.single_le_sum (fun x _ ↦ norm_nonneg (ν' x)) (Finset.mem_univ u)
      let p : ℂ := ((R + 1 : ℝ) : ℂ)
      have hpnorm : ‖p‖ = R + 1 := by
        simp only [p, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ R + 1)]
      let ν : V → ℂ := fun u ↦ if h : u = v then p else ν' ⟨u, h⟩
      have hν_ne : ∀ u : V', ν' u ≠ p := fun u heq ↦ by
        have := congrArg norm heq; rw [hpnorm] at this; linarith [hRbound u]
      refine ⟨ν, SimpleGraph.isPlanarDrawing_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · intro a b hab
        dsimp only [ν] at hab
        split_ifs at hab with ha hb hb
        · exact ha.trans hb.symm
        · exact False.elim (hν_ne ⟨b, hb⟩ hab.symm)
        · exact False.elim (hν_ne ⟨a, ha⟩ hab)
        · exact congrArg Subtype.val (hD'.injective_vertex hab)
      · intro a b hab
        have hne : ν a ≠ ν b := by
          intro heq
          have ha : a ≠ v := fun h ↦ hnoAdj b (h ▸ hab)
          have hb : b ≠ v := fun h ↦ hnoAdj a (h ▸ hab.symm)
          simp only [ν, ha, hb, ↓reduceDIte] at heq
          exact hab.ne (congrArg Subtype.val (hD'.injective_vertex heq))
        exact _root_.Path.segment_injective_of_ne hne
      · intro a b _
        rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
      · intro a b hab z ⟨t, ht, htz⟩
        have ha : a ≠ v := fun h ↦ hnoAdj b (h ▸ hab)
        have hb : b ≠ v := fun h ↦ hnoAdj a (h ▸ hab.symm)
        by_cases hz : z = v
        · subst hz
          have hnorm_seg : ‖_root_.Path.segment (ν a) (ν b) t‖ ≤ R := by
            rw [path_segment_apply_eq]
            have ht0 : 0 ≤ (t : ℝ) := t.2.1
            have ht1 : (t : ℝ) ≤ 1 := t.2.2
            calc ‖(1 - (t : ℝ)) • ν a + (t : ℝ) • ν b‖
                ≤ ‖(1 - (t : ℝ)) • ν a‖ + ‖(t : ℝ) • ν b‖ := norm_add_le _ _
              _ = (1 - (t : ℝ)) * ‖ν a‖ + (t : ℝ) * ‖ν b‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg ht0]
              _ ≤ (1 - (t : ℝ)) * R + (t : ℝ) * R := by
                have ha' : ‖ν a‖ ≤ R := by simp [ν, ha, hRbound]
                have hb' : ‖ν b‖ ≤ R := by simp [ν, hb, hRbound]
                nlinarith
              _ = R := by ring
          have hnorm_v : ‖ν z‖ = R + 1 := by simp [ν, hpnorm]
          rw [htz, hnorm_v] at hnorm_seg
          linarith
        · have hab' : G'.Adj ⟨a, ha⟩ ⟨b, hb⟩ := hab
          have htz' : _root_.Path.segment (ν' ⟨a, ha⟩) (ν' ⟨b, hb⟩) t = ν' ⟨z, hz⟩ := by
            simpa [ν, ha, hb, hz] using htz
          exact hD'.vertex_notMem_image_Ioo hab' ⟨z, hz⟩ ⟨t, ht, htz'⟩
      · intro a b c d hab hcd hne
        have ha : a ≠ v := fun h ↦ hnoAdj b (h ▸ hab)
        have hb : b ≠ v := fun h ↦ hnoAdj a (h ▸ hab.symm)
        have hc : c ≠ v := fun h ↦ hnoAdj d (h ▸ hcd)
        have hd : d ≠ v := fun h ↦ hnoAdj c (h ▸ hcd.symm)
        have hne' : s((⟨a, ha⟩ : V'), ⟨b, hb⟩) ≠ s((⟨c, hc⟩ : V'), ⟨d, hd⟩) := by
          intro heq; apply hne
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have ha' : a = c := congrArg Subtype.val h1
            have hb' : b = d := congrArg Subtype.val h2
            rw [ha', hb']
          · have ha' : a = d := congrArg Subtype.val h1
            have hb' : b = c := congrArg Subtype.val h2
            rw [ha', hb', Sym2.eq_swap]
        simpa [ν, ha, hb, hc, hd] using
          hD'.disjoint_image_Ioo (G := G') (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)
            (u' := ⟨c, hc⟩) (v' := ⟨d, hd⟩) hab hcd hne'
    · have hcardN : (G.neighborFinset v).card = 1 := by rwa [G.card_neighborFinset_eq_degree]
      obtain ⟨w₀, hw₀⟩ := Finset.card_eq_one.mp hcardN
      have hvw : G.Adj v w₀ := (G.mem_neighborFinset v w₀).mp (hw₀ ▸ Finset.mem_singleton_self w₀)
      have hw₀ne : w₀ ≠ v := hvw.ne.symm
      let w : V' := ⟨w₀, hw₀ne⟩
      have huniq : ∀ u : V, G.Adj v u → u = w₀ := fun u hvu ↦
        Finset.mem_singleton.mp (hw₀ ▸ (G.mem_neighborFinset v u).mpr hvu)
      let forbDirs : Finset ℂ :=
        Finset.univ.image fun u : V' ↦ (ν' u - ν' w) / (‖ν' u - ν' w‖ : ℂ)
      have hexDir : ∃ k : ℕ,
          (((k : ℝ) + Complex.I) / ‖((k : ℝ) + Complex.I : ℂ)‖ : ℂ) ∉ forbDirs := by
        by_contra hall
        push Not at hall
        have hinj : Function.Injective (fun k : ℕ ↦
            (⟨(((k : ℝ) + Complex.I) / ‖((k : ℝ) + Complex.I : ℂ)‖ : ℂ), hall k⟩ : forbDirs)) :=
          fun k₁ k₂ heq ↦ unitDir_injective (congrArg Subtype.val heq)
        have : Finite ℕ := Finite.of_injective _ hinj
        exact not_finite ℕ
      obtain ⟨kDir, hkDir⟩ := hexDir
      let ζ : ℂ := ((kDir : ℝ) + Complex.I) / ‖((kDir : ℝ) + Complex.I : ℂ)‖
      have hζnorm : ‖ζ‖ = 1 := unitDir_norm kDir
      have hVertDist : ∀ u : V', ∃ d : ℝ, 0 < d ∧ (u ≠ w → d ≤ ‖ν' u - ν' w‖) := fun u ↦ by
        by_cases hu : u = w
        · exact ⟨1, zero_lt_one, fun h ↦ False.elim (h hu)⟩
        · exact ⟨‖ν' u - ν' w‖, norm_pos_iff.mpr (sub_ne_zero.mpr (hD'.injective_vertex.ne hu)),
            fun _ ↦ le_refl _⟩
      choose dv hdv0 hdv using hVertDist
      have hEdgeDist : ∀ p : V' × V', ∃ d : ℝ, 0 < d ∧
          (∀ (h : G'.Adj p.1 p.2), p.1 ≠ w → p.2 ≠ w →
            ∀ t : unitInterval, d ≤ ‖_root_.Path.segment (ν' p.1) (ν' p.2) t - ν' w‖) := by
        rintro ⟨a, b⟩
        by_cases h : G'.Adj a b ∧ a ≠ w ∧ b ≠ w
        · rcases h with ⟨hab, haw, hbw⟩
          let f : unitInterval → ℝ := fun t ↦ ‖_root_.Path.segment (ν' a) (ν' b) t - ν' w‖
          have hfcont : Continuous f :=
            ((_root_.Path.segment (ν' a) (ν' b)).continuous.sub continuous_const).norm
          obtain ⟨t₀, _, ht₀min⟩ := isCompact_univ.exists_isMinOn
            ⟨(0 : unitInterval), Set.mem_univ _⟩ hfcont.continuousOn
          have hfpos : 0 < f t₀ := by
            refine norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_)
            exact hD'.vertex_notMem_range hab haw.symm hbw.symm ⟨t₀, heq⟩
          exact ⟨f t₀, hfpos, fun _ _ _ t ↦ ht₀min (Set.mem_univ t)⟩
        · exact ⟨1, zero_lt_one, fun hab haw hbw ↦ False.elim (h ⟨hab, haw, hbw⟩)⟩
      choose de hde0 hde using hEdgeDist
      let allD : Finset ℝ := insert 1 ((Finset.univ.image dv) ∪ (Finset.univ.image de))
      have hallDne : allD.Nonempty := ⟨1, Finset.mem_insert_self 1 _⟩
      let δ : ℝ := allD.min' hallDne
      have hδpos : 0 < δ := by
        have hmem : δ ∈ allD := Finset.min'_mem allD hallDne
        simp only [allD, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
          Finset.mem_univ, true_and] at hmem
        rcases hmem with h1 | ⟨u, hu⟩ | ⟨p, hp⟩
        · linarith
        · rw [← hu]; exact hdv0 u
        · rw [← hp]; exact hde0 p
      have hδ_vert : ∀ u : V', u ≠ w → δ ≤ ‖ν' u - ν' w‖ := fun u hu ↦
        le_trans (Finset.min'_le allD (dv u) (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem dv (Finset.mem_univ u))))) (hdv u hu)
      have hδ_edge : ∀ {a b : V'} (h : G'.Adj a b), a ≠ w → b ≠ w →
          ∀ t : unitInterval, δ ≤ ‖_root_.Path.segment (ν' a) (ν' b) t - ν' w‖ :=
        fun {a b} h haw hbw t ↦
          le_trans (Finset.min'_le allD (de (a, b)) (Finset.mem_insert_of_mem
            (Finset.mem_union_right _ (Finset.mem_image_of_mem de (Finset.mem_univ (a, b))))))
            (hde (a, b) h haw hbw t)
      let p : ℂ := ν' w + (δ / 2 : ℝ) • ζ
      let ν : V → ℂ := fun u ↦ if h : u = v then p else ν' ⟨u, h⟩
      have hseg_pv : ∀ t : unitInterval,
          _root_.Path.segment (ν' w) p t - ν' w = ((t : ℝ) * (δ / 2)) • ζ := fun t ↦ by
        rw [path_segment_apply_eq]
        dsimp only [p]
        rw [smul_add, smul_smul, ← add_assoc, ← add_smul]
        simp [sub_add_cancel]
      have hseg_pv_norm : ∀ t : unitInterval,
          ‖_root_.Path.segment (ν' w) p t - ν' w‖ = (t : ℝ) * (δ / 2) := fun t ↦ by
        rw [hseg_pv t, norm_smul, hζnorm, mul_one,
          Real.norm_of_nonneg (mul_nonneg t.2.1 (by linarith))]
      have hν_inj : Function.Injective ν := by
        intro a b hab
        dsimp only [ν] at hab
        split_ifs at hab with ha hb hb
        · exact ha.trans hb.symm
        · exfalso
          by_cases hbw : (⟨b, hb⟩ : V') = w
          · have h0 : (δ / 2 : ℝ) • ζ = 0 := by
              have hsub := congrArg (· - ν' w) hab
              simpa [p, hbw] using hsub
            have := congrArg norm h0
            rw [norm_smul, hζnorm, mul_one, Real.norm_of_nonneg (by linarith), norm_zero] at this
            linarith
          · have h1 := hδ_vert ⟨b, hb⟩ hbw
            have h2 : ‖ν' ⟨b, hb⟩ - ν' w‖ = δ / 2 := by
              rw [← hab]
              simp only [p, add_sub_cancel_left, norm_smul, hζnorm, mul_one,
                Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ δ / 2)]
            linarith
        · exfalso
          by_cases haw : (⟨a, ha⟩ : V') = w
          · have h0 : (δ / 2 : ℝ) • ζ = 0 := by
              have hsub := congrArg (· - ν' w) hab.symm
              simpa [p, haw] using hsub
            have := congrArg norm h0
            rw [norm_smul, hζnorm, mul_one, Real.norm_of_nonneg (by linarith), norm_zero] at this
            linarith
          · have h1 := hδ_vert ⟨a, ha⟩ haw
            have h2 : ‖ν' ⟨a, ha⟩ - ν' w‖ = δ / 2 := by
              rw [hab]
              simp only [p, add_sub_cancel_left, norm_smul, hζnorm, mul_one,
                Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ δ / 2)]
            linarith
        · exact congrArg Subtype.val (hD'.injective_vertex hab)
      have hray_contra : ∀ (u : V') (s r : ℝ), u ≠ w → 0 < s → 0 < r →
          s • (ν' u - ν' w) = r • ζ → False := fun u s r hu hs hr heq ↦ by
        have hdir : (ν' u - ν' w) / (‖ν' u - ν' w‖ : ℂ) = ζ :=
          div_norm_eq_of_smul_eq_smul (sub_ne_zero.mpr (hD'.injective_vertex.ne hu))
            hs hr hζnorm heq
        have hmem : ζ ∈ forbDirs :=
          hdir ▸ Finset.mem_image_of_mem (fun x : V' ↦ (ν' x - ν' w) / (‖ν' x - ν' w‖ : ℂ))
            (Finset.mem_univ u)
        exact hkDir hmem
      have hseg_sub : ∀ (u : V') (s : unitInterval),
          _root_.Path.segment (ν' w) (ν' u) s - ν' w = (s : ℝ) • (ν' u - ν' w) := fun u s ↦ by
        rw [path_segment_apply_eq, smul_sub, sub_smul, one_smul]; abel
      have hray_disj : ∀ (u : V'), u ≠ w → ∀ (s t : unitInterval),
          s ∈ Set.Ioo (0 : unitInterval) 1 → t ∈ Set.Ioo (0 : unitInterval) 1 →
          _root_.Path.segment (ν' w) (ν' u) s ≠ _root_.Path.segment (ν' w) p t := by
        intro u hu s t hs ht heq
        have hsub : _root_.Path.segment (ν' w) (ν' u) s - ν' w =
            _root_.Path.segment (ν' w) p t - ν' w := congrArg (· - ν' w) heq
        rw [hseg_sub u s, hseg_pv t] at hsub
        exact hray_contra u (s : ℝ) ((t : ℝ) * (δ / 2)) hu hs.1
          (mul_pos ht.1 (by linarith)) hsub
      have hnew_edge_avoid_vert : ∀ z : V, ∀ t ∈ Set.Ioo (0 : unitInterval) 1,
          _root_.Path.segment (ν' w) p t ≠ ν z := by
        intro z t ht htz
        by_cases hzv : z = v
        · subst hzv
          have h1 := hseg_pv_norm t
          rw [htz] at h1
          have h2 : ‖ν z - ν' w‖ = δ / 2 := by
            simp only [ν, ↓reduceDIte, p, add_sub_cancel_left, norm_smul, hζnorm, mul_one,
              Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ δ / 2)]
          rw [h2] at h1
          have ht1 : (t : ℝ) < 1 := ht.2
          nlinarith
        · by_cases hzw : (⟨z, hzv⟩ : V') = w
          · have h1 := hseg_pv_norm t
            have h2 : ν z = ν' w := by simp [ν, hzv, hzw]
            rw [htz, h2, sub_self, norm_zero] at h1
            have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
            nlinarith
          · have h1 := hseg_pv_norm t
            have h2 := hδ_vert ⟨z, hzv⟩ hzw
            have h3 : ν z = ν' ⟨z, hzv⟩ := by simp [ν, hzv]
            rw [htz, h3] at h1
            have ht1 : (t : ℝ) < 1 := ht.2
            nlinarith
      have hnew_edge_disj_old : ∀ {a b : V'} (hab : G'.Adj a b),
          Disjoint (_root_.Path.segment (ν' a) (ν' b) '' Set.Ioo 0 1)
            (_root_.Path.segment (ν' w) p '' Set.Ioo 0 1) := by
        intro a b hab
        refine Set.disjoint_left.mpr fun z ⟨s, hs, hsz⟩ ⟨t, ht, htz⟩ ↦ ?_
        by_cases haw : a = w
        · subst haw
          exact hray_disj b hab.ne.symm s t hs ht (hsz.trans htz.symm)
        · by_cases hbw : b = w
          · subst hbw
            have hsym : _root_.Path.segment (ν' a) (ν' w) s =
                _root_.Path.segment (ν' w) (ν' a) (σ s) := by
              rw [← _root_.Path.segment_symm]; rfl
            have hσs : σ s ∈ Set.Ioo (0 : unitInterval) 1 :=
              ⟨sub_pos.mpr hs.2, sub_lt_self 1 hs.1⟩
            exact hray_disj a hab.ne (σ s) t hσs ht ((hsym.symm.trans hsz).trans htz.symm)
          · have h1 := hδ_edge hab haw hbw s
            have h2 := hseg_pv_norm t
            rw [hsz, ← htz] at h1
            have ht1 : (t : ℝ) < 1 := ht.2
            nlinarith
      have hIoo_symm : ∀ (x y : ℂ),
          _root_.Path.segment x y '' Set.Ioo (0 : unitInterval) 1 =
            _root_.Path.segment y x '' Set.Ioo (0 : unitInterval) 1 := fun x y ↦ by
        rw [← _root_.Path.segment_symm]
        ext z
        constructor <;> rintro ⟨t, ht, rfl⟩
        · exact ⟨σ t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, by simp⟩
        · exact ⟨σ t, ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩, by simp⟩
      refine ⟨ν, SimpleGraph.isPlanarDrawing_iff.mpr
        ⟨hν_inj, fun a b hab ↦ _root_.Path.segment_injective_of_ne (hν_inj.ne hab.ne),
          fun a b _ ↦ by rw [← _root_.Path.segment_symm, _root_.Path.symm_range], ?_, ?_⟩⟩
      · intro a b hab z ⟨t, ht, htz⟩
        by_cases ha : a = v
        · subst ha
          have hbw : b = w₀ := huniq b hab; subst hbw
          have h1 : ν z ∈ _root_.Path.segment (ν' w) p '' Set.Ioo 0 1 := by
            rw [hIoo_symm (ν' w) p]; exact ⟨t, ht, by simpa [ν, hw₀ne] using htz⟩
          obtain ⟨t', ht', ht'z⟩ := h1
          exact hnew_edge_avoid_vert z t' ht' ht'z
        · by_cases hb : b = v
          · subst hb
            have haw : a = w₀ := huniq a hab.symm; subst haw
            exact hnew_edge_avoid_vert z t ht (by simpa [ν, hw₀ne] using htz)
          · by_cases hz : z = v
            · subst hz
              by_cases haw : (⟨a, ha⟩ : V') = w
              · have htz' : _root_.Path.segment (ν' w) (ν' ⟨b, hb⟩) t = p := by
                  simpa [ν, ha, hb, haw] using htz
                have hbw : (⟨b, hb⟩ : V') ≠ w := fun h ↦
                  hab.ne (congrArg Subtype.val (haw.trans h.symm))
                have hsub : (t : ℝ) • (ν' ⟨b, hb⟩ - ν' w) = (δ / 2 : ℝ) • ζ := by
                  rw [← hseg_sub ⟨b, hb⟩ t, htz']; simp [p]
                exact hray_contra ⟨b, hb⟩ (t : ℝ) (δ / 2) hbw ht.1 (by linarith) hsub
              · by_cases hbw : (⟨b, hb⟩ : V') = w
                · have htz' : _root_.Path.segment (ν' w) (ν' ⟨a, ha⟩) (σ t) = p := by
                    rw [← _root_.Path.segment_symm]; simpa [ν, ha, hb, hbw] using htz
                  have hsub : (σ t : ℝ) • (ν' ⟨a, ha⟩ - ν' w) = (δ / 2 : ℝ) • ζ := by
                    rw [← hseg_sub ⟨a, ha⟩ (σ t), htz']; simp [p]
                  exact hray_contra ⟨a, ha⟩ (σ t : ℝ) (δ / 2) haw (sub_pos.mpr ht.2)
                    (by linarith) hsub
                · have hde' := hδ_edge (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hab haw hbw t
                  have htz' : _root_.Path.segment (ν' ⟨a, ha⟩) (ν' ⟨b, hb⟩) t = p := by
                    simpa [ν, ha, hb] using htz
                  rw [htz'] at hde'
                  have hpnorm : ‖p - ν' w‖ = δ / 2 := by
                    simp only [p, add_sub_cancel_left, norm_smul, hζnorm, mul_one,
                      Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ δ / 2)]
                  linarith
            · exact hD'.vertex_notMem_image_Ioo (G := G') (u := ⟨a, ha⟩) (v := ⟨b, hb⟩)
                hab ⟨z, hz⟩ ⟨t, ht, by simpa [ν, ha, hb, hz] using htz⟩
      · intro a b c d hab hcd hne
        by_cases hav : a = v ∨ b = v
        · have hpair1 : s(a, b) = s(w₀, v) := by
            rcases hav with rfl | rfl
            · rw [huniq b hab, Sym2.eq_swap]
            · rw [huniq a hab.symm]
          have hcv : c ≠ v := fun hc ↦ hne (hpair1.trans (by
            subst hc; rw [huniq d hcd, Sym2.eq_swap]))
          have hdv : d ≠ v := fun hd ↦ hne (hpair1.trans (by
            subst hd; rw [huniq c hcd.symm]))
          have h1 : _root_.Path.segment (ν a) (ν b) '' Set.Ioo 0 1 =
              _root_.Path.segment (ν' w) p '' Set.Ioo 0 1 := by
            rcases hav with rfl | rfl
            · have hb : b = w₀ := huniq b hab; subst hb
              simpa [ν, hw₀ne] using hIoo_symm p (ν' w)
            · have ha : a = w₀ := huniq a hab.symm; subst ha
              simp [ν, hw₀ne, w]
          rw [h1]
          simpa [ν, hcv, hdv] using (hnew_edge_disj_old (a := ⟨c, hcv⟩) (b := ⟨d, hdv⟩) hcd).symm
        · push Not at hav
          rcases hav with ⟨hav, hbv⟩
          by_cases hcv : c = v ∨ d = v
          · have h1 : _root_.Path.segment (ν c) (ν d) '' Set.Ioo 0 1 =
                _root_.Path.segment (ν' w) p '' Set.Ioo 0 1 := by
              rcases hcv with rfl | rfl
              · have hd : d = w₀ := huniq d hcd; subst hd
                simpa [ν, hw₀ne] using hIoo_symm p (ν' w)
              · have hc : c = w₀ := huniq c hcd.symm; subst hc
                simp [ν, hw₀ne, w]
            rw [h1]
            simpa [ν, hav, hbv] using hnew_edge_disj_old (a := ⟨a, hav⟩) (b := ⟨b, hbv⟩) hab
          · push Not at hcv
            rcases hcv with ⟨hcv, hdv⟩
            have hne' : s((⟨a, hav⟩ : V'), ⟨b, hbv⟩) ≠ s((⟨c, hcv⟩ : V'), ⟨d, hdv⟩) := by
              intro heq; apply hne
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · have ha' : a = c := congrArg Subtype.val h1
                have hb' : b = d := congrArg Subtype.val h2
                rw [ha', hb']
              · have ha' : a = d := congrArg Subtype.val h1
                have hb' : b = c := congrArg Subtype.val h2
                rw [ha', hb', Sym2.eq_swap]
            simpa [ν, hav, hbv, hcv, hdv] using
              hD'.disjoint_image_Ioo (G := G') (u := ⟨a, hav⟩) (v := ⟨b, hbv⟩)
                (u' := ⟨c, hcv⟩) (v' := ⟨d, hdv⟩) hab hcd hne'

/-- Every finite acyclic graph (forest) is topologically planar. -/
theorem isTopologicallyPlanar_of_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) : G.IsTopologicallyPlanar := by
  have := Fintype.ofFinite V
  obtain ⟨_, hD⟩ := exists_straightLineDrawing_of_isAcyclic (Fintype.card V) G rfl hG
  exact hD.isTopologicallyPlanar

end PlanarGraphHelpers

section K5Subdivision

private abbrev K5Edge := { p : Fin 5 × Fin 5 // p.1 < p.2 }

private abbrev K5SubdivVert (m : ℕ) := Fin 5 ⊕ (K5Edge × Fin (m + 1))

private def k5SubdivGraph (m : ℕ) : SimpleGraph (K5SubdivVert m) where
  Adj a b :=
    match a, b with
    | Sum.inl i, Sum.inr (e, r) =>
        (e.1.1 = i ∧ r.val = 0) ∨ (e.1.2 = i ∧ r.val = m)
    | Sum.inr (e, r), Sum.inl i =>
        (e.1.1 = i ∧ r.val = 0) ∨ (e.1.2 = i ∧ r.val = m)
    | Sum.inr (e₁, r₁), Sum.inr (e₂, r₂) =>
        e₁ = e₂ ∧ (r₁.val + 1 = r₂.val ∨ r₂.val + 1 = r₁.val)
    | Sum.inl _, Sum.inl _ => False
  symm := ⟨fun a b h ↦ by
    cases a with
    | inl i => cases b with
      | inl j => exact h
      | inr er => exact h
    | inr er => cases b with
      | inl j => exact h
      | inr er' => exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun a ↦ by
    cases a with
    | inl i => exact id
    | inr er => rintro ⟨_, h | h⟩ <;> omega⟩

private lemma k5Subdiv_adj_right (m : ℕ) (e : K5Edge) :
    (k5SubdivGraph m).Adj (Sum.inr (e, ⟨m - 0, by omega⟩)) (Sum.inl e.1.2) :=
  Or.inr ⟨rfl, by simp⟩

private lemma k5Subdiv_adj_step (m : ℕ) (e : K5Edge) (k : ℕ) (hk : k + 1 ≤ m) :
    (k5SubdivGraph m).Adj
      (Sum.inr (e, ⟨m - (k + 1), by omega⟩)) (Sum.inr (e, ⟨m - k, by omega⟩)) :=
  ⟨rfl, Or.inl (by dsimp; omega)⟩

private lemma k5Subdiv_adj_left (m : ℕ) {i j : Fin 5} (hlt : i < j) :
    (k5SubdivGraph m).Adj (Sum.inl i) (Sum.inr (⟨(i, j), hlt⟩, ⟨m - m, by omega⟩)) :=
  Or.inl ⟨rfl, by simp⟩

private def k5SubdivTail (m : ℕ) (e : K5Edge) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (k5SubdivGraph m).Walk (Sum.inr (e, ⟨m - k, by omega⟩)) (Sum.inl e.1.2)
  | 0, _ => Walk.cons (k5Subdiv_adj_right m e) Walk.nil
  | k + 1, hk => Walk.cons (k5Subdiv_adj_step m e k hk) (k5SubdivTail m e k (by omega))

private lemma k5SubdivTail_support (m : ℕ) (e : K5Edge) :
    ∀ (k : ℕ) (hk : k ≤ m),
      (k5SubdivTail m e k hk).support =
        (List.finRange (k + 1)).map (fun j ↦
          Sum.inr (e, (⟨m - k + j.val, by omega⟩ : Fin (m + 1)))) ++ [Sum.inl e.1.2]
  | 0, _ => by
    simp only [k5SubdivTail, Walk.support_cons, Walk.support_nil, List.finRange_succ,
      List.finRange_zero, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl
  | k + 1, hk => by
    have ih := k5SubdivTail_support m e k (by omega)
    rw [k5SubdivTail, Walk.support_cons, ih]
    conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map, List.cons_append]
    congr 3
    funext j
    congr 1; congr 1; apply Fin.ext; dsimp; omega

private def k5SubdivEdgeWalk (m : ℕ) {i j : Fin 5} (hlt : i < j) :
    (k5SubdivGraph m).Walk (Sum.inl i) (Sum.inl j) :=
  Walk.cons (k5Subdiv_adj_left m hlt) (k5SubdivTail m ⟨(i, j), hlt⟩ m (le_refl m))

private lemma k5Subdiv_isTopologicalMinor (m : ℕ) :
    IsTopologicalMinor (completeGraph (Fin 5)) (k5SubdivGraph m) := by
  let P : ∀ ⦃i j : Fin 5⦄, (completeGraph (Fin 5)).Adj i j →
      (k5SubdivGraph m).Walk (Sum.inl i) (Sum.inl j) := fun i j hij ↦
    if hlt : i < j then k5SubdivEdgeWalk m hlt
    else (k5SubdivEdgeWalk m (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).reverse
  have hsup_lt : ∀ {i j : Fin 5} (hlt : i < j),
      let e : K5Edge := ⟨(i, j), hlt⟩
      (k5SubdivEdgeWalk m hlt).support =
      Sum.inl i :: ((List.finRange (m + 1)).map (fun r ↦ Sum.inr (e, r)) ++ [Sum.inl j]) := by
    intro i j hlt
    dsimp only [k5SubdivEdgeWalk]
    rw [Walk.support_cons, k5SubdivTail_support]
    congr 2
    refine List.map_congr_left fun r _ ↦ ?_
    congr 1; congr 1; apply Fin.ext; dsimp; omega
  have hpath_lt : ∀ {i j : Fin 5} (hlt : i < j), (k5SubdivEdgeWalk m hlt).IsPath := by
    intro i j hlt
    rw [Walk.isPath_def, hsup_lt hlt, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp only [List.mem_append, List.mem_map, List.mem_singleton, not_or]
      refine ⟨?_, fun heq ↦ ne_of_lt hlt (Sum.inl.inj heq)⟩
      rintro ⟨r, _, hreq⟩
      exact nomatch hreq
    · rw [List.nodup_append]
      refine ⟨?_, List.nodup_singleton _, ?_⟩
      · refine List.Nodup.map (fun r₁ r₂ heq ↦ ?_) (List.nodup_finRange (m + 1))
        exact congrArg Prod.snd (Sum.inr.inj heq)
      · intro x hx y hy hxy
        subst hxy
        rw [List.mem_singleton] at hy; subst hy
        rw [List.mem_map] at hx
        obtain ⟨_, _, hreq⟩ := hx
        exact nomatch hreq
  have hmem_P : ∀ ⦃i j : Fin 5⦄ (hij : (completeGraph (Fin 5)).Adj i j) (x : K5SubdivVert m),
      x ∈ (P hij).support →
        x = Sum.inl i ∨ x = Sum.inl j ∨
          ∃ r : Fin (m + 1),
            (∃ hlt : i < j, x = Sum.inr (⟨(i, j), hlt⟩, r)) ∨
            (∃ hgt : j < i, x = Sum.inr (⟨(j, i), hgt⟩, r)) := by
    intro i j hij x hx
    dsimp only [P] at hx
    split_ifs at hx with hlt
    · rw [hsup_lt hlt] at hx
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | (⟨r, _, rfl⟩ | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨r, Or.inl ⟨hlt, rfl⟩⟩)
      · exact Or.inr (Or.inl rfl)
    · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hij.symm
      rw [Walk.support_reverse, List.mem_reverse, hsup_lt hgt] at hx
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | (⟨r, _, rfl⟩ | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨r, Or.inr ⟨hgt, rfl⟩⟩)
      · exact Or.inl rfl
  rw [SimpleGraph.isTopologicalMinor_iff]
  refine ⟨Sum.inl, IsTopologicalMinorModel.of_unsymmetrized Sum.inl_injective P ?_ ?_ ?_⟩
  · intro i j hij
    dsimp only [P]
    split_ifs with hlt
    · exact hpath_lt hlt
    · exact (hpath_lt (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).reverse
  · intro i j hij w hw
    rcases hmem_P hij (Sum.inl w) hw with h1 | h2 | ⟨_, ⟨_, h3⟩ | ⟨_, h3⟩⟩
    · exact Or.inl (Sum.inl.inj h1)
    · exact Or.inr (Sum.inl.inj h2)
    · exact nomatch h3
    · exact nomatch h3
  · intro i₁ j₁ i₂ j₂ h₁ h₂ hne x hx₁ hx₂
    have h1x := hmem_P h₁ x hx₁
    have h2x := hmem_P h₂ x hx₂
    rcases h1x with h1 | h1 | ⟨r₁, ⟨hlt₁, h1⟩ | ⟨hgt₁, h1⟩⟩
    · rcases h2x with h2 | h2 | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact ⟨Or.inl h1, Or.inl h2⟩
      · exact ⟨Or.inl h1, Or.inr h2⟩
      · exact nomatch (h1.symm.trans h2)
      · exact nomatch (h1.symm.trans h2)
    · rcases h2x with h2 | h2 | ⟨_, ⟨_, h2⟩ | ⟨_, h2⟩⟩
      · exact ⟨Or.inr h1, Or.inl h2⟩
      · exact ⟨Or.inr h1, Or.inr h2⟩
      · exact nomatch (h1.symm.trans h2)
      · exact nomatch (h1.symm.trans h2)
    · rcases h2x with h2 | h2 | ⟨r₂, ⟨hlt₂, h2⟩ | ⟨hgt₂, h2⟩⟩
      · exact nomatch (h2.symm.trans h1)
      · exact nomatch (h2.symm.trans h1)
      · have he := congrArg (fun p : K5Edge × Fin (m + 1) ↦ p.1.1) (Sum.inr.inj (h1.symm.trans h2))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact (hne rfl).elim
      · have he := congrArg (fun p : K5Edge × Fin (m + 1) ↦ p.1.1) (Sum.inr.inj (h1.symm.trans h2))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact (hne Sym2.eq_swap).elim
    · rcases h2x with h2 | h2 | ⟨r₂, ⟨hlt₂, h2⟩ | ⟨hgt₂, h2⟩⟩
      · exact nomatch (h2.symm.trans h1)
      · exact nomatch (h2.symm.trans h1)
      · have he := congrArg (fun p : K5Edge × Fin (m + 1) ↦ p.1.1) (Sum.inr.inj (h1.symm.trans h2))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact (hne Sym2.eq_swap).elim
      · have he := congrArg (fun p : K5Edge × Fin (m + 1) ↦ p.1.1) (Sum.inr.inj (h1.symm.trans h2))
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact (hne rfl).elim

private lemma exists_two_neighbors_on_cycle {V : Type*} {G : SimpleGraph V} {u : V}
    {q : G.Walk u u} (hq : q.IsCycle) {v : V} (hv : v ∈ q.support) :
    ∃ x y : V, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ x ∈ q.support ∧ y ∈ q.support := by
  classical
  let q' := q.rotate v hv
  have hq' : q'.IsCycle := (Walk.isCycle_rotate hv).mpr hq
  have hlen : 3 ≤ q'.length := hq'.three_le_length
  cases hq'eq : q' with
  | nil => rw [hq'eq] at hlen; simp at hlen
  | cons hvx q₁ =>
    rename_i x
    have hq₁len : 2 ≤ q₁.length := by rw [hq'eq, Walk.length_cons] at hlen; omega
    cases hrev : q'.reverse with
    | nil =>
      have : q'.reverse.length = q'.length := Walk.length_reverse q'
      rw [hrev, Walk.length_nil] at this; omega
    | cons hvy q₂ =>
      rename_i y
      have hx_mem : x ∈ q.support :=
        (Walk.mem_support_rotate_iff q v hv).mp (show x ∈ q'.support by rw [hq'eq]; simp)
      have hy_mem : y ∈ q.support := by
        have hy' : y ∈ q'.reverse.support := by rw [hrev]; simp
        rw [Walk.support_reverse, List.mem_reverse] at hy'
        exact (Walk.mem_support_rotate_iff q v hv).mp hy'
      have hxy : x ≠ y := by
        intro heq; subst heq
        have hnodup : q'.edges.Nodup := hq'.edges_nodup
        have hq'e : q'.edges = s(v, x) :: q₁.edges := by rw [hq'eq]; rfl
        have hrev_e : q'.reverse.edges = s(v, x) :: q₂.edges := by rw [hrev]; rfl
        rw [Walk.edges_reverse] at hrev_e
        have hlast : q'.edges.getLast (by rw [hq'e]; simp) = s(v, x) := by
          have hrev_head : q'.edges.reverse.head (by rw [hrev_e]; simp) = s(v, x) := by
            simp [hrev_e]
          simpa [List.head_reverse] using hrev_head
        have hq₁ne : q₁.edges ≠ [] := by
          intro hemp
          have : q₁.edges.length = 0 := by rw [hemp]; rfl
          rw [Walk.length_edges] at this; omega
        have hlast1 : s(v, x) ∈ q₁.edges := by
          have hget : q'.edges.getLast (by rw [hq'e]; simp) = q₁.edges.getLast hq₁ne := by
            simp [hq'e, List.getLast_cons hq₁ne]
          rw [hget] at hlast
          rw [← hlast]
          exact List.getLast_mem hq₁ne
        rw [hq'e, List.nodup_cons] at hnodup
        exact hnodup.1 hlast1
      exact ⟨x, y, hxy, hvx, hvy, hx_mem, hy_mem⟩

private lemma k5Subdiv_copy_isAcyclic {m : ℕ} {F : FinGraph}
    (hFm : F.n ≤ m) (c : F.graph.Copy (k5SubdivGraph m)) :
    F.graph.IsAcyclic := by
  intro u p hp
  let q := p.map c.toHom
  have hq : q.IsCycle := hp.map c.injective
  have hq_sub : ∀ x ∈ q.support, x ∈ Set.range c := by
    intro x hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact ⟨v, rfl⟩
  have hex_edge : ∃ a b : K5SubdivVert m,
      (k5SubdivGraph m).Adj a b ∧ a ∈ q.support ∧ b ∈ q.support := by
    cases hqeq : q with
    | nil => exact False.elim (hq.ne_nil hqeq)
    | cons hab p' =>
      rename_i b
      exact ⟨c.toHom u, b, hab, by simp, by simp⟩
  have hex_inr : ∃ (e : K5Edge) (r₀ : Fin (m + 1)), Sum.inr (e, r₀) ∈ q.support := by
    obtain ⟨a, b, hab, ha, hb⟩ := hex_edge
    cases a with
    | inr er => exact ⟨er.1, er.2, ha⟩
    | inl i =>
      cases b with
      | inl j => exact False.elim hab
      | inr er => exact ⟨er.1, er.2, hb⟩
  obtain ⟨e, r₀, hr₀⟩ := hex_inr
  have hstep_up : ∀ (r : ℕ) (hr : r < m),
      Sum.inr (e, ⟨r, by omega⟩) ∈ q.support →
      Sum.inr (e, ⟨r + 1, by omega⟩) ∈ q.support := by
    intro r hr hmem
    obtain ⟨x, y, hxy, hx, hy, hxs, hys⟩ := exists_two_neighbors_on_cycle hq hmem
    have hnb : ∀ z, (k5SubdivGraph m).Adj (Sum.inr (e, ⟨r, by omega⟩)) z →
        z = Sum.inr (e, ⟨r + 1, by omega⟩) ∨
        z = (if h0 : r = 0 then Sum.inl e.1.1 else Sum.inr (e, ⟨r - 1, by omega⟩)) := by
      intro z hz
      cases z with
      | inl i =>
        rcases hz with ⟨rfl, h0⟩ | ⟨rfl, hm⟩
        · dsimp only at h0
          exact Or.inr (by simp [h0])
        · dsimp only at hm; omega
      | inr er' =>
        rcases hz with ⟨rfl, h1 | h2⟩
        · dsimp only at h1
          exact Or.inl (congrArg Sum.inr (Prod.ext rfl (Fin.ext h1.symm)))
        · dsimp only at h2
          refine Or.inr ?_
          have hr0 : r ≠ 0 := by omega
          simp only [hr0, ↓reduceDIte]
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega)))
    rcases hnb x hx with rfl | hx' <;> rcases hnb y hy with rfl | hy'
    · exact (hxy rfl).elim
    · exact hxs
    · exact hys
    · exact (hxy (hx'.trans hy'.symm)).elim
  have hstep_down : ∀ (r : ℕ) (hr : r < m),
      Sum.inr (e, ⟨r + 1, by omega⟩) ∈ q.support →
      Sum.inr (e, ⟨r, by omega⟩) ∈ q.support := by
    intro r hr hmem
    obtain ⟨x, y, hxy, hx, hy, hxs, hys⟩ := exists_two_neighbors_on_cycle hq hmem
    have hnb : ∀ z, (k5SubdivGraph m).Adj (Sum.inr (e, ⟨r + 1, by omega⟩)) z →
        z = Sum.inr (e, ⟨r, by omega⟩) ∨
        z = (if hlast : r + 1 = m then Sum.inl e.1.2 else Sum.inr (e, ⟨r + 2, by omega⟩)) := by
      intro z hz
      cases z with
      | inl i =>
        rcases hz with ⟨rfl, h0⟩ | ⟨rfl, hm⟩
        · dsimp only at h0; omega
        · dsimp only at hm
          exact Or.inr (by simp [hm])
      | inr er' =>
        rcases hz with ⟨rfl, h1 | h2⟩
        · dsimp only at h1
          refine Or.inr ?_
          have hlast : r + 1 ≠ m := by have := er'.2.isLt; omega
          simp only [hlast, ↓reduceDIte]
          exact congrArg Sum.inr (Prod.ext rfl (Fin.ext h1.symm))
        · dsimp only at h2
          exact Or.inl (congrArg Sum.inr (Prod.ext rfl (Fin.ext (by dsimp; omega))))
    rcases hnb x hx with rfl | hx' <;> rcases hnb y hy with rfl | hy'
    · exact (hxy rfl).elim
    · exact hxs
    · exact hys
    · exact (hxy (hx'.trans hy'.symm)).elim
  have hzero : Sum.inr (e, ⟨0, Nat.succ_pos m⟩) ∈ q.support := by
    suffices ∀ k : ℕ, ∀ hk : k < m + 1, Sum.inr (e, ⟨k, hk⟩) ∈ q.support →
        Sum.inr (e, ⟨0, Nat.succ_pos m⟩) ∈ q.support from this r₀.val r₀.isLt hr₀
    intro k
    induction k with
    | zero => intro _ h; exact h
    | succ k ih => intro hk h; exact ih (by omega) (hstep_down k (by omega) h)
  have hall : ∀ r : Fin (m + 1), Sum.inr (e, r) ∈ q.support := by
    intro ⟨r, hr⟩
    induction r with
    | zero => exact hzero
    | succ r ih => exact hstep_up r (by omega) (ih (by omega))
  have hcard : m + 1 ≤ F.n := by
    let g : Fin (m + 1) → Fin F.n := fun r ↦ (hq_sub (Sum.inr (e, r)) (hall r)).choose
    have hginj : Function.Injective g := by
      intro r₁ r₂ heq
      have h1 : c (g r₁) = Sum.inr (e, r₁) := (hq_sub (Sum.inr (e, r₁)) (hall r₁)).choose_spec
      have h2 : c (g r₂) = Sum.inr (e, r₂) := (hq_sub (Sum.inr (e, r₂)) (hall r₂)).choose_spec
      rw [heq] at h1
      exact congrArg Prod.snd (Sum.inr.inj (h1.symm.trans h2))
    simpa using Fintype.card_le_of_injective g hginj
  omega

/-- For every `m : ℕ`, there exists a finite nonempty non-planar graph `H` (the
`(m + 1)`-subdivision of `K₅`) whose subgraphs of order at most `m` are all topologically planar. -/
theorem exists_nonplanar_with_planar_small_subgraphs (m : ℕ) :
    ∃ H : FinGraph, ¬ planarClass H ∧
      ∀ F : FinGraph, F.n ≤ m → Nonempty (F.graph.Copy H.graph) → planarClass F := by
  have hne : Nonempty (K5SubdivVert m) := ⟨Sum.inl 0⟩
  let H := FinGraph.ofSimpleGraph (k5SubdivGraph m)
  have hHiso : H.graph ≃g k5SubdivGraph m := FinGraph.isoOfSimpleGraph _
  refine ⟨H, ?_, fun F hFm ⟨c⟩ ↦ ?_⟩
  · rw [planarClass_iff]
    intro hP
    exact (hHiso.isTopologicallyPlanar_iff.mp hP).not_isTopologicalMinor_completeGraph_fin5
      (k5Subdiv_isTopologicalMinor m)
  · rw [planarClass_iff]
    exact isTopologicallyPlanar_of_isAcyclic
      (k5Subdiv_copy_isAcyclic hFm (hHiso.toCopy.comp c))

end K5Subdivision

end Papers.lipics_mfcs_2022_32
