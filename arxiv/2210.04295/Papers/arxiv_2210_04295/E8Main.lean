module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04295.E8Spectrum
public import Papers.arxiv_2210_04295.GegenbauerDesign

/-!
# Absolute Minima of Potentials for the $E_8$ Configuration (Theorem 3.5)

Applies the general Gegenbauer linear-programming potential theorem (`GegenbauerDesign`) together
with the Table 1 index inclusion, Lemma 7.1 dot-product characterization, and sum-of-squares
bound (`E8Spectrum`) to deduce Borodachov Theorem 3.5 (`E_8main`) for $\overline{\omega}_{240}
\subset S^7$ and its dual configuration $\overline{\omega}_{2160} \subset S^7$.

## Source correspondence

* `main.tex` (`arXiv:2210.04295v1`):
  - `main.tex:277-283, 716-728`: Theorem 3.5 (`E_8main`) and its proof.
-/

public section

noncomputable section

open Finset Quadrature
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2210_04295

/-- **Theorem 3.5 (`E_8main`)**: for $f : [-1, 1] \to (-\infty, \infty]$ continuous on $[-1, 1)$
with $\lim_{t \to 1^-} f(t) = f(1)$, differentiable $10$ times on $(-1, 1)$ with $f^{(8)},
f^{(9)}, f^{(10)} \ge 0$ on $(-1, 1)$, the potential $p_f(\cdot, \overline{\omega}_{240})$
over $S^7$ attains its absolute minimum at every $x^\ast \in \overline{\omega}_{2160}$. If in
addition $f^{(10)} > 0$ on $(-1, 1)$, the absolute minimum over $S^7$ is attained only at points
of $\overline{\omega}_{2160}$. -/
theorem e8_abs_min_potential {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥)
    (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)))
    (hf_diff : ∀ j < 10,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hf_d8 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 8 (fun v ↦ (f v).toReal) u)
    (hf_d9 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 9 (fun v ↦ (f v).toReal) u)
    (hf_d10 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 10 (fun v ↦ (f v).toReal) u) :
    (∀ xstar ∈ e8DualSet,
      (∀ x : UnitSphere 7, potentialFinset f xstar e8Set ≤ potentialFinset f x e8Set) ∧
        (⨅ x : UnitSphere 7, potentialFinset f x e8Set) = potentialFinset f xstar e8Set) ∧
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 10 (fun v ↦ (f v).toReal) u) →
      ∀ x : UnitSphere 7,
        (∀ y : UnitSphere 7, potentialFinset f x e8Set ≤ potentialFinset f y e8Set) →
          x ∈ e8DualSet) := by
  have hidx : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * 5 → n ≠ 2 * 5 - 2 → n ∈ indexSetFinset 7 e8Set := by
    intro n h1 h2 hne
    refine indexSetFinset_e8Set_table1 ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hsum2 :
      (∑ i : Fin 5, e8DualDotNodes i ^ 2) - 2 * (∑ i : Fin 5, e8DualDotNodes i) ^ 2 <
        ((5 : ℝ) * (2 * (5 : ℝ) - 1)) / (4 * (5 : ℝ) + (7 : ℝ) - 3) := by
    rw [sum_e8DualDotNodes_eq_zero]
    norm_num
    exact sum_e8DualDotNodes_sumsq
  exact abs_min_potential_of_indexSetFinset (d := 7) (m := 5) (by decide) (by decide) e8Set
    hidx e8DualDotNodes_strictMono e8DualDotNodes_mem_Ioo sum_e8DualDotNodes_lt hsum2
    (D := (e8DualSet : Set (UnitSphere 7)))
    (fun x ↦ (dotProductSetFinset_e8Set_subset_range_iff x).symm)
    e8DualSet_nonempty hf_bot hf_top hf_cont hf_tend hf_diff hf_d8 hf_d9 hf_d10

/-- Strict-uniqueness characterization for **Theorem 3.5 (`E_8main`)**: when $f^{(10)} > 0$ on
$(-1, 1)$, a point $x \in S^7$ minimizes $p_f(\cdot, \overline{\omega}_{240})$ over $S^7$ if and
only if $x \in \overline{\omega}_{2160}$. -/
theorem e8_abs_min_potential_strict {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥)
    (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)))
    (hf_diff : ∀ j < 10,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hf_d8 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 8 (fun v ↦ (f v).toReal) u)
    (hf_d9 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 9 (fun v ↦ (f v).toReal) u)
    (hf_strict : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 10 (fun v ↦ (f v).toReal) u)
    (x : UnitSphere 7) :
    (∀ y : UnitSphere 7, potentialFinset f x e8Set ≤ potentialFinset f y e8Set) ↔
      x ∈ e8DualSet := by
  have hmain := e8_abs_min_potential hf_bot hf_top hf_cont hf_tend hf_diff hf_d8 hf_d9
    (fun u hu ↦ (hf_strict u hu).le)
  exact ⟨hmain.2 hf_strict x, fun hx ↦ (hmain.1 x hx).1⟩

/-- Real-valued corollary of **Theorem 3.5 (`E_8main`)**: for $g : [-1, 1] \to \mathbb{R}$
continuous on $[-1, 1]$, $10$-times differentiable on $(-1, 1)$ with $g^{(8)}, g^{(9)}, g^{(10)}
\ge 0$ on $(-1, 1)$, the real potential $\sum_{y \in \overline{\omega}_{240}} g(x \cdot y)$
attains its minimum over $S^7$ at every $x^\ast \in \overline{\omega}_{2160}$, and only on
$\overline{\omega}_{2160}$ if $g^{(10)} > 0$ on $(-1, 1)$. -/
theorem e8_abs_min_potential_real {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg_diff : ∀ j < 10, DifferentiableOn ℝ (iteratedDeriv j g) (Set.Ioo (-1 : ℝ) 1))
    (hg_d8 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 8 g u)
    (hg_d9 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 9 g u)
    (hg_d10 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 10 g u) :
    (∀ xstar ∈ e8DualSet, ∀ x : UnitSphere 7,
      ∑ y ∈ e8Set, g ⟪(xstar : EuclideanSpace ℝ (Fin 8)), (y : EuclideanSpace ℝ (Fin 8))⟫ ≤
        ∑ y ∈ e8Set, g ⟪(x : EuclideanSpace ℝ (Fin 8)), (y : EuclideanSpace ℝ (Fin 8))⟫) ∧
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 10 g u) →
      ∀ x : UnitSphere 7,
        (∀ y : UnitSphere 7,
          ∑ z ∈ e8Set, g ⟪(x : EuclideanSpace ℝ (Fin 8)), (z : EuclideanSpace ℝ (Fin 8))⟫ ≤
            ∑ z ∈ e8Set, g ⟪(y : EuclideanSpace ℝ (Fin 8)), (z : EuclideanSpace ℝ (Fin 8))⟫) →
        x ∈ e8DualSet) := by
  let f : ℝ → EReal := fun u ↦ (g u : EReal)
  have hf_coe : Continuous (fun r : ℝ ↦ (r : EReal)) := EReal.continuous_coe_iff.mpr continuous_id
  have hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1) :=
    hf_coe.comp_continuousOn (hg_cont.mono Set.Ico_subset_Icc_self)
  have hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) := by
    have hmem : Set.Icc (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
      Filter.mem_of_superset
        (Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1)))
          self_mem_nhdsWithin)
        Set.Ioo_subset_Icc_self
    have hg_tend : Filter.Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 (g 1)) :=
      (hg_cont 1 (by norm_num)).mono_left (nhdsWithin_le_of_mem hmem)
    exact hf_coe.continuousAt.tendsto.comp hg_tend
  have htoReal : (fun u : ℝ ↦ (f u).toReal) = g := by
    funext u; exact EReal.toReal_coe (g u)
  have hpot (u : UnitSphere 7) : potentialFinset f u e8Set =
      ((∑ y ∈ e8Set, g ⟪(u : EuclideanSpace ℝ (Fin 8)), (y : EuclideanSpace ℝ (Fin 8))⟫ : ℝ) :
        EReal) := by
    rw [potentialFinset_def, EReal.coe_finsetSum]
  have hmain := e8_abs_min_potential (f := f)
    (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _)
    hf_cont hf_tend (htoReal ▸ hg_diff) (htoReal ▸ hg_d8) (htoReal ▸ hg_d9) (htoReal ▸ hg_d10)
  refine ⟨fun xstar hx x ↦ ?_, fun hstrict x hx_min ↦ ?_⟩
  · have hle := (hmain.1 xstar hx).1 x
    rw [hpot xstar, hpot x, EReal.coe_le_coe_iff] at hle
    exact hle
  · refine hmain.2 (htoReal ▸ hstrict) x fun y ↦ ?_
    rw [hpot x, hpot y, EReal.coe_le_coe_iff]
    exact hx_min y

/-- **Table 1** (`main.tex:301`): $\overline{\omega}_{240}$ is a spherical $7$-design and not a
spherical $8$-design. -/
theorem e8Set_isSphericalDesign_seven {N : ℕ} (e : Fin N ≃ e8Set) :
    IsSphericalDesign 7 7 (fun i ↦ (e i).1) ∧ ¬ IsSphericalDesign 7 8 (fun i ↦ (e i).1) := by
  have hN : N = 240 := by simpa using Fintype.card_congr e
  subst hN
  rw [isSphericalDesign_iff_Icc_subset_indexSet (by omega) (by omega),
    isSphericalDesign_iff_Icc_subset_indexSet (by omega) (by omega),
    ← indexSetFinset_eq_indexSet e8Set e]
  refine ⟨fun n ⟨h1, h7⟩ ↦ indexSetFinset_e8Set_table1 (by interval_cases n <;> simp),
    fun hsub ↦ eight_not_mem_indexSetFinset_e8Set (hsub ⟨by omega, by omega⟩)⟩

end Papers.arxiv_2210_04295
