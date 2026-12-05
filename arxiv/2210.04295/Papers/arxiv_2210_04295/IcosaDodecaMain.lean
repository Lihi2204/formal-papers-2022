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

public import Papers.arxiv_2210_04295.GegenbauerDesign
public import Papers.arxiv_2210_04295.IcosaDodeca

/-!
# Absolute Minima of Potentials for Icosahedron and Dodecahedron (Theorems 3.3 & 3.4)

Applies the general Gegenbauer linear-programming potential theorem (`GegenbauerDesign`) together
with the Table 1 index inclusions, Lemmas 5.2 and 6.2 dot-product characterizations, and
sum-of-squares bound (`IcosaDodeca`) to deduce Borodachov Theorems 3.3 (`icosahedron`) and 3.4
(`dodecahedron`) on $S^2$.

## Source correspondence

* `main.tex` (`arXiv:2210.04295v1`):
  - `main.tex:237-243, 612-623`: Theorem 3.3 (`icosahedron`) and its proof.
  - `main.tex:247-253, 670-681`: Theorem 3.4 (`dodecahedron`) and its proof.
-/

public section

noncomputable section

open Finset Quadrature
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2210_04295

private lemma abs_min_real_lift (S D : Finset (UnitSphere 2))
    (hmain : ∀ {f : ℝ → EReal},
      (∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥) →
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤) →
      ContinuousOn f (Set.Ico (-1 : ℝ) 1) →
      Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)) →
      (∀ j < 8, DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1)) →
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 6 (fun v ↦ (f v).toReal) u) →
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 7 (fun v ↦ (f v).toReal) u) →
      (∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 8 (fun v ↦ (f v).toReal) u) →
      (∀ xstar ∈ D,
        (∀ x : UnitSphere 2, potentialFinset f xstar S ≤ potentialFinset f x S) ∧
          (⨅ x : UnitSphere 2, potentialFinset f x S) = potentialFinset f xstar S) ∧
      ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 8 (fun v ↦ (f v).toReal) u) →
        ∀ x : UnitSphere 2,
          (∀ y : UnitSphere 2, potentialFinset f x S ≤ potentialFinset f y S) → x ∈ D))
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg_diff : ∀ j < 8, DifferentiableOn ℝ (iteratedDeriv j g) (Set.Ioo (-1 : ℝ) 1))
    (hg_d6 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 6 g u)
    (hg_d7 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 7 g u)
    (hg_d8 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 8 g u) :
    (∀ xstar ∈ D, ∀ x : UnitSphere 2,
      ∑ y ∈ S, g ⟪(xstar : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ ≤
        ∑ y ∈ S, g ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫) ∧
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 8 g u) →
      ∀ x : UnitSphere 2,
        (∀ y : UnitSphere 2,
          ∑ z ∈ S, g ⟪(x : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫ ≤
            ∑ z ∈ S, g ⟪(y : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫) →
        x ∈ D) := by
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
  have hpot (u : UnitSphere 2) : potentialFinset f u S =
      ((∑ y ∈ S, g ⟪(u : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ : ℝ) :
        EReal) := by
    rw [potentialFinset_def, EReal.coe_finsetSum]
  have hres := hmain (fun _ _ ↦ EReal.coe_ne_bot _) (fun _ _ ↦ EReal.coe_ne_top _)
    hf_cont hf_tend (htoReal ▸ hg_diff) (htoReal ▸ hg_d6) (htoReal ▸ hg_d7) (htoReal ▸ hg_d8)
  refine ⟨fun xstar hx x ↦ ?_, fun hstrict x hx_min ↦ ?_⟩
  · have hle := (hres.1 xstar hx).1 x
    rw [hpot xstar, hpot x, EReal.coe_le_coe_iff] at hle
    exact hle
  · refine hres.2 (htoReal ▸ hstrict) x fun y ↦ ?_
    rw [hpot x, hpot y, EReal.coe_le_coe_iff]
    exact hx_min y

/-- **Theorem 3.3 (`icosahedron`)**: for $f : [-1, 1] \to (-\infty, \infty]$ continuous on
$[-1, 1)$ with $\lim_{t \to 1^-} f(t) = f(1)$, differentiable $8$ times on $(-1, 1)$ with
$f^{(6)}, f^{(7)}, f^{(8)} \ge 0$ on $(-1, 1)$, the potential $p_f(\cdot; \overline{\omega}_{12})$
over $S^2$ attains its absolute minimum at every $x^\ast \in \overline{\omega}_{20}$. If in
addition $f^{(8)} > 0$ on $(-1, 1)$, the absolute minimum over $S^2$ is attained only at points
of $\overline{\omega}_{20}$. -/
theorem icosahedron_abs_min_potential {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥)
    (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)))
    (hf_diff : ∀ j < 8,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hf_d6 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 6 (fun v ↦ (f v).toReal) u)
    (hf_d7 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 7 (fun v ↦ (f v).toReal) u)
    (hf_d8 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 8 (fun v ↦ (f v).toReal) u) :
    (∀ xstar ∈ dodecahedronSet,
      (∀ x : UnitSphere 2,
        potentialFinset f xstar icosahedronSet ≤ potentialFinset f x icosahedronSet) ∧
      (⨅ x : UnitSphere 2, potentialFinset f x icosahedronSet) =
        potentialFinset f xstar icosahedronSet) ∧
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 8 (fun v ↦ (f v).toReal) u) →
      ∀ x : UnitSphere 2,
        (∀ y : UnitSphere 2,
          potentialFinset f x icosahedronSet ≤ potentialFinset f y icosahedronSet) →
        x ∈ dodecahedronSet) :=
  abs_min_potential_of_indexSetFinset (d := 2) (m := 4) (by decide) (by decide) icosahedronSet
    (fun _ h1 h8 h6 ↦ icosahedronSet_indexSetFinset_of_le_eight h1 h8 h6)
    icoDodecaDotNodes_strictMono icoDodecaDotNodes_mem_Ioo sum_icoDodecaDotNodes_lt
    sum_icoDodecaDotNodes_sumsq_lt (D := (dodecahedronSet : Set (UnitSphere 2)))
    (fun x ↦ (dotProductSetFinset_icosahedronSet_subset_iff x).symm)
    dodecahedronSet_nonempty hf_bot hf_top hf_cont hf_tend hf_diff hf_d6 hf_d7 hf_d8

/-- Strict-uniqueness characterization for **Theorem 3.3 (`icosahedron`)**: when $f^{(8)} > 0$ on
$(-1, 1)$, a point $x \in S^2$ minimizes $p_f(\cdot; \overline{\omega}_{12})$ over $S^2$ if and
only if $x \in \overline{\omega}_{20}$. -/
theorem icosahedron_abs_min_potential_strict {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥)
    (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)))
    (hf_diff : ∀ j < 8,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hf_d6 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 6 (fun v ↦ (f v).toReal) u)
    (hf_d7 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 7 (fun v ↦ (f v).toReal) u)
    (hf_strict : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 8 (fun v ↦ (f v).toReal) u)
    (x : UnitSphere 2) :
    (∀ y : UnitSphere 2,
      potentialFinset f x icosahedronSet ≤ potentialFinset f y icosahedronSet) ↔
      x ∈ dodecahedronSet := by
  have hmain := icosahedron_abs_min_potential hf_bot hf_top hf_cont hf_tend hf_diff hf_d6 hf_d7
    (fun u hu ↦ (hf_strict u hu).le)
  exact ⟨hmain.2 hf_strict x, fun hx ↦ (hmain.1 x hx).1⟩

/-- Real-valued corollary of **Theorem 3.3 (`icosahedron`)**: for $g : [-1, 1] \to \mathbb{R}$
continuous on $[-1, 1]$, $8$-times differentiable on $(-1, 1)$ with $g^{(6)}, g^{(7)}, g^{(8)}
\ge 0$ on $(-1, 1)$, the real potential $\sum_{y \in \overline{\omega}_{12}} g(x \cdot y)$
attains its minimum over $S^2$ at every $x^\ast \in \overline{\omega}_{20}$, and only on
$\overline{\omega}_{20}$ if $g^{(8)} > 0$ on $(-1, 1)$. -/
theorem icosahedron_abs_min_potential_real {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg_diff : ∀ j < 8, DifferentiableOn ℝ (iteratedDeriv j g) (Set.Ioo (-1 : ℝ) 1))
    (hg_d6 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 6 g u)
    (hg_d7 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 7 g u)
    (hg_d8 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 8 g u) :
    (∀ xstar ∈ dodecahedronSet, ∀ x : UnitSphere 2,
      ∑ y ∈ icosahedronSet,
        g ⟪(xstar : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ ≤
      ∑ y ∈ icosahedronSet,
        g ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫) ∧
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 8 g u) →
      ∀ x : UnitSphere 2,
        (∀ y : UnitSphere 2,
          ∑ z ∈ icosahedronSet,
            g ⟪(x : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫ ≤
          ∑ z ∈ icosahedronSet,
            g ⟪(y : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫) →
        x ∈ dodecahedronSet) :=
  abs_min_real_lift icosahedronSet dodecahedronSet icosahedron_abs_min_potential
    hg_cont hg_diff hg_d6 hg_d7 hg_d8

/-- **Theorem 3.4 (`dodecahedron`)**: for $f : [-1, 1] \to (-\infty, \infty]$ continuous on
$[-1, 1)$ with $\lim_{t \to 1^-} f(t) = f(1)$, differentiable $8$ times on $(-1, 1)$ with
$f^{(6)}, f^{(7)}, f^{(8)} \ge 0$ on $(-1, 1)$, the potential $p_f(\cdot; \overline{\omega}_{20})$
over $S^2$ attains its absolute minimum at every $x^\ast \in \overline{\omega}_{12}$. If in
addition $f^{(8)} > 0$ on $(-1, 1)$, the absolute minimum over $S^2$ is attained only at points
of $\overline{\omega}_{12}$. -/
theorem dodecahedron_abs_min_potential {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥)
    (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)))
    (hf_diff : ∀ j < 8,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hf_d6 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 6 (fun v ↦ (f v).toReal) u)
    (hf_d7 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 7 (fun v ↦ (f v).toReal) u)
    (hf_d8 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 8 (fun v ↦ (f v).toReal) u) :
    (∀ xstar ∈ icosahedronSet,
      (∀ x : UnitSphere 2,
        potentialFinset f xstar dodecahedronSet ≤ potentialFinset f x dodecahedronSet) ∧
      (⨅ x : UnitSphere 2, potentialFinset f x dodecahedronSet) =
        potentialFinset f xstar dodecahedronSet) ∧
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 8 (fun v ↦ (f v).toReal) u) →
      ∀ x : UnitSphere 2,
        (∀ y : UnitSphere 2,
          potentialFinset f x dodecahedronSet ≤ potentialFinset f y dodecahedronSet) →
        x ∈ icosahedronSet) :=
  abs_min_potential_of_indexSetFinset (d := 2) (m := 4) (by decide) (by decide) dodecahedronSet
    (fun _ h1 h8 h6 ↦ dodecahedronSet_indexSetFinset_of_le_eight h1 h8 h6)
    icoDodecaDotNodes_strictMono icoDodecaDotNodes_mem_Ioo sum_icoDodecaDotNodes_lt
    sum_icoDodecaDotNodes_sumsq_lt (D := (icosahedronSet : Set (UnitSphere 2)))
    (fun x ↦ (dotProductSetFinset_dodecahedronSet_subset_iff x).symm)
    icosahedronSet_nonempty hf_bot hf_top hf_cont hf_tend hf_diff hf_d6 hf_d7 hf_d8

/-- Strict-uniqueness characterization for **Theorem 3.4 (`dodecahedron`)**: when $f^{(8)} > 0$ on
$(-1, 1)$, a point $x \in S^2$ minimizes $p_f(\cdot; \overline{\omega}_{20})$ over $S^2$ if and
only if $x \in \overline{\omega}_{12}$. -/
theorem dodecahedron_abs_min_potential_strict {f : ℝ → EReal}
    (hf_bot : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≠ ⊥)
    (hf_top : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, f u ≠ ⊤)
    (hf_cont : ContinuousOn f (Set.Ico (-1 : ℝ) 1))
    (hf_tend : Filter.Tendsto f (𝓝[<] (1 : ℝ)) (𝓝 (f 1)))
    (hf_diff : ∀ j < 8,
      DifferentiableOn ℝ (iteratedDeriv j (fun u ↦ (f u).toReal)) (Set.Ioo (-1 : ℝ) 1))
    (hf_d6 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 6 (fun v ↦ (f v).toReal) u)
    (hf_d7 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 7 (fun v ↦ (f v).toReal) u)
    (hf_strict : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 8 (fun v ↦ (f v).toReal) u)
    (x : UnitSphere 2) :
    (∀ y : UnitSphere 2,
      potentialFinset f x dodecahedronSet ≤ potentialFinset f y dodecahedronSet) ↔
      x ∈ icosahedronSet := by
  have hmain := dodecahedron_abs_min_potential hf_bot hf_top hf_cont hf_tend hf_diff hf_d6 hf_d7
    (fun u hu ↦ (hf_strict u hu).le)
  exact ⟨hmain.2 hf_strict x, fun hx ↦ (hmain.1 x hx).1⟩

/-- Real-valued corollary of **Theorem 3.4 (`dodecahedron`)**: for $g : [-1, 1] \to \mathbb{R}$
continuous on $[-1, 1]$, $8$-times differentiable on $(-1, 1)$ with $g^{(6)}, g^{(7)}, g^{(8)}
\ge 0$ on $(-1, 1)$, the real potential $\sum_{y \in \overline{\omega}_{20}} g(x \cdot y)$
attains its minimum over $S^2$ at every $x^\ast \in \overline{\omega}_{12}$, and only on
$\overline{\omega}_{12}$ if $g^{(8)} > 0$ on $(-1, 1)$. -/
theorem dodecahedron_abs_min_potential_real {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 1))
    (hg_diff : ∀ j < 8, DifferentiableOn ℝ (iteratedDeriv j g) (Set.Ioo (-1 : ℝ) 1))
    (hg_d6 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 6 g u)
    (hg_d7 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 7 g u)
    (hg_d8 : ∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ iteratedDeriv 8 g u) :
    (∀ xstar ∈ icosahedronSet, ∀ x : UnitSphere 2,
      ∑ y ∈ dodecahedronSet,
        g ⟪(xstar : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ ≤
      ∑ y ∈ dodecahedronSet,
        g ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫) ∧
    ((∀ u ∈ Set.Ioo (-1 : ℝ) 1, 0 < iteratedDeriv 8 g u) →
      ∀ x : UnitSphere 2,
        (∀ y : UnitSphere 2,
          ∑ z ∈ dodecahedronSet,
            g ⟪(x : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫ ≤
          ∑ z ∈ dodecahedronSet,
            g ⟪(y : EuclideanSpace ℝ (Fin 3)), (z : EuclideanSpace ℝ (Fin 3))⟫) →
        x ∈ icosahedronSet) :=
  abs_min_real_lift dodecahedronSet icosahedronSet dodecahedron_abs_min_potential
    hg_cont hg_diff hg_d6 hg_d7 hg_d8

end Papers.arxiv_2210_04295
