module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Min-Max Polarization
   for Certain Classes of Sharp Configurations on the Sphere", arXiv:2203.13756,
   https://arxiv.org/abs/2203.13756, DOI: https://doi.org/10.1007/s00365-023-09661-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13756.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Continuous
import Papers.arxiv_2203_13756.DesignBounds
import Papers.arxiv_2203_13756.HermiteInterp

/-!
# Global Maxima of Potentials for Strongly Sharp and Antipodal Sharp Configurations

Formalizes Section 2, Theorems 2.3 and 2.4, and their
Section 4 proofs from Borodachov (2023):

1. **Theorem 2.3**:
   For $m, d \ge 1$, a strongly $m$-sharp configuration $\omega_N \subset S^d$, and a potential
   $f : [0, 4] \to \mathbb{R}$ continuous on $[0, 4]$ and $(2m - 1)$-times differentiable on
   $(0, 4)$ with $f^{(2m-1)}$ concave on $(0, 4)$, the potential $p_f(\cdot, \omega_N)$ attains its
   global maximum over $S^d$ at every point of $\omega_N$. When $f^{(2m-1)}$ is strictly concave
   on $(0, 4)$, the global maximizers on $S^d$ are precisely the points of $\omega_N$.
2. **Theorem 2.4**:
   For $m, d \ge 1$, an antipodal $m$-sharp configuration $\omega_N \subset S^d$, and a potential
   $f : [0, 4] \to \mathbb{R}$ continuous on $[0, 4]$ and $(2m - 2)$-times differentiable on
   $(0, 4)$ with $f^{(2m-2)}$ convex on $(0, 4)$, the potential $p_f(\cdot, \omega_N)$ attains its
   global maximum over $S^d$ at every point of $\omega_N$. When $f^{(2m-2)}$ is strictly convex on
   $(0, 4)$, the global maximizers on $S^d$ are precisely the points of $\omega_N$.

## Main declarations

* `Papers.arxiv_2203_13756.isMaxOn_spherePotential_of_isStronglySharpConfig`
* `Papers.arxiv_2203_13756.eq_maxSpherePotential_iff_mem_range_of_isStronglySharpConfig`
* `Papers.arxiv_2203_13756.isMaxOn_spherePotential_of_isAntipodal_isSharpConfig`
* `Papers.arxiv_2203_13756.eq_maxSpherePotential_iff_mem_range_of_isAntipodal_isSharpConfig`

## Source correspondence

* `main.tex` (`arXiv:2203.13756v1`):
  * Section 2, Theorem 2.3: `isMaxOn_spherePotential_of_isStronglySharpConfig`,
    `eq_maxSpherePotential_iff_mem_range_of_isStronglySharpConfig`.
  * Section 2, Theorem 2.4:
    `isMaxOn_spherePotential_of_isAntipodal_isSharpConfig`,
    `eq_maxSpherePotential_iff_mem_range_of_isAntipodal_isSharpConfig`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset Filter Metric Polynomial Quadrature Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2203_13756

/-! ### 1. Regularity and Convexity Transfer Under $t \mapsto f(2 - 2t)$ -/

private def chordalFromInner (t : ℝ) : ℝ :=
  2 - 2 * t

private lemma chordalFromInner_mapsTo_Icc :
    MapsTo chordalFromInner (Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 4) := fun _ ht ↦
  ⟨by dsimp [chordalFromInner]; linarith [ht.2], by dsimp [chordalFromInner]; linarith [ht.1]⟩

private lemma chordalFromInner_mapsTo_Ioo :
    MapsTo chordalFromInner (Ioo (-1 : ℝ) 1) (Ioo (0 : ℝ) 4) := fun _ ht ↦
  ⟨by dsimp [chordalFromInner]; linarith [ht.2], by dsimp [chordalFromInner]; linarith [ht.1]⟩

private lemma contDiff_chordalFromInner (n : WithTop ℕ∞) :
    ContDiff ℝ n chordalFromInner := by
  unfold chordalFromInner
  fun_prop

private lemma contDiffOn_Ioo_of_iteratedDeriv :
    ∀ (k : ℕ) {f : ℝ → ℝ},
      (∀ r < k, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4)) →
      ContinuousOn (iteratedDeriv k f) (Ioo (0 : ℝ) 4) →
      ContDiffOn ℝ k f (Ioo (0 : ℝ) 4)
  | 0, _, _, hcont => contDiffOn_zero.mpr (by simpa using hcont)
  | k + 1, f, hdiff, hcont => by
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨by simpa using hdiff 0 (Nat.zero_lt_succ k), fun htop ↦ by simp at htop, ?_⟩
    have hdiff' : ∀ r < k, DifferentiableOn ℝ (iteratedDeriv r (deriv f)) (Ioo (0 : ℝ) 4) := by
      intro r hr
      have h := hdiff (r + 1) (Nat.succ_lt_succ hr)
      simpa [iteratedDeriv_succ'] using h
    have hcont' : ContinuousOn (iteratedDeriv k (deriv f)) (Ioo (0 : ℝ) 4) := by
      simpa [iteratedDeriv_succ'] using hcont
    exact contDiffOn_Ioo_of_iteratedDeriv k hdiff' hcont'

private lemma iteratedDeriv_comp_chordalFromInner :
    ∀ (k : ℕ) {f : ℝ → ℝ},
      (∀ r < k, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4)) →
      ∀ t ∈ Ioo (-1 : ℝ) 1,
        iteratedDeriv k (fun u ↦ f (2 - 2 * u)) t =
          (-2 : ℝ) ^ k * iteratedDeriv k f (2 - 2 * t)
  | 0, _, _, _, _ => by simp
  | k + 1, f, hdiff, t, ht => by
    have hev : (fun u ↦ iteratedDeriv k (fun v ↦ f (2 - 2 * v)) u) =ᶠ[𝓝 t]
        fun u ↦ (-2 : ℝ) ^ k * iteratedDeriv k f (2 - 2 * u) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      exact iteratedDeriv_comp_chordalFromInner k (fun r hr ↦ hdiff r (Nat.lt_succ_of_lt hr)) u hu
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiff_dk : DifferentiableAt ℝ (iteratedDeriv k f) (2 - 2 * t) :=
      (hdiff k (Nat.lt_succ_self k)).differentiableAt
        (isOpen_Ioo.mem_nhds (chordalFromInner_mapsTo_Ioo ht))
    have hdiff_aff : HasDerivAt (fun u : ℝ ↦ 2 - 2 * u) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).const_sub (2 : ℝ)
    have hcomp : HasDerivAt (fun u : ℝ ↦ (-2 : ℝ) ^ k * iteratedDeriv k f (2 - 2 * u))
        ((-2 : ℝ) ^ k * (deriv (iteratedDeriv k f) (2 - 2 * t) * (-2))) t :=
      (hdiff_dk.hasDerivAt.comp t hdiff_aff).const_mul ((-2 : ℝ) ^ k)
    rw [hcomp.deriv, ← iteratedDeriv_succ, pow_succ]
    ring

private lemma convexOn_comp_chordalFromInner {h : ℝ → ℝ}
    (hh : ConvexOn ℝ (Ioo (0 : ℝ) 4) h) :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun t ↦ h (2 - 2 * t)) := by
  refine ⟨convex_Ioo (-1) 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  dsimp only
  have haff : 2 - 2 * (a • x + b • y) = a • (2 - 2 * x) + b • (2 - 2 * y) := by
    simp only [smul_eq_mul]
    calc
      2 - 2 * (a * x + b * y) = (a + b) * 2 - 2 * (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (2 - 2 * x) + b * (2 - 2 * y) := by ring
  rw [haff]
  exact hh.2 (chordalFromInner_mapsTo_Ioo hx) (chordalFromInner_mapsTo_Ioo hy) ha hb hab

private lemma strictConvexOn_comp_chordalFromInner {h : ℝ → ℝ}
    (hh : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) h) :
    StrictConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun t ↦ h (2 - 2 * t)) := by
  refine ⟨convex_Ioo (-1) 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  dsimp only
  have haff : 2 - 2 * (a • x + b • y) = a • (2 - 2 * x) + b • (2 - 2 * y) := by
    simp only [smul_eq_mul]
    calc
      2 - 2 * (a * x + b * y) = (a + b) * 2 - 2 * (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (2 - 2 * x) + b * (2 - 2 * y) := by ring
  rw [haff]
  exact hh.2 (chordalFromInner_mapsTo_Ioo hx) (chordalFromInner_mapsTo_Ioo hy)
    (fun heq ↦ by dsimp [chordalFromInner] at heq; apply hxy; linarith) ha hb hab

private lemma strictConvexOn_const_mul {s : Set ℝ} {ϕ : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hϕ : StrictConvexOn ℝ s ϕ) :
    StrictConvexOn ℝ s (fun t ↦ c * ϕ t) := by
  refine ⟨hϕ.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h := hϕ.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h
  nlinarith

private lemma odd_deriv_concave_to_g_convex {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf_diff : ∀ r < 2 * m - 1, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 1) f)) :
    ContDiffOn ℝ (2 * m - 1) (fun t ↦ f (2 - 2 * t)) (Ioo (-1 : ℝ) 1) ∧
      ConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv (2 * m - 1) (fun t ↦ f (2 - 2 * t))) ∧
      (StrictConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 1) f) →
        StrictConvexOn ℝ (Ioo (-1 : ℝ) 1)
          (iteratedDeriv (2 * m - 1) (fun t ↦ f (2 - 2 * t)))) := by
  let L := 2 * m - 1
  have hneg_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (fun x ↦ -iteratedDeriv L f x) := hf_conc.neg
  have hcont_L : ContinuousOn (iteratedDeriv L f) (Ioo (0 : ℝ) 4) := by
    simpa using (hneg_conv.continuousOn isOpen_Ioo).neg
  have hcd_f : ContDiffOn ℝ L f (Ioo (0 : ℝ) 4) :=
    contDiffOn_Ioo_of_iteratedDeriv L hf_diff hcont_L
  have hcd_g : ContDiffOn ℝ L (fun t ↦ f (2 - 2 * t)) (Ioo (-1 : ℝ) 1) :=
    hcd_f.comp (contDiff_chordalFromInner _).contDiffOn chordalFromInner_mapsTo_Ioo
  have hodd : Odd L := ⟨m - 1, by dsimp [L]; omega⟩
  have hpow_neg : (-2 : ℝ) ^ L = -((2 : ℝ) ^ L) := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, hodd.neg_pow]
  have hid : ∀ t ∈ Ioo (-1 : ℝ) 1,
      iteratedDeriv L (fun u ↦ f (2 - 2 * u)) t =
        (2 : ℝ) ^ L * (-iteratedDeriv L f (2 - 2 * t)) := by
    intro t ht
    rw [iteratedDeriv_comp_chordalFromInner L hf_diff t ht, hpow_neg]
    ring
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hcomp_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun t ↦ -iteratedDeriv L f (2 - 2 * t)) :=
    convexOn_comp_chordalFromInner hneg_conv
  have hg_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv L (fun t ↦ f (2 - 2 * t))) :=
    (hcomp_conv.smul hc_pos.le).congr fun t ht ↦ (hid t ht).symm
  refine ⟨hcd_g, hg_conv, fun hsconc ↦ ?_⟩
  have hsconv_comp : StrictConvexOn ℝ (Ioo (-1 : ℝ) 1)
      (fun t ↦ -iteratedDeriv L f (2 - 2 * t)) :=
    strictConvexOn_comp_chordalFromInner hsconc.neg
  exact (strictConvexOn_const_mul hc_pos hsconv_comp).congr fun t ht ↦ (hid t ht).symm

private lemma even_deriv_convex_to_g_convex {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hf_diff : ∀ r < 2 * m - 2, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 2) f)) :
    ContDiffOn ℝ (2 * m - 2) (fun t ↦ f (2 - 2 * t)) (Ioo (-1 : ℝ) 1) ∧
      ConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv (2 * m - 2) (fun t ↦ f (2 - 2 * t))) ∧
      (StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 2) f) →
        StrictConvexOn ℝ (Ioo (-1 : ℝ) 1)
          (iteratedDeriv (2 * m - 2) (fun t ↦ f (2 - 2 * t)))) := by
  let L := 2 * m - 2
  have hcont_L : ContinuousOn (iteratedDeriv L f) (Ioo (0 : ℝ) 4) :=
    hf_conv.continuousOn isOpen_Ioo
  have hcd_f : ContDiffOn ℝ L f (Ioo (0 : ℝ) 4) :=
    contDiffOn_Ioo_of_iteratedDeriv L hf_diff hcont_L
  have hcd_g : ContDiffOn ℝ L (fun t ↦ f (2 - 2 * t)) (Ioo (-1 : ℝ) 1) :=
    hcd_f.comp (contDiff_chordalFromInner _).contDiffOn chordalFromInner_mapsTo_Ioo
  have heven : Even L := ⟨m - 1, by dsimp [L]; omega⟩
  have hpow_pos : (-2 : ℝ) ^ L = (2 : ℝ) ^ L := by
    rw [show (-2 : ℝ) = -(2 : ℝ) by ring, heven.neg_pow]
  have hid : ∀ t ∈ Ioo (-1 : ℝ) 1,
      iteratedDeriv L (fun u ↦ f (2 - 2 * u)) t =
        (2 : ℝ) ^ L * iteratedDeriv L f (2 - 2 * t) := by
    intro t ht
    rw [iteratedDeriv_comp_chordalFromInner L hf_diff t ht, hpow_pos]
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hcomp_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) (fun t ↦ iteratedDeriv L f (2 - 2 * t)) :=
    convexOn_comp_chordalFromInner hf_conv
  have hg_conv : ConvexOn ℝ (Ioo (-1 : ℝ) 1) (iteratedDeriv L (fun t ↦ f (2 - 2 * t))) :=
    (hcomp_conv.smul hc_pos.le).congr fun t ht ↦ (hid t ht).symm
  refine ⟨hcd_g, hg_conv, fun hsconv ↦ ?_⟩
  have hsconv_comp : StrictConvexOn ℝ (Ioo (-1 : ℝ) 1)
      (fun t ↦ iteratedDeriv L f (2 - 2 * t)) :=
    strictConvexOn_comp_chordalFromInner hsconv
  exact (strictConvexOn_const_mul hc_pos hsconv_comp).congr fun t ht ↦ (hid t ht).symm

/-! ### 2. Sorted Node Enumeration of Dot-Product Sets -/

private lemma pairwise_lt_sort (S : Finset ℝ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
  suffices ∀ l : List ℝ, l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) from this _ hle hnd
  intro l
  induction l with
  | nil => intros; exact List.Pairwise.nil
  | cons a l ih =>
    intro h1 h2
    rw [List.pairwise_cons] at h1
    rw [List.nodup_cons] at h2
    rw [List.pairwise_cons]
    exact ⟨fun b hb ↦ lt_of_le_of_ne (h1.1 b hb) (fun hab ↦ h2.1 (hab ▸ hb)), ih h1.2 h2.2⟩

private lemma exists_strictMono_nodes_of_finset {A : Finset ℝ} {m : ℕ}
    (hcard : A.card = m + 1) :
    ∃ t : Fin (m + 1) → ℝ, StrictMono t ∧ Set.range t = (A : Set ℝ) ∧
      (∀ a ∈ A, t 0 ≤ a) ∧ (∀ a ∈ A, a ≤ t ⟨m, Nat.lt_succ_self m⟩) := by
  let l := A.sort (· ≤ ·)
  have hl_len : l.length = m + 1 := (Finset.length_sort (· ≤ ·)).trans hcard
  have hl_lt : l.Pairwise (· < ·) := pairwise_lt_sort A
  let t : Fin (m + 1) → ℝ := fun i ↦ l[i.1]'(by omega)
  have ht_mono : StrictMono t := fun i j hij ↦
    (List.pairwise_iff_getElem.mp hl_lt) i.1 j.1 (by omega) (by omega) hij
  have ht_range : Set.range t = (A : Set ℝ) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    · intro hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx)
      change k < l.length at hk
      exact ⟨⟨k, by omega⟩, rfl⟩
  have ht_min : ∀ a ∈ A, t 0 ≤ a := by
    intro a ha
    have ha_mem : a ∈ Set.range t := by rw [ht_range]; exact ha
    obtain ⟨i, rfl⟩ := ha_mem
    exact ht_mono.monotone (Fin.zero_le i)
  have ht_max : ∀ a ∈ A, a ≤ t ⟨m, Nat.lt_succ_self m⟩ := by
    intro a ha
    have ha_mem : a ∈ Set.range t := by rw [ht_range]; exact ha
    obtain ⟨i, rfl⟩ := ha_mem
    exact ht_mono.monotone (Fin.le_last i)
  exact ⟨t, ht_mono, ht_range, ht_min, ht_max⟩

/-! ### 3. Theorem 2.3: Global Maxima for Strongly Sharp Configurations -/

private lemma stronglySharp_hermite_majorant {d m N : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {ω : Fin N → UnitSphere d} (hω : IsStronglySharpConfig m ω)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 4))
    (hf_diff : ∀ r < 2 * m - 1, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 1) f)) :
    ∃ q : ℝ[X], q.natDegree ≤ 2 * m ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, f (2 - 2 * s) ≤ q.eval s) ∧
      (∀ s ∈ insert (1 : ℝ) (pairInnerProducts ω), q.eval s = f (2 - 2 * s)) ∧
      (StrictConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 1) f) →
        ∀ s ∈ Icc (-1 : ℝ) 1, s ∉ insert (1 : ℝ) (pairInnerProducts ω) →
          f (2 - 2 * s) < q.eval s) := by
  let P := pairInnerProducts ω
  let A : Finset ℝ := insert 1 P
  have h1_not_P : (1 : ℝ) ∉ P := fun h1 ↦ (mem_Ico_of_mem_pairInnerProducts h1).2.ne rfl
  have hm1_not_P : (-1 : ℝ) ∉ P :=
    neg_one_notMem_pairInnerProducts_of_isStronglySharpConfig hd hm hω
  have hA_card : A.card = m + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_P, hω.isSharpConfiguration.card_pairInnerProducts]
  obtain ⟨t, ht_mono, ht_range, ht_min, ht_max⟩ := exists_strictMono_nodes_of_finset hA_card
  have ht_last : t ⟨m, Nat.lt_succ_self m⟩ = 1 := by
    have hle1 : t ⟨m, Nat.lt_succ_self m⟩ ≤ 1 := by
      have hmem : t ⟨m, Nat.lt_succ_self m⟩ ∈ A := by
        rw [← Finset.mem_coe, ← ht_range]
        exact Set.mem_range_self _
      rcases Finset.mem_insert.mp hmem with h1 | hP
      · exact h1.le
      · exact (mem_Ico_of_mem_pairInnerProducts hP).2.le
    exact le_antisymm hle1 (ht_max 1 (Finset.mem_insert_self 1 P))
  have ht_first : -1 < t 0 := by
    have hmem : t 0 ∈ A := by
      rw [← Finset.mem_coe, ← ht_range]
      exact Set.mem_range_self _
    rcases Finset.mem_insert.mp hmem with h1 | hP
    · rw [h1]; norm_num
    · refine lt_of_le_of_ne (mem_Ico_of_mem_pairInnerProducts hP).1 ?_
      intro heq
      exact hm1_not_P (heq ▸ hP)
  let g : ℝ → ℝ := fun u ↦ f (2 - 2 * u)
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    hf_cont.comp (contDiff_chordalFromInner ⊤).continuous.continuousOn chordalFromInner_mapsTo_Icc
  obtain ⟨hg_cd, hg_conv, hg_sconv⟩ := odd_deriv_concave_to_g_convex hm hf_diff hf_conc
  have hL_eq : 2 * m - 2 + 1 = 2 * m - 1 := by omega
  have hL_cast : (2 * (m : WithTop ℕ∞) - 2 + 1) = ((2 * m - 1 : ℕ) : WithTop ℕ∞) := by
    rcases m with _ | m
    · omega
    · simp [Nat.mul_succ]
      norm_cast
  have hdeg_eq : 2 * m - 1 + 1 = 2 * m := by omega
  obtain ⟨q, hq_deg, hq_val, _, _, hq_le, hq_lt⟩ :=
    exists_hermiteInterp_ge (m := m) (ν := 1) hm le_rfl ht_mono ht_last
      ⟨fun h ↦ by omega, fun _ ↦ ht_first⟩ hg_cont
      (hL_cast ▸ hg_cd) (hL_eq ▸ hg_conv)
  refine ⟨q, hdeg_eq ▸ hq_deg, hq_le, ?_, fun hsconc s hs hs_not ↦ ?_⟩
  · intro s hsA
    have hs_range : s ∈ Set.range t := by rw [ht_range]; exact hsA
    obtain ⟨i, rfl⟩ := hs_range
    exact hq_val i
  · have hs_not_range : s ∉ Set.range t := by rw [ht_range]; exact hs_not
    exact hq_lt (hL_eq ▸ hg_sconv hsconc) s hs hs_not_range

/-- **Global Maxima for Strongly Sharp Configurations**:
For $m, d \ge 1$, a strongly $m$-sharp configuration $\omega_N \subset S^d$, and a potential
$f : [0, 4] \to \mathbb{R}$ continuous on $[0, 4]$ and $(2m - 1)$-times differentiable on $(0, 4)$
with $f^{(2m-1)}$ concave on $(0, 4)$, the potential $p_f(\cdot, \omega_N)$ attains its global
maximum over $S^d$ at every point of $\omega_N$. -/
theorem isMaxOn_spherePotential_of_isStronglySharpConfig {d m N : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {ω : Fin N → UnitSphere d} (hω : IsStronglySharpConfig m ω)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 4))
    (hf_diff : ∀ r < 2 * m - 1, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4))
    (hf_conc : ConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 1) f))
    (k : Fin N) :
    IsMaxOn (spherePotential f ω) Set.univ (ω k) := by
  obtain ⟨q, hq_deg, hq_ge, hq_eq, _⟩ :=
    stronglySharp_hermite_majorant hd hm hω hf_cont hf_diff hf_conc
  intro x _
  change spherePotential f ω x ≤ spherePotential f ω (ω k)
  rw [spherePotential_eq_zonalPotential f ω x, spherePotential_eq_zonalPotential f ω (ω k)]
  exact zonalPotential_le_of_poly_majorant hd hω.isSphericalDesign hq_deg hq_ge hq_eq
    (dotProductSet_self_subset_insert_one ω k) x

/-- **Characterization of All Global Maximizers for Strongly Sharp Configurations**:
When $f^{(2m-1)}$ is strictly concave on $(0, 4)$, a point $\mathbf{z} \in S^d$ is a global
maximizer of $p_f(\cdot, \omega_N)$ on $S^d$ if and only if $\mathbf{z} \in \omega_N$. -/
theorem eq_maxSpherePotential_iff_mem_range_of_isStronglySharpConfig {d m N : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {ω : Fin N → UnitSphere d} (hω : IsStronglySharpConfig m ω)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 4))
    (hf_diff : ∀ r < 2 * m - 1, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4))
    (hf_sconc : StrictConcaveOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 1) f))
    (z : UnitSphere d) :
    spherePotential f ω z = maxSpherePotential f ω ↔ z ∈ Set.range ω := by
  rw [← isMaxOn_spherePotential_iff_eq_maxSpherePotential hf_cont]
  constructor
  · intro hz_max
    by_contra hz_not
    obtain ⟨q, hq_deg, hq_ge, hq_eq, hq_gt⟩ :=
      stronglySharp_hermite_majorant hd hm hω hf_cont hf_diff hf_sconc.concaveOn
    have hN1 : 1 ≤ N := hω.isSharpConfiguration.one_le_card
    let y₀ : UnitSphere d := ω ⟨0, hN1⟩
    have h1_not_D : (1 : ℝ) ∉ dotProductSet z ω := by
      rw [mem_dotProductSet_iff]
      rintro ⟨i, hi⟩
      exact hz_not ⟨i, ((inner_unitSphere_eq_one_iff z (ω i)).mp hi).symm⟩
    have hnot_sub : ¬ dotProductSet z ω ⊆ insert (1 : ℝ) (pairInnerProducts ω) := by
      intro hsub
      have hsub_P : dotProductSet z ω ⊆ pairInnerProducts ω := fun t ht ↦ by
        rcases Finset.mem_insert.mp (hsub ht) with rfl | htP
        · exact False.elim (h1_not_D ht)
        · exact htP
      have hcard_le : (dotProductSet z ω).card ≤ m :=
        (Finset.card_le_card hsub_P).trans hω.isSharpConfiguration.card_pairInnerProducts.le
      have hcard_ge : m + 1 ≤ (dotProductSet z ω).card :=
        card_dotProductSet_ge_of_even_design hd hω.isSphericalDesign z
      omega
    have hlt := zonalPotential_lt_of_poly_majorant_of_not_subset hd hω.isSphericalDesign
      hq_deg hq_ge hq_eq (hq_gt hf_sconc) (dotProductSet_self_subset_insert_one ω ⟨0, hN1⟩)
      hnot_sub
    rw [← spherePotential_eq_zonalPotential, ← spherePotential_eq_zonalPotential] at hlt
    exact not_lt_of_ge (hz_max (Set.mem_univ y₀)) hlt
  · rintro ⟨k, rfl⟩
    exact isMaxOn_spherePotential_of_isStronglySharpConfig hd hm hω hf_cont hf_diff
      hf_sconc.concaveOn k

/-! ### 4. Theorem 2.4: Global Maxima for Antipodal Sharp Configurations -/

private lemma antipodalSharp_hermite_majorant {d m N : ℕ} (hm : 1 ≤ m)
    {ω : Fin N → UnitSphere d} (hantipodal : IsAntipodalConfig ω)
    (hω : IsSharpConfiguration d m ω)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 4))
    (hf_diff : ∀ r < 2 * m - 2, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 2) f)) :
    ∃ q : ℝ[X], q.natDegree ≤ 2 * m - 1 ∧
      (∀ s ∈ Icc (-1 : ℝ) 1, f (2 - 2 * s) ≤ q.eval s) ∧
      (∀ s ∈ insert (1 : ℝ) (pairInnerProducts ω), q.eval s = f (2 - 2 * s)) ∧
      (StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 2) f) →
        ∀ s ∈ Icc (-1 : ℝ) 1, s ∉ insert (1 : ℝ) (pairInnerProducts ω) →
          f (2 - 2 * s) < q.eval s) := by
  let P := pairInnerProducts ω
  let A : Finset ℝ := insert 1 P
  have h1_not_P : (1 : ℝ) ∉ P := fun h1 ↦ (mem_Ico_of_mem_pairInnerProducts h1).2.ne rfl
  have hm1_in_P : (-1 : ℝ) ∈ P := hantipodal.neg_one_mem_pairInnerProducts hω.one_le_card
  have hA_card : A.card = m + 1 := by
    rw [Finset.card_insert_of_notMem h1_not_P, hω.card_pairInnerProducts]
  obtain ⟨t, ht_mono, ht_range, ht_min, ht_max⟩ := exists_strictMono_nodes_of_finset hA_card
  have ht_last : t ⟨m, Nat.lt_succ_self m⟩ = 1 := by
    have hle1 : t ⟨m, Nat.lt_succ_self m⟩ ≤ 1 := by
      have hmem : t ⟨m, Nat.lt_succ_self m⟩ ∈ A := by
        rw [← Finset.mem_coe, ← ht_range]
        exact Set.mem_range_self _
      rcases Finset.mem_insert.mp hmem with h1 | hP
      · exact h1.le
      · exact (mem_Ico_of_mem_pairInnerProducts hP).2.le
    exact le_antisymm hle1 (ht_max 1 (Finset.mem_insert_self 1 P))
  have ht_first : t 0 = -1 := by
    have hge_m1 : -1 ≤ t 0 := by
      have hmem : t 0 ∈ A := by
        rw [← Finset.mem_coe, ← ht_range]
        exact Set.mem_range_self _
      rcases Finset.mem_insert.mp hmem with h1 | hP
      · linarith
      · exact (mem_Ico_of_mem_pairInnerProducts hP).1
    exact le_antisymm (ht_min (-1) (Finset.mem_insert_of_mem hm1_in_P)) hge_m1
  let g : ℝ → ℝ := fun u ↦ f (2 - 2 * u)
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    hf_cont.comp (contDiff_chordalFromInner ⊤).continuous.continuousOn chordalFromInner_mapsTo_Icc
  obtain ⟨hg_cd, hg_conv, hg_sconv⟩ := even_deriv_convex_to_g_convex hm hf_diff hf_conv
  have hL_eq : 2 * m - 2 + 0 = 2 * m - 2 := by omega
  have hL_cast : (2 * (m : WithTop ℕ∞) - 2 + 0) = ((2 * m - 2 : ℕ) : WithTop ℕ∞) := by
    rcases m with _ | m
    · omega
    · simp [Nat.mul_succ]
      norm_cast
  have hdeg_eq : 2 * m - 1 + 0 = 2 * m - 1 := by omega
  obtain ⟨q, hq_deg, hq_val, _, _, hq_le, hq_lt⟩ :=
    exists_hermiteInterp_ge (m := m) (ν := 0) hm (Nat.zero_le 1) ht_mono ht_last
      ⟨fun _ ↦ ht_first, fun h ↦ by omega⟩ hg_cont
      (hL_cast ▸ hg_cd) (hL_eq ▸ hg_conv)
  refine ⟨q, hdeg_eq ▸ hq_deg, hq_le, ?_, fun hsconv s hs hs_not ↦ ?_⟩
  · intro s hsA
    have hs_range : s ∈ Set.range t := by rw [ht_range]; exact hsA
    obtain ⟨i, rfl⟩ := hs_range
    exact hq_val i
  · have hs_not_range : s ∉ Set.range t := by rw [ht_range]; exact hs_not
    exact hq_lt (hL_eq ▸ hg_sconv hsconv) s hs hs_not_range

/-- **Global Maxima for Antipodal Sharp Configurations**:
For $m, d \ge 1$, an antipodal $m$-sharp configuration $\omega_N \subset S^d$, and a potential
$f : [0, 4] \to \mathbb{R}$ continuous on $[0, 4]$ and $(2m - 2)$-times differentiable on $(0, 4)$
with $f^{(2m-2)}$ convex on $(0, 4)$, the potential $p_f(\cdot, \omega_N)$ attains its global
maximum over $S^d$ at every point of $\omega_N$. -/
theorem isMaxOn_spherePotential_of_isAntipodal_isSharpConfig {d m N : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {ω : Fin N → UnitSphere d}
    (hantipodal : IsAntipodalConfig ω) (hω : IsSharpConfiguration d m ω)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 4))
    (hf_diff : ∀ r < 2 * m - 2, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4))
    (hf_conv : ConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 2) f))
    (k : Fin N) :
    IsMaxOn (spherePotential f ω) Set.univ (ω k) := by
  obtain ⟨q, hq_deg, hq_ge, hq_eq, _⟩ :=
    antipodalSharp_hermite_majorant hm hantipodal hω hf_cont hf_diff hf_conv
  intro x _
  change spherePotential f ω x ≤ spherePotential f ω (ω k)
  rw [spherePotential_eq_zonalPotential f ω x, spherePotential_eq_zonalPotential f ω (ω k)]
  exact zonalPotential_le_of_poly_majorant hd hω.isSphericalDesign hq_deg hq_ge hq_eq
    (dotProductSet_self_subset_insert_one ω k) x

/-- **Characterization of All Global Maximizers for Antipodal Sharp Configurations**:
When $f^{(2m-2)}$ is strictly convex on $(0, 4)$, a point $\mathbf{z} \in S^d$ is a global
maximizer of $p_f(\cdot, \omega_N)$ on $S^d$ if and only if $\mathbf{z} \in \omega_N$. -/
theorem eq_maxSpherePotential_iff_mem_range_of_isAntipodal_isSharpConfig {d m N : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) {ω : Fin N → UnitSphere d}
    (hantipodal : IsAntipodalConfig ω) (hω : IsSharpConfiguration d m ω)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Icc (0 : ℝ) 4))
    (hf_diff : ∀ r < 2 * m - 2, DifferentiableOn ℝ (iteratedDeriv r f) (Ioo (0 : ℝ) 4))
    (hf_sconv : StrictConvexOn ℝ (Ioo (0 : ℝ) 4) (iteratedDeriv (2 * m - 2) f))
    (z : UnitSphere d) :
    spherePotential f ω z = maxSpherePotential f ω ↔ z ∈ Set.range ω := by
  rw [← isMaxOn_spherePotential_iff_eq_maxSpherePotential hf_cont]
  constructor
  · intro hz_max
    by_contra hz_not
    obtain ⟨q, hq_deg, hq_ge, hq_eq, hq_gt⟩ :=
      antipodalSharp_hermite_majorant hm hantipodal hω hf_cont hf_diff hf_sconv.convexOn
    have hN1 : 1 ≤ N := hω.one_le_card
    let y₀ : UnitSphere d := ω ⟨0, hN1⟩
    have h1_not_D : (1 : ℝ) ∉ dotProductSet z ω := by
      rw [mem_dotProductSet_iff]
      rintro ⟨i, hi⟩
      exact hz_not ⟨i, ((inner_unitSphere_eq_one_iff z (ω i)).mp hi).symm⟩
    have hm1_not_D : (-1 : ℝ) ∉ dotProductSet z ω := by
      rw [mem_dotProductSet_iff]
      rintro ⟨i, hi⟩
      have hneg : (ω i : EuclideanSpace ℝ (Fin (d + 1))) = -(z : EuclideanSpace ℝ (Fin (d + 1))) :=
        (inner_unitSphere_eq_neg_one_iff z (ω i)).mp hi
      obtain ⟨j, hj⟩ := hantipodal.exists_neg i
      have hzj : ω j = z := Subtype.ext (by rw [hj, hneg, neg_neg])
      exact hz_not ⟨j, hzj⟩
    have hnot_sub : ¬ dotProductSet z ω ⊆ insert (1 : ℝ) (pairInnerProducts ω) := by
      intro hsub
      have hsub_erase : dotProductSet z ω ⊆ (pairInnerProducts ω).erase (-1) := by
        intro t ht
        rcases Finset.mem_insert.mp (hsub ht) with rfl | htP
        · exact False.elim (h1_not_D ht)
        · exact Finset.mem_erase.mpr ⟨fun htm1 ↦ hm1_not_D (htm1 ▸ ht), htP⟩
      have hm1_in_P : (-1 : ℝ) ∈ pairInnerProducts ω :=
        hantipodal.neg_one_mem_pairInnerProducts hN1
      have herase_card : ((pairInnerProducts ω).erase (-1)).card = m - 1 := by
        rw [Finset.card_erase_of_mem hm1_in_P, hω.card_pairInnerProducts]
      have hcard_le : (dotProductSet z ω).card ≤ m - 1 :=
        (Finset.card_le_card hsub_erase).trans herase_card.le
      have hdes_even : IsSphericalDesign d (2 * (m - 1)) ω := hω.isSphericalDesign.mono (by omega)
      have hcard_ge : (m - 1) + 1 ≤ (dotProductSet z ω).card :=
        card_dotProductSet_ge_of_even_design hd hdes_even z
      omega
    have hlt := zonalPotential_lt_of_poly_majorant_of_not_subset hd hω.isSphericalDesign
      hq_deg hq_ge hq_eq (hq_gt hf_sconv) (dotProductSet_self_subset_insert_one ω ⟨0, hN1⟩)
      hnot_sub
    rw [← spherePotential_eq_zonalPotential, ← spherePotential_eq_zonalPotential] at hlt
    exact not_lt_of_ge (hz_max (Set.mem_univ y₀)) hlt
  · rintro ⟨k, rfl⟩
    exact isMaxOn_spherePotential_of_isAntipodal_isSharpConfig hd hm hantipodal hω hf_cont hf_diff
      hf_sconv.convexOn k

end Papers.arxiv_2203_13756

end
