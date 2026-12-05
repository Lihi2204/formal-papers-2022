module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Kassel, Thierry Lévy, "On the mean
   projection theorem for determinantal point processes", arXiv:2203.04628,
   https://arxiv.org/abs/2203.04628, DOI: https://doi.org/10.30757/ALEA.v20-17. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_04628.MeanProjectionVariance

/-! # Covariance Polarization for Determinantal Exterior Projections

Hermitian polarization of the quadratic variance identity `\eqref{eq:second-moment}` in a single
wedge slot (paper Section 2, line 186):

1. **Real-part covariance polarization**: for $u, v \in L^2(S, \lambda) \cap \mathcal{C}(S)$ and
   $h_0, \dots, h_{m-1} \in L^2(S, \lambda) \cap \mathcal{C}(S)$, polarizing the variance identity
   for $u + v$, $u$, and $v$ in slot $r \in \mathrm{Fin}\, m$ yields
   $$\mathbb{E}\!\left[\mathrm{Re}\langle \Delta_u, \Delta_v
   \rangle_{L^2(S^m, \frac{1}{m!}\lambda^{\otimes m})}\right] =
   \sum_{k=1}^m \binom{n-m+k}{k}
   \mathrm{Re}\langle \mathsf{\Pi}_k(h[r \mapsto u]),
   \mathsf{\Pi}_k(h[r \mapsto v]) \rangle.$$
2. **Full complex Hermitian covariance identity**: applying real-part polarization to $(u, v)$
   and $(u, i v)$ yields the full complex inner-product covariance identity.

## Main declarations

- `covariance_re_exterior_projection`, `covariance_exterior_projection`.

## Source correspondence

- `mean-projection-fevrier-2023.tex` (`arXiv:2203.04628`),
  Section 2, line 186 (covariance polarization of `\eqref{eq:second-moment}`).

## Formalization Notes

- Inherits the $\lambda^{\otimes n}$-almost-everywhere non-degeneracy hypothesis
  $\det(\varphi_j(x_i)) \neq 0$ from `variance_exterior_projection` (`\eqref{eq:second-moment}`).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2203_04628

private lemma memLp_conj_cov {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {f : S → ℂ} (hf : MemLp f 2 lam) :
    MemLp (fun s : S ↦ starRingEnd ℂ (f s)) 2 lam := by
  have haesm : AEStronglyMeasurable (fun s : S ↦ starRingEnd ℂ (f s)) lam :=
    Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm haesm]
  simpa using (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_conj_mul_cov {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {f g : S → ℂ} (hf : MemLp f 2 lam) (hg : MemLp g 2 lam) :
    Integrable (fun s : S ↦ starRingEnd ℂ (f s) * g s) lam :=
  (memLp_conj_cov hf).integrable_mul hg

private lemma projHOfOrthonormal_add_cov {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {n : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 lam)
    {u v : S → ℂ} (hu : MemLp u 2 lam) (hv : MemLp v 2 lam) :
    projHOfOrthonormal lam φ (u + v) =
      projHOfOrthonormal lam φ u + projHOfOrthonormal lam φ v := by
  ext s
  simp only [projHOfOrthonormal_def, Pi.add_apply]
  have hint (j : Fin n) :
      ∫ t : S, starRingEnd ℂ (φ j t) * (u t + v t) ∂lam =
        (∫ t : S, starRingEnd ℂ (φ j t) * u t ∂lam) +
          ∫ t : S, starRingEnd ℂ (φ j t) * v t ∂lam := by
    have heq : (fun t : S ↦ starRingEnd ℂ (φ j t) * (u t + v t)) =
        fun t : S ↦ starRingEnd ℂ (φ j t) * u t + starRingEnd ℂ (φ j t) * v t := by
      ext t; ring
    rw [heq, integral_add (integrable_conj_mul_cov (hφ j) hu) (integrable_conj_mul_cov (hφ j) hv)]
  simp_rw [hint, add_mul]
  rw [Finset.sum_add_distrib]

private lemma projHOfOrthonormal_smul_cov {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {n : ℕ} {φ : Fin n → S → ℂ} (_hφ : ∀ j : Fin n, MemLp (φ j) 2 lam)
    (c : ℂ) {v : S → ℂ} (_hv : MemLp v 2 lam) :
    projHOfOrthonormal lam φ (c • v) = c • projHOfOrthonormal lam φ v := by
  ext s
  simp only [projHOfOrthonormal_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heq : (fun t : S ↦ starRingEnd ℂ (φ j t) * (c * v t)) =
      fun t : S ↦ c * (starRingEnd ℂ (φ j t) * v t) := by
    ext t; ring
  rw [heq, integral_const_mul]
  ring

private lemma projHPerpOfOrthonormal_add_cov {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {n : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 lam)
    {u v : S → ℂ} (hu : MemLp u 2 lam) (hv : MemLp v 2 lam) :
    projHPerpOfOrthonormal lam φ (u + v) =
      projHPerpOfOrthonormal lam φ u + projHPerpOfOrthonormal lam φ v := by
  ext s
  simp only [projHPerpOfOrthonormal_def, Pi.add_apply]
  have h1 := congrFun (projHOfOrthonormal_add_cov hφ hu hv) s
  simp only [Pi.add_apply] at h1
  rw [h1]
  ring

private lemma projHPerpOfOrthonormal_smul_cov {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {n : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 lam)
    (c : ℂ) {v : S → ℂ} (hv : MemLp v 2 lam) :
    projHPerpOfOrthonormal lam φ (c • v) = c • projHPerpOfOrthonormal lam φ v := by
  ext s
  simp only [projHPerpOfOrthonormal_def, Pi.smul_apply, smul_eq_mul]
  have h1 := congrFun (projHOfOrthonormal_smul_cov hφ c hv) s
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  rw [h1]
  ring

private lemma piKOfOrthonormal_update_add_cov {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {n m : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 lam)
    (h : Fin m → S → ℂ) (r : Fin m) {u v : S → ℂ} (hu : MemLp u 2 lam) (hv : MemLp v 2 lam)
    (k : ℕ) (y : Fin m → S) :
    piKOfOrthonormal lam φ k (Function.update h r (u + v)) y =
      piKOfOrthonormal lam φ k (Function.update h r u) y +
        piKOfOrthonormal lam φ k (Function.update h r v) y := by
  classical
  simp only [piKOfOrthonormal_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  by_cases hr : r ∈ B
  · have harg : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r (u + v) i)
        else projHOfOrthonormal lam φ (Function.update h r (u + v) i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (projHPerpOfOrthonormal lam φ u + projHPerpOfOrthonormal lam φ v) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr, projHPerpOfOrthonormal_add_cov hφ hu hv]
      · simp [hi]
    have harg_u : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r u i)
        else projHOfOrthonormal lam φ (Function.update h r u i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (projHPerpOfOrthonormal lam φ u) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr]
      · simp [hi]
    have harg_v : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r v i)
        else projHOfOrthonormal lam φ (Function.update h r v i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (projHPerpOfOrthonormal lam φ v) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr]
      · simp [hi]
    rw [harg, harg_u, harg_v, slaterWedge_update_add]
  · have harg : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r (u + v) i)
        else projHOfOrthonormal lam φ (Function.update h r (u + v) i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (projHOfOrthonormal lam φ u + projHOfOrthonormal lam φ v) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr, projHOfOrthonormal_add_cov hφ hu hv]
      · simp [hi]
    have harg_u : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r u i)
        else projHOfOrthonormal lam φ (Function.update h r u i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (projHOfOrthonormal lam φ u) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr]
      · simp [hi]
    have harg_v : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r v i)
        else projHOfOrthonormal lam φ (Function.update h r v i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (projHOfOrthonormal lam φ v) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr]
      · simp [hi]
    rw [harg, harg_u, harg_v, slaterWedge_update_add]

private lemma piKOfOrthonormal_update_smul_cov {S : Type*} [MeasurableSpace S] {lam : Measure S}
    {n m : ℕ} {φ : Fin n → S → ℂ} (hφ : ∀ j : Fin n, MemLp (φ j) 2 lam)
    (h : Fin m → S → ℂ) (r : Fin m) (c : ℂ) {v : S → ℂ} (hv : MemLp v 2 lam)
    (k : ℕ) (y : Fin m → S) :
    piKOfOrthonormal lam φ k (Function.update h r (c • v)) y =
      c * piKOfOrthonormal lam φ k (Function.update h r v) y := by
  classical
  simp only [piKOfOrthonormal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ ↦ ?_
  by_cases hr : r ∈ B
  · have harg : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r (c • v) i)
        else projHOfOrthonormal lam φ (Function.update h r (c • v) i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (c • projHPerpOfOrthonormal lam φ v) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr, projHPerpOfOrthonormal_smul_cov hφ c hv]
      · simp [hi]
    have harg_v : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r v i)
        else projHOfOrthonormal lam φ (Function.update h r v i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (projHPerpOfOrthonormal lam φ v) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr]
      · simp [hi]
    rw [harg, harg_v, slaterWedge_update_smul]
  · have harg : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r (c • v) i)
        else projHOfOrthonormal lam φ (Function.update h r (c • v) i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (c • projHOfOrthonormal lam φ v) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr, projHOfOrthonormal_smul_cov hφ c hv]
      · simp [hi]
    have harg_v : (fun i : Fin m ↦
        if i ∈ B then projHPerpOfOrthonormal lam φ (Function.update h r v i)
        else projHOfOrthonormal lam φ (Function.update h r v i)) =
        Function.update
          (fun i : Fin m ↦
            if i ∈ B then projHPerpOfOrthonormal lam φ (h i)
            else projHOfOrthonormal lam φ (h i))
          r (projHOfOrthonormal lam φ v) := by
      ext i s
      by_cases hi : i = r
      · subst hi; simp [hr]
      · simp [hi]
    rw [harg, harg_v, slaterWedge_update_smul]

private lemma memLp_obliqueProj_apply_cov {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} {n : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (X : Finset S) (g : C(S, ℂ)) :
    MemLp (fun s : S ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X g : S → ℂ) s) 2 lam := by
  have hmemH := obliqueProjCont_mem_H (Submodule.span ℂ (Set.range φ)) X g
  rw [Submodule.mem_span_range_iff_exists_fun] at hmemH
  obtain ⟨c, hc⟩ := hmemH
  have heq : (fun s : S ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X g : S → ℂ) s) =
      ∑ j : Fin n, c j • fun s : S ↦ (φ j s : ℂ) := by
    ext s
    have hcs := congrFun (congrArg DFunLike.coe hc) s
    simpa [smul_eq_mul] using hcs.symm
  rw [heq]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hφ_mem a).const_smul _).add ih

private lemma centered_wedge_update_add_cov {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (h : Fin m → C(S, ℂ)) (r : Fin m) {u v : C(S, ℂ)}
    (hu : MemLp (fun s : S ↦ (u s : ℂ)) 2 lam) (hv : MemLp (fun s : S ↦ (v s : ℂ)) 2 lam)
    (X : ConfigSpace n S) (y : Fin m → S) :
    (slaterWedge (fun i ↦
        (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
          (Function.update h r (u + v) i) : S → ℂ)) y -
      slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
        (Function.update h r (u + v) i)) y) =
    (slaterWedge (fun i ↦
        (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
          (Function.update h r u i) : S → ℂ)) y -
      slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
        (Function.update h r u i)) y) +
    (slaterWedge (fun i ↦
        (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
          (Function.update h r v i) : S → ℂ)) y -
      slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
        (Function.update h r v i)) y) := by
  classical
  have h1 : (fun i : Fin m ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
        (Function.update h r (u + v) i) : S → ℂ)) =
      Function.update
        (fun i : Fin m ↦ (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (h i) : S → ℂ))
        r ((obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 u : S → ℂ) +
           (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 v : S → ℂ)) := by
    ext i s
    by_cases hi : i = r
    · subst hi; simp [map_add]
    · simp [hi]
  have h1_u : (fun i : Fin m ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
        (Function.update h r u i) : S → ℂ)) =
      Function.update
        (fun i : Fin m ↦ (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (h i) : S → ℂ))
        r (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 u : S → ℂ) := by
    ext i s
    by_cases hi : i = r
    · subst hi; simp
    · simp [hi]
  have h1_v : (fun i : Fin m ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
        (Function.update h r v i) : S → ℂ)) =
      Function.update
        (fun i : Fin m ↦ (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (h i) : S → ℂ))
        r (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 v : S → ℂ) := by
    ext i s
    by_cases hi : i = r
    · subst hi; simp
    · simp [hi]
  have h2 : (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
      (Function.update h r (u + v) i)) =
      Function.update
        (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (h i))
        r (projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) u +
           projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) v) := by
    ext i s
    by_cases hi : i = r
    · subst hi
      simpa using congrFun (projHOfOrthonormal_add_cov (fun j ↦ hφ_mem j) hu hv) s
    · simp [hi]
  have h2_u : (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
      (Function.update h r u i)) =
      Function.update
        (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (h i))
        r (projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) u) := by
    ext i s
    by_cases hi : i = r
    · subst hi; simp
    · simp [hi]
  have h2_v : (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
      (Function.update h r v i)) =
      Function.update
        (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (h i))
        r (projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) v) := by
    ext i s
    by_cases hi : i = r
    · subst hi; simp
    · simp [hi]
  rw [h1, h1_u, h1_v, h2, h2_u, h2_v, slaterWedge_update_add, slaterWedge_update_add]
  ring

private lemma centered_wedge_update_smul_cov {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    {lam : Measure S} {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (h : Fin m → C(S, ℂ)) (r : Fin m) (c : ℂ) {v : C(S, ℂ)}
    (hv : MemLp (fun s : S ↦ (v s : ℂ)) 2 lam)
    (X : ConfigSpace n S) (y : Fin m → S) :
    (slaterWedge (fun i ↦
        (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
          (Function.update h r (c • v) i) : S → ℂ)) y -
      slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
        (Function.update h r (c • v) i)) y) =
    c * (slaterWedge (fun i ↦
        (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
          (Function.update h r v i) : S → ℂ)) y -
      slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
        (Function.update h r v i)) y) := by
  classical
  have h1 : (fun i : Fin m ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
        (Function.update h r (c • v) i) : S → ℂ)) =
      Function.update
        (fun i : Fin m ↦ (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (h i) : S → ℂ))
        r (c • (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 v : S → ℂ)) := by
    ext i s
    by_cases hi : i = r
    · subst hi; simp [map_smul]
    · simp [hi]
  have h1_v : (fun i : Fin m ↦
      (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
        (Function.update h r v i) : S → ℂ)) =
      Function.update
        (fun i : Fin m ↦ (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 (h i) : S → ℂ))
        r (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1 v : S → ℂ) := by
    ext i s
    by_cases hi : i = r
    · subst hi; simp
    · simp [hi]
  have h2 : (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
      (Function.update h r (c • v) i)) =
      Function.update
        (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (h i))
        r (c • projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) v) := by
    ext i s
    by_cases hi : i = r
    · subst hi
      simpa using congrFun (projHOfOrthonormal_smul_cov (fun j ↦ hφ_mem j) c hv) s
    · simp [hi]
  have h2_v : (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
      (Function.update h r v i)) =
      Function.update
        (fun i : Fin m ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) (h i))
        r (projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) v) := by
    ext i s
    by_cases hi : i = r
    · subst hi; simp
    · simp [hi]
  rw [h1, h1_v, h2, h2_v, slaterWedge_update_smul, slaterWedge_update_smul]
  ring

private lemma norm_sq_add_complex_cov (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (starRingEnd ℂ z * w).re := by
  have h := Complex.normSq_add z w
  have hre : (z * starRingEnd ℂ w).re = (starRingEnd ℂ z * w).re := by
    simp [Complex.conj_re, mul_comm]
  simp only [Complex.normSq_eq_norm_sq] at h
  linarith

private lemma real_inner_centered_wedge_polarization {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] {lam : Measure S} [SigmaFinite lam] {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (h : Fin m → C(S, ℂ)) (r : Fin m) {u v : C(S, ℂ)}
    (hu : MemLp (fun s : S ↦ (u s : ℂ)) 2 lam) (hv : MemLp (fun s : S ↦ (v s : ℂ)) 2 lam)
    (X : ConfigSpace n S) :
    (((m.factorial : ℝ))⁻¹ *
      ∫ y : Fin m → S,
        ‖slaterWedge (fun i ↦
            (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
              (Function.update h r (u + v) i) : S → ℂ)) y -
          slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
            (Function.update h r (u + v) i)) y‖ ^ 2 ∂(piMeas m lam)) =
    (((m.factorial : ℝ))⁻¹ *
      ∫ y : Fin m → S,
        ‖slaterWedge (fun i ↦
            (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
              (Function.update h r u i) : S → ℂ)) y -
          slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
            (Function.update h r u i)) y‖ ^ 2 ∂(piMeas m lam)) +
    (((m.factorial : ℝ))⁻¹ *
      ∫ y : Fin m → S,
        ‖slaterWedge (fun i ↦
            (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
              (Function.update h r v i) : S → ℂ)) y -
          slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
            (Function.update h r v i)) y‖ ^ 2 ∂(piMeas m lam)) +
    2 * (((m.factorial : ℝ))⁻¹ *
      ∫ y : Fin m → S,
        (starRingEnd ℂ
            (slaterWedge (fun i ↦
              (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                (Function.update h r u i) : S → ℂ)) y -
             slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
               (Function.update h r u i)) y) *
          (slaterWedge (fun i ↦
              (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                (Function.update h r v i) : S → ℂ)) y -
             slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
               (Function.update h r v i)) y)).re ∂(piMeas m lam)) := by
  let φ₀ : Fin n → S → ℂ := fun j s ↦ φ j s
  let H := Submodule.span ℂ (Set.range φ)
  let Δ (w : Fin m → C(S, ℂ)) (y : Fin m → S) : ℂ :=
    slaterWedge (fun i ↦ (obliqueProjCont H X.1 (w i) : S → ℂ)) y -
      slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (w i)) y
  have hΔ_mem (w : Fin m → C(S, ℂ)) : MemLp (Δ w) 2 (piMeas m lam) :=
    (slaterWedge_memLp fun i ↦ memLp_obliqueProj_apply_cov hφ_mem X.1 (w i)).sub
      (slaterWedge_memLp fun i ↦ projHOfOrthonormal_memLp (fun j ↦ hφ_mem j) (w i))
  have hpt : (fun y : Fin m → S ↦ ‖Δ (Function.update h r (u + v)) y‖ ^ 2) =
      fun y : Fin m → S ↦
        (‖Δ (Function.update h r u) y‖ ^ 2 + ‖Δ (Function.update h r v) y‖ ^ 2) +
          2 * (starRingEnd ℂ (Δ (Function.update h r u) y) *
            Δ (Function.update h r v) y).re := by
    ext y
    have hadd := centered_wedge_update_add_cov hφ_mem h r hu hv X y
    change Δ (Function.update h r (u + v)) y =
      Δ (Function.update h r u) y + Δ (Function.update h r v) y at hadd
    rw [hadd, norm_sq_add_complex_cov]
  have h1 : Integrable (fun y : Fin m → S ↦ ‖Δ (Function.update h r u) y‖ ^ 2) (piMeas m lam) :=
    (memLp_two_iff_integrable_sq_norm (hΔ_mem _).aestronglyMeasurable).mp (hΔ_mem _)
  have h2 : Integrable (fun y : Fin m → S ↦ ‖Δ (Function.update h r v) y‖ ^ 2) (piMeas m lam) :=
    (memLp_two_iff_integrable_sq_norm (hΔ_mem _).aestronglyMeasurable).mp (hΔ_mem _)
  have h3 : Integrable (fun y : Fin m → S ↦
      (starRingEnd ℂ (Δ (Function.update h r u) y) * Δ (Function.update h r v) y).re)
      (piMeas m lam) :=
    (integrable_conj_mul_cov (hΔ_mem _) (hΔ_mem _)).re
  have h12 : Integrable (fun y : Fin m → S ↦
      ‖Δ (Function.update h r u) y‖ ^ 2 + ‖Δ (Function.update h r v) y‖ ^ 2) (piMeas m lam) :=
    h1.add h2
  change ((m.factorial : ℝ))⁻¹ *
      ∫ y : Fin m → S, ‖Δ (Function.update h r (u + v)) y‖ ^ 2 ∂(piMeas m lam) = _
  rw [hpt, integral_add h12 (h3.const_mul 2), integral_add h1 h2, integral_const_mul]
  ring

private lemma integrable_re_centered_wedge_inner {S : Type*} [TopologicalSpace S]
    [MeasurableSpace S] [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {lam : Measure S} [SigmaFinite lam] {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hdet_ae : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
      slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0)
    (hm : 1 ≤ m) (h : Fin m → C(S, ℂ))
    (hh : ∀ i : Fin m, MemLp (fun s : S ↦ (h i s : ℂ)) 2 lam)
    (r : Fin m) (u v : C(S, ℂ))
    (hu : MemLp (fun s : S ↦ (u s : ℂ)) 2 lam)
    (hv : MemLp (fun s : S ↦ (v s : ℂ)) 2 lam) :
    Integrable (fun X : ConfigSpace n S ↦
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ
              (slaterWedge (fun i ↦
                (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                  (Function.update h r u i) : S → ℂ)) y -
               slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                 (Function.update h r u i)) y) *
            (slaterWedge (fun i ↦
                (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                  (Function.update h r v i) : S → ℂ)) y -
               slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                 (Function.update h r v i)) y)).re
        ∂(piMeas m lam)) (configDppMeasure lam φ) := by
  classical
  have hfu : ∀ i : Fin m, MemLp (fun s : S ↦ (Function.update h r u i s : ℂ)) 2 lam := by
    intro i; by_cases hi : i = r <;> simp [hi, hu, hh i]
  have hfv : ∀ i : Fin m, MemLp (fun s : S ↦ (Function.update h r v i s : ℂ)) 2 lam := by
    intro i; by_cases hi : i = r <;> simp [hi, hv, hh i]
  have hfuv : ∀ i : Fin m,
      MemLp (fun s : S ↦ (Function.update h r (u + v) i s : ℂ)) 2 lam := by
    intro i; by_cases hi : i = r
    · subst hi
      simp only [Function.update_self, ContinuousMap.coe_add, Pi.add_apply]
      exact hu.add hv
    · simp [hi, hh i]
  obtain ⟨hint_uv, _⟩ := variance_centered_wedge_spec hφ_mem hφ_orth hdet_ae hm _ hfuv
  obtain ⟨hint_u, _⟩ := variance_centered_wedge_spec hφ_mem hφ_orth hdet_ae hm _ hfu
  obtain ⟨hint_v, _⟩ := variance_centered_wedge_spec hφ_mem hφ_orth hdet_ae hm _ hfv
  have heq : (fun X : ConfigSpace n S ↦
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ
              (slaterWedge (fun i ↦
                (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                  (Function.update h r u i) : S → ℂ)) y -
               slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                 (Function.update h r u i)) y) *
            (slaterWedge (fun i ↦
                (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                  (Function.update h r v i) : S → ℂ)) y -
               slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                 (Function.update h r v i)) y)).re
        ∂(piMeas m lam)) =
      fun X : ConfigSpace n S ↦
        (1 / 2 : ℝ) *
          ((((m.factorial : ℝ))⁻¹ *
              ∫ y : Fin m → S,
                ‖slaterWedge (fun i ↦
                    (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                      (Function.update h r (u + v) i) : S → ℂ)) y -
                  slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                    (Function.update h r (u + v) i)) y‖ ^ 2 ∂(piMeas m lam)) -
           (((m.factorial : ℝ))⁻¹ *
              ∫ y : Fin m → S,
                ‖slaterWedge (fun i ↦
                    (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                      (Function.update h r u i) : S → ℂ)) y -
                  slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                    (Function.update h r u i)) y‖ ^ 2 ∂(piMeas m lam)) -
           (((m.factorial : ℝ))⁻¹ *
              ∫ y : Fin m → S,
                ‖slaterWedge (fun i ↦
                    (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                      (Function.update h r v i) : S → ℂ)) y -
                  slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                    (Function.update h r v i)) y‖ ^ 2 ∂(piMeas m lam))) := by
    ext X
    linarith [real_inner_centered_wedge_polarization hφ_mem h r hu hv X]
  rw [heq]
  exact ((hint_uv.sub hint_u).sub hint_v).const_mul _

/-- **Polarized real-part covariance identity** (paper Section 2, line 186): polarizing the
quadratic variance identity `\eqref{eq:second-moment}` in slot `r` expresses the expected real
inner product between centered exterior projections for `u` and `v` as the weighted sum of real
inner products of their orthogonal components `Π_k`. -/
theorem covariance_re_exterior_projection {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {lam : Measure S} [SigmaFinite lam] {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hdet_ae : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
      slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0)
    (hm : 1 ≤ m) (h : Fin m → C(S, ℂ))
    (hh : ∀ i : Fin m, MemLp (fun s : S ↦ (h i s : ℂ)) 2 lam)
    (r : Fin m) (u v : C(S, ℂ))
    (hu : MemLp (fun s : S ↦ (u s : ℂ)) 2 lam)
    (hv : MemLp (fun s : S ↦ (v s : ℂ)) 2 lam) :
    ∫ X : ConfigSpace n S,
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ
              (slaterWedge (fun i ↦
                (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                  (Function.update h r u i) : S → ℂ)) y -
               slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                 (Function.update h r u i)) y) *
            (slaterWedge (fun i ↦
                (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                  (Function.update h r v i) : S → ℂ)) y -
               slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                 (Function.update h r v i)) y)).re
        ∂(piMeas m lam)
      ∂(configDppMeasure lam φ) =
    ∑ k ∈ Finset.Icc 1 m,
      (Nat.choose (n + k - m) k : ℝ) *
        (((m.factorial : ℝ))⁻¹ *
          ∫ y : Fin m → S,
            (starRingEnd ℂ (piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                (fun i ↦ (Function.update h r u i : S → ℂ)) y) *
              piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                (fun i ↦ (Function.update h r v i : S → ℂ)) y).re
          ∂(piMeas m lam)) := by
  classical
  let φ₀ : Fin n → S → ℂ := fun j s ↦ φ j s
  let H := Submodule.span ℂ (Set.range φ)
  let fu : Fin m → C(S, ℂ) := Function.update h r u
  let fv : Fin m → C(S, ℂ) := Function.update h r v
  let fuv : Fin m → C(S, ℂ) := Function.update h r (u + v)
  have hfu : ∀ i : Fin m, MemLp (fun s : S ↦ (fu i s : ℂ)) 2 lam := by
    intro i; by_cases hi : i = r <;> simp [fu, hi, hu, hh i]
  have hfv : ∀ i : Fin m, MemLp (fun s : S ↦ (fv i s : ℂ)) 2 lam := by
    intro i; by_cases hi : i = r <;> simp [fv, hi, hv, hh i]
  have hfuv : ∀ i : Fin m, MemLp (fun s : S ↦ (fuv i s : ℂ)) 2 lam := by
    intro i; by_cases hi : i = r
    · subst hi
      simp only [fuv, Function.update_self, ContinuousMap.coe_add, Pi.add_apply]
      exact hu.add hv
    · simp [fuv, hi, hh i]
  let Δ (w : Fin m → C(S, ℂ)) (X : ConfigSpace n S) (y : Fin m → S) : ℂ :=
    slaterWedge (fun i ↦ (obliqueProjCont H X.1 (w i) : S → ℂ)) y -
      slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (w i)) y
  obtain ⟨hint_uv, hvar_uv⟩ := variance_centered_wedge_spec hφ_mem hφ_orth hdet_ae hm fuv hfuv
  obtain ⟨hint_u, hvar_u⟩ := variance_centered_wedge_spec hφ_mem hφ_orth hdet_ae hm fu hfu
  obtain ⟨hint_v, hvar_v⟩ := variance_centered_wedge_spec hφ_mem hφ_orth hdet_ae hm fv hfv
  have hint_cov := integrable_re_centered_wedge_inner hφ_mem hφ_orth hdet_ae hm h hh r u v hu hv
  have hint_u_plus_v : Integrable (fun X : ConfigSpace n S ↦
      (((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖Δ fu X y‖ ^ 2 ∂(piMeas m lam)) +
        (((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖Δ fv X y‖ ^ 2 ∂(piMeas m lam)))
      (configDppMeasure lam φ) :=
    hint_u.add hint_v
  have hLHS : ∫ X : ConfigSpace n S,
      ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖Δ fuv X y‖ ^ 2 ∂(piMeas m lam)
      ∂(configDppMeasure lam φ) =
      (∫ X : ConfigSpace n S,
        ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖Δ fu X y‖ ^ 2 ∂(piMeas m lam)
        ∂(configDppMeasure lam φ)) +
      (∫ X : ConfigSpace n S,
        ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖Δ fv X y‖ ^ 2 ∂(piMeas m lam)
        ∂(configDppMeasure lam φ)) +
      2 * ∫ X : ConfigSpace n S,
        ((m.factorial : ℝ))⁻¹ *
          ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).re ∂(piMeas m lam)
        ∂(configDppMeasure lam φ) := by
    have hfun : (fun X : ConfigSpace n S ↦
        ((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖Δ fuv X y‖ ^ 2 ∂(piMeas m lam)) =
        fun X : ConfigSpace n S ↦
          ((((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖Δ fu X y‖ ^ 2 ∂(piMeas m lam)) +
           (((m.factorial : ℝ))⁻¹ * ∫ y : Fin m → S, ‖Δ fv X y‖ ^ 2 ∂(piMeas m lam))) +
          2 * (((m.factorial : ℝ))⁻¹ *
            ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).re ∂(piMeas m lam)) :=
      funext (real_inner_centered_wedge_polarization hφ_mem h r hu hv)
    rw [hfun, integral_add hint_u_plus_v (hint_cov.const_mul 2), integral_add hint_u hint_v]
    simp only [integral_const_mul]
    rfl
  have hpiK_expand (k : ℕ) :
      piKL2NormSq m lam φ₀ k (fun i ↦ (fuv i : S → ℂ)) =
      piKL2NormSq m lam φ₀ k (fun i ↦ (fu i : S → ℂ)) +
      piKL2NormSq m lam φ₀ k (fun i ↦ (fv i : S → ℂ)) +
      2 * (((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y) *
            piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y).re
        ∂(piMeas m lam)) := by
    have hpt : (fun y : Fin m → S ↦
        ‖piKOfOrthonormal lam φ₀ k (fun i ↦ (fuv i : S → ℂ)) y‖ ^ 2) =
        fun y : Fin m → S ↦
          (‖piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y‖ ^ 2 +
           ‖piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y‖ ^ 2) +
          2 * (starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y) *
            piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y).re := by
      ext y
      have hadd := piKOfOrthonormal_update_add_cov (fun j ↦ hφ_mem j)
        (fun i s ↦ h i s) r hu hv k y
      have hfu_eq : (fun i s ↦ (fuv i : S → ℂ) s) =
          Function.update (fun i s ↦ h i s) r ((fun s ↦ (u s : ℂ)) + fun s ↦ (v s : ℂ)) := by
        ext i s; by_cases hi : i = r <;> simp [fuv, hi]
      have hu_eq : (fun i s ↦ (fu i : S → ℂ) s) =
          Function.update (fun i s ↦ h i s) r (fun s ↦ (u s : ℂ)) := by
        ext i s; by_cases hi : i = r <;> simp [fu, hi]
      have hv_eq : (fun i s ↦ (fv i : S → ℂ) s) =
          Function.update (fun i s ↦ h i s) r (fun s ↦ (v s : ℂ)) := by
        ext i s; by_cases hi : i = r <;> simp [fv, hi]
      rw [hfu_eq, hu_eq, hv_eq, hadd, norm_sq_add_complex_cov]
    have hmem_u := piKOfOrthonormal_memLp (fun j ↦ hφ_mem j) hfu k
    have hmem_v := piKOfOrthonormal_memLp (fun j ↦ hφ_mem j) hfv k
    have h1 : Integrable (fun y : Fin m → S ↦
        ‖piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y‖ ^ 2) (piMeas m lam) :=
      (memLp_two_iff_integrable_sq_norm hmem_u.aestronglyMeasurable).mp hmem_u
    have h2 : Integrable (fun y : Fin m → S ↦
        ‖piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y‖ ^ 2) (piMeas m lam) :=
      (memLp_two_iff_integrable_sq_norm hmem_v.aestronglyMeasurable).mp hmem_v
    have h3 : Integrable (fun y : Fin m → S ↦
        (starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y) *
          piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y).re) (piMeas m lam) :=
      (integrable_conj_mul_cov hmem_u hmem_v).re
    have h12 : Integrable (fun y : Fin m → S ↦
        ‖piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y‖ ^ 2 +
          ‖piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y‖ ^ 2) (piMeas m lam) :=
      h1.add h2
    simp only [piKL2NormSq_def]
    rw [hpt, integral_add h12 (h3.const_mul 2), integral_add h1 h2, integral_const_mul]
    ring
  have hsum_uv :
      (∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (n + k - m) k : ℝ) *
          piKL2NormSq m lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r (u + v) i : S → ℂ))) =
      (∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (n + k - m) k : ℝ) *
          piKL2NormSq m lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r u i : S → ℂ))) +
      (∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (n + k - m) k : ℝ) *
          piKL2NormSq m lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r v i : S → ℂ))) +
      2 * (∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (n + k - m) k : ℝ) *
          (((m.factorial : ℝ))⁻¹ *
            ∫ y : Fin m → S,
              (starRingEnd ℂ (piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                  (fun i ↦ (Function.update h r u i : S → ℂ)) y) *
                piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                  (fun i ↦ (Function.update h r v i : S → ℂ)) y).re
            ∂(piMeas m lam))) := by
    calc
      (∑ k ∈ Finset.Icc 1 m,
          (Nat.choose (n + k - m) k : ℝ) *
            piKL2NormSq m lam (fun j ↦ (φ j : S → ℂ)) k
              (fun i ↦ (Function.update h r (u + v) i : S → ℂ)))
          = ∑ k ∈ Finset.Icc 1 m,
              ((Nat.choose (n + k - m) k : ℝ) *
                  piKL2NormSq m lam (fun j ↦ (φ j : S → ℂ)) k
                    (fun i ↦ (Function.update h r u i : S → ℂ)) +
                (Nat.choose (n + k - m) k : ℝ) *
                  piKL2NormSq m lam (fun j ↦ (φ j : S → ℂ)) k
                    (fun i ↦ (Function.update h r v i : S → ℂ)) +
                2 * ((Nat.choose (n + k - m) k : ℝ) *
                  (((m.factorial : ℝ))⁻¹ *
                    ∫ y : Fin m → S,
                      (starRingEnd ℂ (piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                          (fun i ↦ (Function.update h r u i : S → ℂ)) y) *
                        piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                          (fun i ↦ (Function.update h r v i : S → ℂ)) y).re
                    ∂(piMeas m lam)))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hpiK_expand k]
            ring
      _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hvar_uv, hvar_u, hvar_v, hsum_uv] at hLHS
  linarith

/-- **Full complex Hermitian covariance identity** (paper Section 2, line 186): combining real
and imaginary polarization in slot `r` yields the full complex inner-product covariance between
centered exterior projections for `u` and `v`. -/
theorem covariance_exterior_projection {S : Type*} [TopologicalSpace S] [MeasurableSpace S]
    [BorelSpace S] [SecondCountableTopology S] [T2Space S]
    {lam : Measure S} [SigmaFinite lam] {n m : ℕ} {φ : Fin n → C(S, ℂ)}
    (hφ_mem : ∀ j : Fin n, MemLp (fun s : S ↦ (φ j s : ℂ)) 2 lam)
    (hφ_orth : ∀ a b : Fin n,
      ∫ s : S, starRingEnd ℂ (φ a s) * φ b s ∂lam = if a = b then 1 else 0)
    (hdet_ae : ∀ᵐ x : Fin n → S ∂(piMeas n lam),
      slaterWedge (fun j ↦ (φ j : S → ℂ)) x ≠ 0)
    (hm : 1 ≤ m) (h : Fin m → C(S, ℂ))
    (hh : ∀ i : Fin m, MemLp (fun s : S ↦ (h i s : ℂ)) 2 lam)
    (r : Fin m) (u v : C(S, ℂ))
    (hu : MemLp (fun s : S ↦ (u s : ℂ)) 2 lam)
    (hv : MemLp (fun s : S ↦ (v s : ℂ)) 2 lam) :
    ∫ X : ConfigSpace n S,
      ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S,
          starRingEnd ℂ
              (slaterWedge (fun i ↦
                (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                  (Function.update h r u i) : S → ℂ)) y -
               slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                 (Function.update h r u i)) y) *
            (slaterWedge (fun i ↦
                (obliqueProjCont (Submodule.span ℂ (Set.range φ)) X.1
                  (Function.update h r v i) : S → ℂ)) y -
               slaterWedge (fun i ↦ projHOfOrthonormal lam (fun j ↦ (φ j : S → ℂ))
                 (Function.update h r v i)) y)
        ∂(piMeas m lam)
      ∂(configDppMeasure lam φ) =
    ∑ k ∈ Finset.Icc 1 m,
      (Nat.choose (n + k - m) k : ℂ) *
        (((m.factorial : ℂ))⁻¹ *
          ∫ y : Fin m → S,
            starRingEnd ℂ (piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                (fun i ↦ (Function.update h r u i : S → ℂ)) y) *
              piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                (fun i ↦ (Function.update h r v i : S → ℂ)) y
          ∂(piMeas m lam)) := by
  classical
  have hiv : MemLp (fun s : S ↦ ((Complex.I • v) s : ℂ)) 2 lam :=
    hv.const_smul Complex.I
  have hre := covariance_re_exterior_projection hφ_mem hφ_orth hdet_ae hm h hh r u v hu hv
  have him_raw := covariance_re_exterior_projection hφ_mem hφ_orth hdet_ae hm h hh r u
    (Complex.I • v) hu hiv
  let φ₀ : Fin n → S → ℂ := fun j s ↦ φ j s
  let H := Submodule.span ℂ (Set.range φ)
  let fu : Fin m → C(S, ℂ) := Function.update h r u
  let fv : Fin m → C(S, ℂ) := Function.update h r v
  let Δ (w : Fin m → C(S, ℂ)) (X : ConfigSpace n S) (y : Fin m → S) : ℂ :=
    slaterWedge (fun i ↦ (obliqueProjCont H X.1 (w i) : S → ℂ)) y -
      slaterWedge (fun i ↦ projHOfOrthonormal lam φ₀ (w i)) y
  have hΔ_mem (w : Fin m → C(S, ℂ)) (X : ConfigSpace n S) :
      MemLp (Δ w X) 2 (piMeas m lam) :=
    (slaterWedge_memLp fun i ↦ memLp_obliqueProj_apply_cov hφ_mem X.1 (w i)).sub
      (slaterWedge_memLp fun i ↦ projHOfOrthonormal_memLp (fun j ↦ hφ_mem j) (w i))
  have him_lhs : (fun X : ConfigSpace n S ↦
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (Δ fu X y) * Δ (Function.update h r (Complex.I • v)) X y).re
        ∂(piMeas m lam)) =
      fun X : ConfigSpace n S ↦
        -(((m.factorial : ℝ))⁻¹ *
          ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).im ∂(piMeas m lam)) := by
    ext X
    have hpt : (fun y : Fin m → S ↦
        (starRingEnd ℂ (Δ fu X y) * Δ (Function.update h r (Complex.I • v)) X y).re) =
        fun y : Fin m → S ↦ -(starRingEnd ℂ (Δ fu X y) * Δ fv X y).im := by
      ext y
      have hsmul := centered_wedge_update_smul_cov hφ_mem h r Complex.I hv X y
      change Δ (Function.update h r (Complex.I • v)) X y = Complex.I * Δ fv X y at hsmul
      rw [hsmul, ← mul_assoc, mul_comm (starRingEnd ℂ (Δ fu X y)) Complex.I,
        mul_assoc, Complex.I_mul_re]
    rw [hpt, integral_neg, mul_neg]
  have him_rhs (k : ℕ) :
      (((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y) *
            piKOfOrthonormal lam φ₀ k
              (fun i ↦ (Function.update h r (Complex.I • v) i : S → ℂ)) y).re
        ∂(piMeas m lam)) =
      -(((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y) *
            piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y).im
        ∂(piMeas m lam)) := by
    have hpt : (fun y : Fin m → S ↦
        (starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y) *
          piKOfOrthonormal lam φ₀ k
            (fun i ↦ (Function.update h r (Complex.I • v) i : S → ℂ)) y).re) =
        fun y : Fin m → S ↦
          -(starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y) *
            piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y).im := by
      ext y
      have hsmul := piKOfOrthonormal_update_smul_cov (fun j ↦ hφ_mem j)
        (fun i s ↦ h i s) r Complex.I hv k y
      have hiv_eq : (fun i s ↦ (Function.update h r (Complex.I • v) i : S → ℂ) s) =
          Function.update (fun i s ↦ h i s) r (Complex.I • fun s ↦ (v s : ℂ)) := by
        ext i s; by_cases hi : i = r <;> simp [hi]
      have hv_eq : (fun i s ↦ (fv i : S → ℂ) s) =
          Function.update (fun i s ↦ h i s) r (fun s ↦ (v s : ℂ)) := by
        ext i s; by_cases hi : i = r <;> simp [fv, hi]
      rw [hiv_eq, hv_eq, hsmul, ← mul_assoc,
        mul_comm (starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y)) Complex.I,
        mul_assoc, Complex.I_mul_re]
    rw [hpt, integral_neg, mul_neg]
  have him_rhs_sum :
      (∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (n + k - m) k : ℝ) *
          (((m.factorial : ℝ))⁻¹ *
            ∫ y : Fin m → S,
              (starRingEnd ℂ (piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                  (fun i ↦ (Function.update h r u i : S → ℂ)) y) *
                piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
                  (fun i ↦ (Function.update h r (Complex.I • v) i : S → ℂ)) y).re
            ∂(piMeas m lam))) =
      -(∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (n + k - m) k : ℝ) *
          (((m.factorial : ℝ))⁻¹ *
            ∫ y : Fin m → S,
              (starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y) *
                piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y).im
            ∂(piMeas m lam))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [φ₀, fu, fv]
    rw [him_rhs k, mul_neg]
  change ∫ X : ConfigSpace n S,
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S,
          (starRingEnd ℂ (Δ fu X y) * Δ (Function.update h r (Complex.I • v)) X y).re
        ∂(piMeas m lam)
      ∂(configDppMeasure lam φ) = _ at him_raw
  rw [him_lhs, integral_neg, him_rhs_sum] at him_raw
  have him : ∫ X : ConfigSpace n S,
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).im ∂(piMeas m lam)
      ∂(configDppMeasure lam φ) =
      ∑ k ∈ Finset.Icc 1 m,
        (Nat.choose (n + k - m) k : ℝ) *
          (((m.factorial : ℝ))⁻¹ *
            ∫ y : Fin m → S,
              (starRingEnd ℂ (piKOfOrthonormal lam φ₀ k (fun i ↦ (fu i : S → ℂ)) y) *
                piKOfOrthonormal lam φ₀ k (fun i ↦ (fv i : S → ℂ)) y).im
            ∂(piMeas m lam)) := by
    linarith
  have hm_cast : (((m.factorial : ℂ))⁻¹ : ℂ) = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  have h_re_inner (X : ConfigSpace n S) :
      (((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S, starRingEnd ℂ (Δ fu X y) * Δ fv X y ∂(piMeas m lam)).re =
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).re ∂(piMeas m lam) := by
    rw [hm_cast, mul_comm, Complex.re_mul_ofReal, mul_comm,
      ← RCLike.re_to_complex,
      (integral_re (integrable_conj_mul_cov (hΔ_mem fu X) (hΔ_mem fv X))).symm]
    rfl
  have h_im_inner (X : ConfigSpace n S) :
      (((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S, starRingEnd ℂ (Δ fu X y) * Δ fv X y ∂(piMeas m lam)).im =
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).im ∂(piMeas m lam) := by
    rw [hm_cast, mul_comm, Complex.im_mul_ofReal, mul_comm,
      ← RCLike.im_to_complex,
      (integral_im (integrable_conj_mul_cov (hΔ_mem fu X) (hΔ_mem fv X))).symm]
    rfl
  have hint_re := integrable_re_centered_wedge_inner hφ_mem hφ_orth hdet_ae hm h hh r u v hu hv
  have hint_im_raw := integrable_re_centered_wedge_inner hφ_mem hφ_orth hdet_ae hm h hh r u
    (Complex.I • v) hu hiv
  have hint_im : Integrable (fun X : ConfigSpace n S ↦
      ((m.factorial : ℝ))⁻¹ *
        ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).im ∂(piMeas m lam))
      (configDppMeasure lam φ) :=
    hint_im_raw.neg.congr (Filter.Eventually.of_forall fun X ↦
      neg_eq_iff_eq_neg.mpr (congrFun him_lhs X))
  have hint_cx : Integrable (fun X : ConfigSpace n S ↦
      ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S, starRingEnd ℂ (Δ fu X y) * Δ fv X y ∂(piMeas m lam))
      (configDppMeasure lam φ) := by
    have hdecomp : (fun X : ConfigSpace n S ↦
        ((m.factorial : ℂ))⁻¹ *
          ∫ y : Fin m → S, starRingEnd ℂ (Δ fu X y) * Δ fv X y ∂(piMeas m lam)) =
        fun X : ConfigSpace n S ↦
          ((((m.factorial : ℝ))⁻¹ *
              ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).re ∂(piMeas m lam) : ℝ) : ℂ) +
            ((((m.factorial : ℝ))⁻¹ *
              ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).im ∂(piMeas m lam) : ℝ) : ℂ) *
              Complex.I := by
      ext X
      rw [← h_re_inner X, ← h_im_inner X, Complex.re_add_im]
    rw [hdecomp]
    exact hint_re.ofReal.add (hint_im.ofReal.mul_const Complex.I)
  have hfu_mem : ∀ i : Fin m, MemLp (fun s : S ↦ (fu i : S → ℂ) s) 2 lam := fun i ↦ by
    dsimp only [fu]; by_cases hi : i = r <;> simp [hi, hu, hh i]
  have hfv_mem : ∀ i : Fin m, MemLp (fun s : S ↦ (fv i : S → ℂ) s) 2 lam := fun i ↦ by
    dsimp only [fv]; by_cases hi : i = r <;> simp [hi, hv, hh i]
  change ∫ X : ConfigSpace n S,
      ((m.factorial : ℂ))⁻¹ *
        ∫ y : Fin m → S, starRingEnd ℂ (Δ fu X y) * Δ fv X y ∂(piMeas m lam)
      ∂(configDppMeasure lam φ) = _
  apply Complex.ext
  · rw [← RCLike.re_to_complex, ← integral_re hint_cx]
    simp_rw [RCLike.re_to_complex, h_re_inner]
    change ∫ X : ConfigSpace n S,
        ((m.factorial : ℝ))⁻¹ *
          ∫ y : Fin m → S, (starRingEnd ℂ (Δ fu X y) * Δ fv X y).re ∂(piMeas m lam)
        ∂(configDppMeasure lam φ) = _
    rw [hre, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : ((Nat.choose (n + k - m) k : ℂ)) = (((Nat.choose (n + k - m) k : ℝ)) : ℂ) := by
      push_cast; rfl
    have hcomm : ∀ a b : ℂ, a * b = b * a := mul_comm
    have hpi_re : (∫ y : Fin m → S,
        starRingEnd ℂ (piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r u i : S → ℂ)) y) *
          piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r v i : S → ℂ)) y
        ∂(piMeas m lam)).re =
      ∫ y : Fin m → S,
        (starRingEnd ℂ (piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r u i : S → ℂ)) y) *
          piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r v i : S → ℂ)) y).re
        ∂(piMeas m lam) := by
      simpa only [RCLike.re_to_complex] using
        (integral_re (integrable_conj_mul_cov
          (piKOfOrthonormal_memLp (fun j ↦ hφ_mem j) hfu_mem k)
          (piKOfOrthonormal_memLp (fun j ↦ hφ_mem j) hfv_mem k))).symm
    rw [hc, hcomm (((Nat.choose (n + k - m) k : ℝ)) : ℂ), Complex.re_mul_ofReal, mul_comm,
      hm_cast, hcomm (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_mul_ofReal, mul_comm,
      hpi_re]
    ring
  · rw [← RCLike.im_to_complex, ← integral_im hint_cx]
    simp_rw [RCLike.im_to_complex, h_im_inner]
    rw [him, Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hc : ((Nat.choose (n + k - m) k : ℂ)) = (((Nat.choose (n + k - m) k : ℝ)) : ℂ) := by
      push_cast; rfl
    have hcomm : ∀ a b : ℂ, a * b = b * a := mul_comm
    have hpi_im : (∫ y : Fin m → S,
        starRingEnd ℂ (piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r u i : S → ℂ)) y) *
          piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r v i : S → ℂ)) y
        ∂(piMeas m lam)).im =
      ∫ y : Fin m → S,
        (starRingEnd ℂ (piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r u i : S → ℂ)) y) *
          piKOfOrthonormal lam (fun j ↦ (φ j : S → ℂ)) k
            (fun i ↦ (Function.update h r v i : S → ℂ)) y).im
        ∂(piMeas m lam) := by
      simpa only [RCLike.im_to_complex] using
        (integral_im (integrable_conj_mul_cov
          (piKOfOrthonormal_memLp (fun j ↦ hφ_mem j) hfu_mem k)
          (piKOfOrthonormal_memLp (fun j ↦ hφ_mem j) hfv_mem k))).symm
    rw [hc, hcomm (((Nat.choose (n + k - m) k : ℝ)) : ℂ), Complex.im_mul_ofReal, mul_comm,
      hm_cast, hcomm (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ), Complex.im_mul_ofReal, mul_comm,
      hpi_im]
    ring

end Papers.arxiv_2203_04628
