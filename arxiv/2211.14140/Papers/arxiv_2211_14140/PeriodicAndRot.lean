module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2211_14140.Defs

/-!
# Periodic Orbits, $\omega$-Limit Sets, and Interval Rotations (`arXiv:2211.14140v1`)

This module develops foundational lemmas for the dynamical notions introduced in
`Papers.arxiv_2211_14140.Defs` for José Pedro Gaivão, *Hausdorff dimension of the exceptional
set of interval piecewise affine contractions* (`arXiv:2211.14140v1`), strictly inside
`namespace Papers.arxiv_2211_14140`:
1. **Periodic orbits**: nonemptiness, finiteness, disjointness, and equivalence between having
   finitely many periodic orbits and finitely many periodic points.
2. **$\omega$-limit sets**: cluster-point characterization, closedness, forward-iterate invariance,
   eventual containment in closed sets, and identification of $\omega(f, x)$ for periodic points
   and asymptotically periodic subsequences.
3. **Asymptotic periodicity**: invariance under topological conjugacy by a homeomorphism.
4. **Interval rotations and rotational perturbations**: group laws, bundled bijection
   `intervalRotEquiv`, bijectivity of `intervalRot`, composition laws for `rotPerturb`, and
   parameter-shift covariance of `exceptionalSet`.

## Main declarations

- `Papers.arxiv_2211_14140.IsPeriodicOrbit.nonempty`
- `Papers.arxiv_2211_14140.range_iterate_eq_image_range_of_isPeriodicPt`
- `Papers.arxiv_2211_14140.isPeriodicOrbit_of_isPeriodicPt`
- `Papers.arxiv_2211_14140.IsPeriodicOrbit.finite`
- `Papers.arxiv_2211_14140.eq_of_isPeriodicOrbit_of_nonempty_inter`
- `Papers.arxiv_2211_14140.finite_setOf_isPeriodicOrbit_iff`
- `Papers.arxiv_2211_14140.mem_omegaLimitPt_iff_mapClusterPt`
- `Papers.arxiv_2211_14140.isClosed_omegaLimitPt`
- `Papers.arxiv_2211_14140.omegaLimitPt_subset_of_isClosed_of_eventually`
- `Papers.arxiv_2211_14140.omegaLimitPt_iterate`
- `Papers.arxiv_2211_14140.omegaLimitPt_eq_range_of_isPeriodicPt`
- `Papers.arxiv_2211_14140.omegaLimitPt_eq_orbit_of_tendsto_mod`
- `Papers.arxiv_2211_14140.isAsymptoticallyPeriodic_conj_iff`
- `Papers.arxiv_2211_14140.intervalRot_zero`, `Papers.arxiv_2211_14140.intervalRot_intCast`
- `Papers.arxiv_2211_14140.intervalRot_comp_intervalRot`
- `Papers.arxiv_2211_14140.intervalRot_apply_intervalRot`
- `Papers.arxiv_2211_14140.intervalRot_neg_comp_self`
- `Papers.arxiv_2211_14140.intervalRotEquiv`, `Papers.arxiv_2211_14140.bijective_intervalRot`
- `Papers.arxiv_2211_14140.rotPerturb_zero`, `Papers.arxiv_2211_14140.rotPerturb_rotPerturb`
- `Papers.arxiv_2211_14140.exceptionalSet_rotPerturb_add`

## Source correspondence

- Section 1 (`thmA`, `thmB`): basic properties of periodic orbits, $\omega$-limit sets,
  asymptotic periodicity under topological conjugacy, interval rotations $R_\delta$,
  rotational perturbations $f_\delta = R_\delta \circ f$, and parameter-shift covariance of
  $\mathcal{E}_f$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter
open scoped Topology

/-! ### 1. Periodic Orbits, $\omega$-Limit Sets, and Asymptotic Periodicity -/

section AsymptoticPeriodicity

variable {X Y : Type*}

/-- Every periodic orbit is nonempty. -/
theorem IsPeriodicOrbit.nonempty {f : X → X} {O : Set X} (h : IsPeriodicOrbit f O) :
    O.Nonempty := by
  obtain ⟨x, _, rfl⟩ := isPeriodicOrbit_iff.mp h
  exact ⟨x, 0, rfl⟩

/-- The forward orbit of a periodic point $x$ of positive period $p$ coincides with the finite
image $\{f^j(x) : 0 \le j < p\}$. -/
theorem range_iterate_eq_image_range_of_isPeriodicPt [DecidableEq X] {f : X → X} {p : ℕ} {x : X}
    (hp : 0 < p) (hx : Function.IsPeriodicPt f p x) :
    Set.range (fun n : ℕ ↦ f^[n] x) = ((Finset.range p).image fun j ↦ f^[j] x : Set X) := by
  ext y
  simp only [mem_range, Finset.coe_image, mem_image, Finset.mem_coe, Finset.mem_range]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n % p, Nat.mod_lt n hp, (hx.iterate_mod_apply n).trans hn⟩,
    fun ⟨j, _, hj⟩ ↦ ⟨j, hj⟩⟩

/-- Every periodic point of positive period generates a periodic orbit. -/
theorem isPeriodicOrbit_of_isPeriodicPt {f : X → X} {p : ℕ} {x : X}
    (hp : 0 < p) (hx : Function.IsPeriodicPt f p x) :
    IsPeriodicOrbit f (Set.range fun n : ℕ ↦ f^[n] x) :=
  isPeriodicOrbit_iff.mpr ⟨x, Function.mk_mem_periodicPts hp hx, rfl⟩

/-- Every periodic orbit is a finite set. -/
theorem IsPeriodicOrbit.finite {f : X → X} {O : Set X} (h : IsPeriodicOrbit f O) : O.Finite := by
  classical
  obtain ⟨x, ⟨p, hp, hx⟩, rfl⟩ := isPeriodicOrbit_iff.mp h
  rw [range_iterate_eq_image_range_of_isPeriodicPt hp hx]
  exact Finset.finite_toSet _

private lemma range_iterate_iterate_of_isPeriodicPt {f : X → X} {p : ℕ} {x : X}
    (hp : 0 < p) (hx : Function.IsPeriodicPt f p x) (m : ℕ) :
    Set.range (fun n : ℕ ↦ f^[n] (f^[m] x)) = Set.range (fun n : ℕ ↦ f^[n] x) := by
  ext y
  simp only [Set.mem_range]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n + m, ?_⟩, fun ⟨n, hn⟩ ↦ ?_⟩
  · rw [Function.iterate_add_apply, hn]
  · have hmp : m ≤ m * p := Nat.le_mul_of_pos_right m hp
    refine ⟨n + (m * p - m), ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_assoc, Nat.sub_add_cancel hmp,
      Function.iterate_add_apply, (hx.const_mul m).eq, hn]

/-- Two periodic orbits with nonempty intersection are equal. -/
theorem eq_of_isPeriodicOrbit_of_nonempty_inter {f : X → X} {O₁ O₂ : Set X}
    (h₁ : IsPeriodicOrbit f O₁) (h₂ : IsPeriodicOrbit f O₂) (hinter : (O₁ ∩ O₂).Nonempty) :
    O₁ = O₂ := by
  obtain ⟨x₁, ⟨p₁, hp₁, hx₁⟩, rfl⟩ := isPeriodicOrbit_iff.mp h₁
  obtain ⟨x₂, ⟨p₂, hp₂, hx₂⟩, rfl⟩ := isPeriodicOrbit_iff.mp h₂
  obtain ⟨z, ⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := hinter
  dsimp only at hm₁ hm₂
  rw [← range_iterate_iterate_of_isPeriodicPt hp₁ hx₁ m₁, hm₁, ← hm₂,
    range_iterate_iterate_of_isPeriodicPt hp₂ hx₂ m₂]

/-- A map $f : X \to X$ has finitely many periodic orbits if and only if its set of periodic points
is finite. -/
theorem finite_setOf_isPeriodicOrbit_iff {f : X → X} :
    {O : Set X | IsPeriodicOrbit f O}.Finite ↔ (Function.periodicPts f).Finite := by
  refine ⟨fun hfin ↦ (hfin.sUnion fun O hO ↦ hO.finite).subset fun x hx ↦ ?_, fun hfin ↦ ?_⟩
  · exact Set.mem_sUnion.mpr
      ⟨Set.range fun n : ℕ ↦ f^[n] x, isPeriodicOrbit_iff.mpr ⟨x, hx, rfl⟩, 0, rfl⟩
  · refine (hfin.image fun x : X ↦ Set.range fun n : ℕ ↦ f^[n] x).subset ?_
    intro O hO
    obtain ⟨x, hx, rfl⟩ := isPeriodicOrbit_iff.mp hO
    exact ⟨x, hx, rfl⟩

/-- A point $y$ lies in $\omega(f, x)$ if and only if $y$ is a cluster point of the forward orbit
$n \mapsto f^n(x)$ as $n \to \infty$. -/
theorem mem_omegaLimitPt_iff_mapClusterPt [TopologicalSpace X] {f : X → X} {x y : X} :
    y ∈ omegaLimitPt f x ↔ MapClusterPt y Filter.atTop (fun n : ℕ ↦ f^[n] x) := by
  rw [omegaLimitPt_def]
  exact mem_omegaLimit_singleton_iff_mapClusterPt Filter.atTop (fun n z ↦ f^[n] z) x y

/-- The $\omega$-limit set $\omega(f, x)$ is closed. -/
theorem isClosed_omegaLimitPt [TopologicalSpace X] (f : X → X) (x : X) :
    IsClosed (omegaLimitPt f x) := by
  rw [omegaLimitPt_def]
  exact isClosed_omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x}

/-- If a closed set $K$ eventually contains the forward orbit of $x$, then
$\omega(f, x) \subseteq K$. -/
theorem omegaLimitPt_subset_of_isClosed_of_eventually [TopologicalSpace X] {f : X → X} {x : X}
    {K : Set X} (hK : IsClosed K) (hev : ∀ᶠ n in Filter.atTop, f^[n] x ∈ K) :
    omegaLimitPt f x ⊆ K := by
  rw [omegaLimitPt_def]
  refine (omegaLimit_subset_closure_image2 _ _ _ hev).trans (closure_minimal ?_ hK)
  rintro _ ⟨n, hn, _, rfl, rfl⟩
  exact hn

/-- Invariance of $\omega(f, x)$ along forward iterates: $\omega(f, f^m(x)) = \omega(f, x)$. -/
@[simp]
theorem omegaLimitPt_iterate [TopologicalSpace X] (f : X → X) (m : ℕ) (x : X) :
    omegaLimitPt f (f^[m] x) = omegaLimitPt f x := by
  ext y
  simp only [mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently,
    Filter.frequently_atTop]
  constructor
  · intro h s hs N
    obtain ⟨n, hn, hmem⟩ := h s hs N
    exact ⟨n + m, by omega, by rwa [Function.iterate_add_apply]⟩
  · intro h s hs N
    obtain ⟨k, hk, hmem⟩ := h s hs (N + m)
    refine ⟨k - m, by omega, ?_⟩
    rwa [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]

/-- In a Hausdorff space, the $\omega$-limit set of a periodic point $z$ of positive period $p$ is
its periodic orbit $\{f^n(z) : n \in \mathbb{N}\}$. -/
theorem omegaLimitPt_eq_range_of_isPeriodicPt [TopologicalSpace X] [T2Space X] {f : X → X}
    {p : ℕ} {z : X} (hp : 0 < p) (hz : Function.IsPeriodicPt f p z) :
    omegaLimitPt f z = Set.range fun n : ℕ ↦ f^[n] z := by
  classical
  apply Set.Subset.antisymm
  · rw [omegaLimitPt_def]
    have hfin : (Set.range fun n : ℕ ↦ f^[n] z).Finite := by
      rw [range_iterate_eq_image_range_of_isPeriodicPt hp hz]
      exact Finset.finite_toSet _
    have hsub : Set.image2 (fun n y ↦ f^[n] y) Set.univ {z} ⊆
        Set.range fun n : ℕ ↦ f^[n] z := by
      rintro _ ⟨n, _, _, rfl, rfl⟩
      exact ⟨n, rfl⟩
    exact (omegaLimit_subset_closure_image2 _ _ _ Filter.univ_mem).trans
      (closure_minimal hsub hfin.isClosed)
  · rintro _ ⟨j, rfl⟩
    simp only [mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently,
      Filter.frequently_atTop]
    intro s hs N
    have hNp : N ≤ N * p := Nat.le_mul_of_pos_right N hp
    refine ⟨j + N * p, by omega, ?_⟩
    rw [Function.iterate_add_apply, (hz.const_mul N).eq]
    exact mem_of_mem_nhds hs

/-- In a Hausdorff space, if $z$ is a periodic point of $f$ of positive period $p$, the subsequence
$f^{np + q}(x)$ converges to $z$, and $f$ is continuous at $f^r(z)$ for each $0 \le r < p$, then
$\omega(f, x)$ equals the periodic orbit of $z$. -/
theorem omegaLimitPt_eq_orbit_of_tendsto_mod [TopologicalSpace X] [T2Space X] {f : X → X}
    {p q : ℕ} {x z : X} (hp : 0 < p) (hz : Function.IsPeriodicPt f p z)
    (htend : Filter.Tendsto (fun n : ℕ ↦ f^[n * p + q] x) Filter.atTop (nhds z))
    (hcont : ∀ r < p, ContinuousAt f (f^[r] z)) :
    omegaLimitPt f x = Set.range fun j : ℕ ↦ f^[j] z := by
  have hcont_all : ∀ j : ℕ, ContinuousAt f (f^[j] z) := fun j ↦ by
    rw [← hz.iterate_mod_apply j]
    exact hcont (j % p) (Nat.mod_lt j hp)
  have htend_all :
      ∀ j : ℕ, Filter.Tendsto (fun n : ℕ ↦ f^[n * p + q + j] x) Filter.atTop (nhds (f^[j] z)) := by
    intro j
    induction j with
    | zero => simpa using htend
    | succ j ih =>
      have hstep : (fun n : ℕ ↦ f^[n * p + q + (j + 1)] x) =
          fun n : ℕ ↦ f (f^[n * p + q + j] x) := by
        ext n
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
      rw [hstep, Function.iterate_succ_apply']
      exact (hcont_all j).tendsto.comp ih
  apply Set.Subset.antisymm
  · intro y hy
    by_contra hy_not
    have hsep : ∀ r : Fin p, ∃ U ∈ nhds y, ∃ N : ℕ, ∀ n ≥ N, f^[n * p + q + r.1] x ∉ U := by
      intro r
      have hyr : y ≠ f^[r.1] z := fun h ↦ hy_not ⟨r.1, h.symm⟩
      obtain ⟨U, V, hUo, hVo, hyU, hzV, hdisj⟩ := t2_separation hyr
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((htend_all r.1).eventually (hVo.mem_nhds hzV))
      exact ⟨U, hUo.mem_nhds hyU, N, fun n hn hmem ↦ Set.disjoint_left.mp hdisj hmem (hN n hn)⟩
    choose U hU N hN using hsep
    have hU_inter : (⋂ r : Fin p, U r) ∈ nhds y := Filter.iInter_mem.mpr hU
    let N₀ : ℕ := Finset.univ.sup N
    obtain ⟨m, hm_ge, hm_mem⟩ :=
      (Filter.frequently_atTop.mp
        (mapClusterPt_iff_frequently.mp (mem_omegaLimitPt_iff_mapClusterPt.mp hy) _ hU_inter))
        (N₀ * p + q)
    let n : ℕ := (m - q) / p
    let r : Fin p := ⟨(m - q) % p, Nat.mod_lt _ hp⟩
    have hdiv : n * p + r.1 = m - q := by
      dsimp [n, r]
      rw [Nat.mul_comm]
      exact Nat.div_add_mod (m - q) p
    have hm_eq : n * p + q + r.1 = m := by omega
    have hN₀_le : N₀ ≤ n := by
      have hmul : N₀ * p < (n + 1) * p := by
        have := r.2
        calc N₀ * p ≤ m - q := by omega
          _ = n * p + r.1 := hdiv.symm
          _ < (n + 1) * p := by ring_nf; omega
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)
    exact hN r n ((Finset.le_sup (Finset.mem_univ r)).trans hN₀_le)
      (hm_eq ▸ Set.mem_iInter.mp hm_mem r)
  · rintro _ ⟨j, rfl⟩
    simp only [mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently,
      Filter.frequently_atTop]
    intro s hs N
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp ((htend_all j).eventually hs)
    let n : ℕ := max n₀ N
    have hnp : N ≤ n * p := (le_max_right n₀ N).trans (Nat.le_mul_of_pos_right n hp)
    exact ⟨n * p + q + j, by omega, hn₀ n (le_max_left n₀ N)⟩

private lemma conj_iterate [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (f : X → X)
    (n : ℕ) (x : X) :
    (e ∘ f ∘ e.symm)^[n] (e x) = e (f^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih]

private lemma image_omegaLimitPt_subset_conj [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : X → X) (x : X) :
    e '' omegaLimitPt f x ⊆ omegaLimitPt (e ∘ f ∘ e.symm) (e x) := by
  rw [omegaLimitPt_def, omegaLimitPt_def]
  have hm : MapsTo e (omegaLimit Filter.atTop (fun n y ↦ f^[n] y) {x})
      (omegaLimit Filter.atTop (fun n y ↦ (e ∘ f ∘ e.symm)^[n] y) {e x}) :=
    mapsTo_omegaLimit _ (mapsTo_singleton.mpr rfl)
      (fun n z ↦ (conj_iterate e f n z).symm) e.continuous
  exact hm.image_subset

private lemma omegaLimitPt_conj [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)
    (f : X → X) (x : X) :
    omegaLimitPt (e ∘ f ∘ e.symm) (e x) = e '' omegaLimitPt f x := by
  apply Set.Subset.antisymm
  · intro y hy
    have hsymm : e.symm ∘ (e ∘ f ∘ e.symm) ∘ e.symm.symm = f := by ext z; simp
    have hsub := image_omegaLimitPt_subset_conj e.symm (e ∘ f ∘ e.symm) (e x)
    rw [hsymm, e.symm_apply_apply] at hsub
    exact ⟨e.symm y, hsub ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  · exact image_omegaLimitPt_subset_conj e f x

private lemma isAsymptoticallyPeriodic_conj [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {f : X → X} (hf : IsAsymptoticallyPeriodic f) :
    IsAsymptoticallyPeriodic (e ∘ f ∘ e.symm) := by
  rcases isAsymptoticallyPeriodic_iff.mp hf with ⟨hfin, horb⟩
  rw [finite_setOf_isPeriodicOrbit_iff] at hfin
  refine isAsymptoticallyPeriodic_iff.mpr ⟨finite_setOf_isPeriodicOrbit_iff.mpr ?_, fun y ↦ ?_⟩
  · refine (hfin.image e).subset fun y hy ↦ ?_
    rcases hy with ⟨p, hp, hyp⟩
    refine ⟨e.symm y, ⟨p, hp, ?_⟩, e.apply_symm_apply y⟩
    apply e.injective
    rw [← conj_iterate e f p (e.symm y), e.apply_symm_apply]
    exact hyp.eq
  · obtain ⟨z, ⟨p, hp, hz⟩, hz_orb⟩ := isPeriodicOrbit_iff.mp (horb (e.symm y))
    refine isPeriodicOrbit_iff.mpr ⟨e z, ⟨p, hp, ?_⟩, ?_⟩
    · change (e ∘ f ∘ e.symm)^[p] (e z) = e z
      rw [conj_iterate, hz.eq]
    · have hy_eq : y = e (e.symm y) := (e.apply_symm_apply y).symm
      rw [hy_eq, omegaLimitPt_conj, hz_orb]
      ext w
      simp only [Set.mem_image, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨n, conj_iterate e f n z⟩
      · rintro ⟨n, rfl⟩
        exact ⟨f^[n] z, ⟨n, rfl⟩, (conj_iterate e f n z).symm⟩

/-- Asymptotic periodicity is invariant under topological conjugacy by a homeomorphism. -/
theorem isAsymptoticallyPeriodic_conj_iff [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {f : X → X} :
    IsAsymptoticallyPeriodic (e ∘ f ∘ e.symm) ↔ IsAsymptoticallyPeriodic f := by
  constructor
  · intro hg
    have h := isAsymptoticallyPeriodic_conj e.symm hg
    have hsymm : e.symm ∘ (e ∘ f ∘ e.symm) ∘ e.symm.symm = f := by ext x; simp
    rwa [hsymm] at h
  · exact isAsymptoticallyPeriodic_conj e

end AsymptoticPeriodicity

/-! ### 2. Interval Rotations, Rotational Perturbations, and Exceptional Sets -/

section IntervalRotations

/-- Rotation by angle $0$ on $[0, 1)$ is the identity map. -/
@[simp]
theorem intervalRot_zero : intervalRot 0 = id := by
  ext x
  simp [Int.fract_eq_self.mpr x.2]

/-- Rotation by any integer angle $m \in \mathbb{Z}$ on $[0, 1)$ is the identity map. -/
@[simp]
theorem intervalRot_intCast (m : ℤ) : intervalRot (m : ℝ) = id := by
  ext x
  simp [Int.fract_add_intCast, Int.fract_eq_self.mpr x.2]

/-- Composition law $R_{\delta_1} \circ R_{\delta_2} = R_{\delta_1 + \delta_2}$ for interval
rotations. -/
theorem intervalRot_comp_intervalRot (δ₁ δ₂ : ℝ) :
    intervalRot δ₁ ∘ intervalRot δ₂ = intervalRot (δ₁ + δ₂) := by
  ext x
  simp [add_assoc, add_comm δ₁ δ₂]

/-- Pointwise composition law $R_{\delta_1}(R_{\delta_2}(x)) = R_{\delta_1 + \delta_2}(x)$. -/
theorem intervalRot_apply_intervalRot (δ₁ δ₂ : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    intervalRot δ₁ (intervalRot δ₂ x) = intervalRot (δ₁ + δ₂) x :=
  congr_fun (intervalRot_comp_intervalRot δ₁ δ₂) x

/-- Inverse composition identity $R_{-\delta} \circ R_\delta = \mathrm{id}$. -/
theorem intervalRot_neg_comp_self (δ : ℝ) : intervalRot (-δ) ∘ intervalRot δ = id := by
  rw [intervalRot_comp_intervalRot, neg_add_cancel, intervalRot_zero]

/-- Bundled bijection `Set.Ico (0 : ℝ) 1 ≃ Set.Ico (0 : ℝ) 1` induced by `intervalRot δ`. -/
noncomputable def intervalRotEquiv (δ : ℝ) : Set.Ico (0 : ℝ) 1 ≃ Set.Ico (0 : ℝ) 1 where
  toFun := intervalRot δ
  invFun := intervalRot (-δ)
  left_inv x := congr_fun (intervalRot_neg_comp_self δ) x
  right_inv x := by simpa using congr_fun (intervalRot_neg_comp_self (-δ)) x

lemma intervalRotEquiv_def (δ : ℝ) :
    intervalRotEquiv δ = ⟨intervalRot δ, intervalRot (-δ),
      fun x ↦ congr_fun (intervalRot_neg_comp_self δ) x,
      fun x ↦ by simpa using congr_fun (intervalRot_neg_comp_self (-δ)) x⟩ := by rfl

/-- Evaluation of `intervalRotEquiv δ` agrees with `intervalRot δ`. -/
@[simp, grind =]
theorem intervalRotEquiv_apply (δ : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    intervalRotEquiv δ x = intervalRot δ x := by rfl

/-- Evaluation of `(intervalRotEquiv δ).symm` agrees with `intervalRot (-δ)`. -/
@[simp, grind =]
theorem intervalRotEquiv_symm_apply (δ : ℝ) (x : Set.Ico (0 : ℝ) 1) :
    (intervalRotEquiv δ).symm x = intervalRot (-δ) x := by rfl

/-- Every interval rotation `intervalRot δ` is bijective on $[0, 1)$. -/
theorem bijective_intervalRot (δ : ℝ) : Function.Bijective (intervalRot δ) :=
  (intervalRotEquiv δ).bijective

/-- Rotational perturbation by angle $0$ leaves $f$ unchanged. -/
@[simp]
theorem rotPerturb_zero (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) : rotPerturb f 0 = f := by
  ext x
  simp [rotPerturb_apply, congr_fun intervalRot_zero (f x)]

/-- Iterated rotational perturbations add their angles: $(f_{\delta_1})_{\delta_2} =
f_{\delta_1 + \delta_2}$. -/
theorem rotPerturb_rotPerturb (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (δ₁ δ₂ : ℝ) :
    rotPerturb (rotPerturb f δ₁) δ₂ = rotPerturb f (δ₁ + δ₂) := by
  ext x
  simp [rotPerturb_apply, intervalRot_apply_intervalRot, add_comm δ₁ δ₂]

/-- Parameter shift covariance $\mathcal{E}_f = \mathcal{E}_{f_\delta} + \delta$ of the exceptional
set under rotational perturbation. -/
theorem exceptionalSet_rotPerturb_add (f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1) (δ : ℝ) :
    exceptionalSet f = (fun η ↦ η + δ) '' exceptionalSet (rotPerturb f δ) := by
  ext ξ
  simp only [mem_exceptionalSet_iff, Set.mem_image]
  refine ⟨fun hξ ↦ ⟨ξ - δ, ?_, sub_add_cancel ξ δ⟩, fun ⟨η, hη, hηξ⟩ ↦ ?_⟩
  · rwa [rotPerturb_rotPerturb, add_sub_cancel]
  · subst hηξ
    rwa [rotPerturb_rotPerturb, add_comm δ η] at hη

end IntervalRotations

end Papers.arxiv_2211_14140
