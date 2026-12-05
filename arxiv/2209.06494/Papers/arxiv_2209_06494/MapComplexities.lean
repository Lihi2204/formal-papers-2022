module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Abolfazl Aghili, Hanieh Mirebrahimi,
   Ameneh Babaee, "On the Targeted Complexity of a Map", arXiv:2209.06494 (v1),
   https://arxiv.org/abs/2209.06494. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Homotopy.RelativeTopologicalComplexity
public import PaperLib.Topology.Homotopy.HigherTopologicalComplexity
public import Papers.arxiv_2209_06494.HomotopicDistance

import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere

/-!
# Topological Complexities of a Continuous Map

This module formalizes the classical topological complexities of a continuous map $f : X \to Y$
recalled in Section 2 of Aghili, Mirebrahimi, and Babaee (`arXiv:2209.06494v1`), reusing the
canonical `PaperLib` formalizations (`TauCeti.mapPathEndpoints`,
`TauCeti.mapTopologicalComplexity`, `TauCeti.HigherHomotopicCover`,
`TauCeti.relativeTopologicalComplexity`, and `TauCeti.normalizedLSCategory_sphere`):

- Pavešić's sectional number $\mathrm{sec}(p)$ (`sectionalNumber`) via increasing sequences of open
  subsets with strict sections on consecutive differences, Pavešić's topological complexity of a
  map $\mathrm{TC}^P(f)$ (`pavesicMapTC`), its open-cover fibration counterpart
  $\mathrm{Secat}(\pi_f)$ (`pavesicFibrationTC`, recalling `TauCeti.mapTopologicalComplexity`),
  and the non-trivial computation $\mathrm{TC}^P(\mathrm{id}_{S^1}) = 1$ (`pavesicMapTC_id_circle`).
- Scott's pullback topological complexity $\mathrm{TC}^S(f)$ (`scottMapTC`), its identification
  with the homotopic distance $D(f \circ p_1, f \circ p_2)$ (`scottMapTC_eq_homotopicDistance₂`),
  its identification with Murillo and Wu's $f$-sectional category invariant
  $\mathrm{TC}^{MW}(f)$ (`murilloWuMapTC_eq_scottMapTC`), Scott's upper bounds
  $\mathrm{TC}^S(f) \le \min\{\mathrm{TC}(X), \mathrm{TC}(Y)\}$, and the nullhomotopy
  criterion $\mathrm{TC}^S(f) = 0 \iff f \simeq *$.
- Scott's mixed topological complexity $\mathrm{TC}^{1/2}(f)$ (`mixedMapTC`) and the unconditional
  chain of inequalities
  $\mathrm{TC}^S(f) = \mathrm{TC}^{MW}(f) \le \mathrm{TC}^{1/2}(f) \le \mathrm{Secat}(\pi_f)$
  (Equation `(1)` in the paper), together with the equality $\mathrm{Secat}(\pi_f) = \mathrm{TC}(Y)$
  for a Hurewicz fibration admitting a homotopy section.
- Short's relative topological complexity $\mathrm{TC}(X, B)$ (`shortRelativeTC`) and the $2$-sphere
  Lusternik--Schnirelmann category $\mathrm{cat}(S^2) = 1$.

## Main declarations

- `Papers.arxiv_2209_06494.IncreasingOpenChainCover`,
  `Papers.arxiv_2209_06494.sectionalNumber`,
  `Papers.arxiv_2209_06494.sectionalNumber_le_strictSectionalCategory`: Pavešić's increasing-open
  sectional number and comparison with strict sectional category.
- `Papers.arxiv_2209_06494.pavesicEndpoints`,
  `Papers.arxiv_2209_06494.isHurewiczFibration_pavesicEndpoints`,
  `Papers.arxiv_2209_06494.pavesicMapTC`,
  `Papers.arxiv_2209_06494.pavesicFibrationTC`,
  `Papers.arxiv_2209_06494.pavesicFibrationTC_eq_topologicalComplexity_codomain`,
  `Papers.arxiv_2209_06494.pavesicMapTC_id_circle`: Pavešić's endpoint map
  $\pi_f : X^I \to X \times Y$ and map complexity.
- `Papers.arxiv_2209_06494.ScottMotionPlannerOn`, `Papers.arxiv_2209_06494.scottMapTC`,
  `Papers.arxiv_2209_06494.scottMapTC_eq_homotopicDistance₂`,
  `Papers.arxiv_2209_06494.murilloWuMapTC`,
  `Papers.arxiv_2209_06494.murilloWuMapTC_eq_scottMapTC`,
  `Papers.arxiv_2209_06494.scottMapTC_eq_zero_iff`: Scott and Murillo--Wu map complexities.
- `Papers.arxiv_2209_06494.MixedMotionPlannerOn`, `Papers.arxiv_2209_06494.mixedMapTC`,
  `Papers.arxiv_2209_06494.scottMapTC_le_mixedMapTC`,
  `Papers.arxiv_2209_06494.mixedMapTC_le_pavesicFibrationTC`: mixed map complexity and
  inequality `(1)`.
- `Papers.arxiv_2209_06494.shortRelativeTC`, `Papers.arxiv_2209_06494.Sphere2`,
  `Papers.arxiv_2209_06494.normalizedLSCategory_sphere2`: Short's relative complexity and $S^2$.
-/

public section

open Set ContinuousMap TopologicalSpace Topology
open scoped unitInterval

namespace Papers.arxiv_2209_06494

/-! ### 1. Pavešić's Sectional Number and Map Complexity `TC^P(f)` -/

section SectionalNumber

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]

/-- An increasing sequence of `n + 1` open subsets `∅ = U_0 ⊆ U_1 ⊆ ⋯ ⊆ U_n = B` such that
each consecutive difference `U_{i+1} \ U_i` admits a strict continuous section of `p : C(E, B)`
(Aghili--Mirebrahimi--Babaee, Section 2, Definition after Pavešić `[11, p. 3]`). -/
structure IncreasingOpenChainCover (p : C(E, B)) (n : ℕ) where
  /-- Increasing chain of open subsets of `B`. -/
  opens : Fin (n + 1) → Opens B
  /-- Initial open set is empty. -/
  zero_eq : opens 0 = ⊥
  /-- Terminal open set is the whole base `B`. -/
  last_eq : opens (Fin.last n) = ⊤
  /-- Monotonicity of the chain. -/
  mono : Monotone opens
  /-- Each consecutive difference admits a strict continuous section of `p`. -/
  hasStrictSection :
    ∀ i : Fin n, p.HasStrictSectionOn ((opens i.succ : Set B) \ (opens i.castSucc : Set B))

/-- **Normalized Pavešić sectional number** `sec(p)` (Section 2, Definition): the minimal integer
`n` for which `B` admits an increasing open filtration `∅ = U_0 ⊆ ⋯ ⊆ U_{n+1} = B` with strict
sections on each difference `U_{i+1} \ U_i` (`0` when `B` is empty, `⊤` if none exists). -/
@[expose] noncomputable def sectionalNumber (p : C(E, B)) : ℕ∞ :=
  (⨅ (n : ℕ) (_ : Nonempty (IncreasingOpenChainCover p n)), (n : ℕ∞)) - 1

/-- Any strict open sectional cover of `B` of size `n` yields an increasing open chain cover of
length `n` by taking cumulative unions `U_k = ⋃_{j < k} V_j`. -/
theorem sectionalNumber_le_strictSectionalCategory (p : C(E, B)) :
    sectionalNumber p ≤ TauCeti.strictSectionalCategory p := by
  rcases isEmpty_or_nonempty B with hemp | hne
  · have hc : IncreasingOpenChainCover p 0 := {
      opens := fun _ ↦ ⊥
      zero_eq := rfl
      last_eq := Opens.ext (eq_empty_of_isEmpty _).symm
      mono := fun _ _ _ ↦ le_rfl
      hasStrictSection := fun i ↦ i.elim0 }
    have hcnt : (⨅ (n : ℕ) (_ : Nonempty (IncreasingOpenChainCover p n)), (n : ℕ∞)) ≤ 0 :=
      iInf_le_of_le 0
        (iInf_le (fun _ : Nonempty (IncreasingOpenChainCover p 0) ↦ (0 : ℕ∞)) ⟨hc⟩)
    rw [sectionalNumber, nonpos_iff_eq_zero.mp hcnt]
    simp
  · rw [TauCeti.strictSectionalCategory_def]
    cases hcov : TauCeti.strictSectionalCategoryCount p univ with
    | top => simp
    | coe m =>
      rw [TauCeti.strictSectionalCategoryCount_def, iInf_subtype'] at hcov
      have hne_sub : Nonempty {k : ℕ // Nonempty (TauCeti.StrictSectionalCover p univ k)} := by
        by_contra hemp
        have := not_nonempty_iff.mp hemp
        simp at hcov
      obtain ⟨⟨k, ⟨c⟩⟩, hk⟩ := ENat.exists_eq_iInf
        fun k : {k : ℕ // Nonempty (TauCeti.StrictSectionalCover p univ k)} ↦ (k.1 : ℕ∞)
      have hk_eq : k = m := Nat.cast_inj.mp (hk.trans hcov)
      subst hk_eq
      have hm_ne : k ≠ 0 := by
        rintro rfl
        exact univ_nonempty.ne_empty (TauCeti.StrictSectionalCover.nonempty_zero_iff.mp ⟨c⟩)
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm_ne
      let U : Fin (n + 2) → Opens B := fun r ↦
        ⨆ (j : Fin (n + 1)) (_ : (j : ℕ) < (r : ℕ)), c.opens j
      have hc_chain : IncreasingOpenChainCover p (n + 1) := {
        opens := U
        zero_eq := by
          ext x
          simp [U]
        last_eq := by
          ext x
          simp only [U, Fin.val_last, Opens.coe_iSup, mem_iUnion, exists_prop, Opens.coe_top,
            mem_univ, iff_true]
          obtain ⟨j, hj⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ x))
          exact ⟨j, j.2, hj⟩
        mono := by
          intro a b hab
          exact iSup₂_le fun j hj ↦ le_iSup₂_of_le j (lt_of_lt_of_le hj hab) le_rfl
        hasStrictSection := fun i ↦ by
          refine (c.hasStrictSection i).mono ?_
          intro x hx
          simp only [U, Fin.val_succ, Fin.val_castSucc, Opens.coe_iSup, mem_iUnion, exists_prop,
            mem_sdiff, not_exists, not_and] at hx
          obtain ⟨⟨j, hj_lt, hxj⟩, hnot⟩ := hx
          have hjeq : j = i := by
            ext
            have : ¬ ((j : ℕ) < (i : ℕ)) := fun hlt ↦ hnot j hlt hxj
            omega
          rwa [← hjeq] }
      have hle :
          (⨅ (r : ℕ) (_ : Nonempty (IncreasingOpenChainCover p r)), (r : ℕ∞)) ≤
            ((n + 1 : ℕ) : ℕ∞) :=
        iInf_le_of_le (n + 1)
          (iInf_le (fun _ : Nonempty (IncreasingOpenChainCover p (n + 1)) ↦
            ((n + 1 : ℕ) : ℕ∞)) ⟨hc_chain⟩)
      exact tsub_le_tsub_right hle 1

/-- Sectional number vanishes on an empty base space. -/
@[simp] theorem sectionalNumber_of_isEmpty [IsEmpty B] (p : C(E, B)) :
    sectionalNumber p = 0 := by
  have hle := sectionalNumber_le_strictSectionalCategory p
  rw [TauCeti.strictSectionalCategory_of_isEmpty] at hle
  exact nonpos_iff_eq_zero.mp hle

end SectionalNumber

/-- For a Hurewicz fibration `p : C(E, B)`, `sectionalNumber p ≤ TauCeti.sectionalCategory p`. -/
theorem sectionalNumber_le_sectionalCategory_of_isHurewiczFibration.{u, v, w}
    {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
    (hp : TauCeti.IsHurewiczFibration.{max v w} p) :
    sectionalNumber p ≤ TauCeti.sectionalCategory p := by
  have hpv : TauCeti.IsHurewiczFibration.{v} p := hp.down
  rw [← hpv.strictSectionalCategory_eq]
  exact sectionalNumber_le_strictSectionalCategory p

/-- Pavešić's endpoint evaluation map `\pi_f : C(I, X) → X × Y` sending a path `\alpha` to
`(\alpha(0), f(\alpha(1)))` (Aghili--Mirebrahimi--Babaee, Section 2, Definition `[11]`),
recalling `TauCeti.mapPathEndpoints`. -/
public abbrev pavesicEndpoints {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : C(C(I, X), X × Y) :=
  TauCeti.mapPathEndpoints f

/-- **Pavešić's topological complexity of a map** `TC^P(f) := sec(\pi_f)` via increasing open
filtrations (Aghili--Mirebrahimi--Babaee, Section 2, Definition `[11]`). -/
@[expose] noncomputable def pavesicMapTC {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : ℕ∞ :=
  sectionalNumber (pavesicEndpoints f)

/-- **Fibration (open-cover) Pavešić map complexity** `Secat(\pi_f)`, recalling
`TauCeti.mapTopologicalComplexity f`; satisfies `TC^P(f) ≤ Secat(\pi_f)` whenever `f` is a
fibration (Aghili--Mirebrahimi--Babaee, Section 2, line 166 & Section 4, line 370). -/
public noncomputable abbrev pavesicFibrationTC {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : ℕ∞ :=
  TauCeti.mapTopologicalComplexity f

theorem pavesicFibrationTC_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) :
    pavesicFibrationTC f = TauCeti.sectionalCategory (pavesicEndpoints f) :=
  TauCeti.mapTopologicalComplexity_def f

/-- When `f : C(X, Y)` is a Hurewicz fibration, Pavešić's endpoint map `\pi_f : C(I, X) → X × Y`
is also a Hurewicz fibration (`\pi_f = (id_X × f) \circ \pi_X`). -/
theorem isHurewiczFibration_pavesicEndpoints.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{w} f) :
    TauCeti.IsHurewiczFibration.{w} (pavesicEndpoints f) :=
  TauCeti.isHurewiczFibration_mapPathEndpoints hf

/-- For a Hurewicz fibration `f`, `pavesicFibrationTC f` coincides with the strict sectional
category of `pavesicEndpoints f`. -/
theorem pavesicFibrationTC_eq_strictSectionalCategory.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{max (max u v) w} f) :
    pavesicFibrationTC f = TauCeti.strictSectionalCategory (pavesicEndpoints f) := by
  have hfp : TauCeti.IsHurewiczFibration.{max u v} (pavesicEndpoints f) :=
    (isHurewiczFibration_pavesicEndpoints hf).down
  exact hfp.strictSectionalCategory_eq.symm

/-- For a Hurewicz fibration `f`, `pavesicMapTC f ≤ pavesicFibrationTC f`. -/
theorem pavesicMapTC_le_pavesicFibrationTC.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{max (max u v) w} f) :
    pavesicMapTC f ≤ pavesicFibrationTC f := by
  rw [pavesicMapTC, pavesicFibrationTC_eq_strictSectionalCategory hf]
  exact sectionalNumber_le_strictSectionalCategory (pavesicEndpoints f)

/-- For the identity map `id_X`, `pavesicFibrationTC (id_X) = TC(X)`. -/
theorem pavesicFibrationTC_id_eq (X : Type*) [TopologicalSpace X] :
    pavesicFibrationTC (ContinuousMap.id X) = TauCeti.topologicalComplexity X :=
  TauCeti.mapTopologicalComplexity_id_eq X

/-- **Pavešić `[11, Corollary 3.8]`**: if `f : C(X, Y)` is a Hurewicz fibration that admits a
homotopy section on `univ`, then `pavesicFibrationTC f = TC(Y)`. -/
theorem pavesicFibrationTC_eq_topologicalComplexity_codomain.{u, v, w}
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : TauCeti.IsHurewiczFibration.{max (max u v) w} f)
    (hsec : f.HasHomotopySectionOn univ) :
    pavesicFibrationTC f = TauCeti.topologicalComplexity Y := by
  have hfw : TauCeti.IsHurewiczFibration.{max u v} f := hf.down
  have hf_univ : TauCeti.IsHurewiczFibration.{v} f := hfw.down
  obtain ⟨s_univ, hs_univ⟩ := (hf_univ.hasHomotopySectionOn_iff univ).mp hsec
  let sec₀ : C(Y, X) := s_univ.comp ⟨fun y ↦ ⟨y, trivial⟩, continuous_id.subtype_mk _⟩
  have hsec₀ : ∀ y : Y, f (sec₀ y) = y := fun y ↦
    ContinuousMap.congr_fun hs_univ ⟨y, trivial⟩
  rw [pavesicFibrationTC_eq_strictSectionalCategory hf, TauCeti.topologicalComplexity_def,
    ← (TauCeti.isHurewiczFibration_freePathEndpoints.{v} Y).strictSectionalCategory_eq]
  rcases isEmpty_or_nonempty Y with hempY | hneY
  · have : IsEmpty X := ⟨fun x ↦ hempY.false (f x)⟩
    simp
  · refine le_antisymm ?_ ?_
    · rw [TauCeti.strictSectionalCategory_def, TauCeti.strictSectionalCategory_def]
      refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
      let pull : C(X × Y, Y × Y) := f.prodMap (ContinuousMap.id Y)
      refine TauCeti.StrictSectionalCover.strictSectionalCategoryCount_le
        { opens := fun i ↦ Opens.comap pull (c.opens i)
          subset_iUnion := fun q _ ↦ by simpa [pull] using c.subset_iUnion (mem_univ (pull q))
          hasStrictSection := fun i ↦ ?_ }
      obtain ⟨δ, hδ⟩ := c.hasStrictSection i
      let V := Opens.comap pull (c.opens i)
      let pullV : C(V, c.opens i) := ⟨fun v ↦ ⟨pull v.1, v.2⟩, by fun_prop⟩
      let g₀ : C(V, X) := ⟨fun v ↦ v.1.1, continuous_fst.comp continuous_subtype_val⟩
      let H : C(I × V, Y) :=
        ⟨fun p ↦ δ (pullV p.2) p.1,
          continuous_eval.comp
            (((δ.comp pullV).continuous.comp continuous_snd).prodMk continuous_fst)⟩
      have hH₀ : ∀ v : V, H ((0 : I), v) = f (g₀ v) := fun v ↦
        congrArg Prod.fst (ContinuousMap.congr_fun hδ (pullV v))
      obtain ⟨G, hG_lift, hG₀⟩ := (hfw.hasHomotopyLiftingProperty V) g₀ H hH₀
      let Gswap : C(V × I, X) :=
        G.comp ⟨fun p : V × I ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
      refine ⟨Gswap.curry, ContinuousMap.ext fun v ↦ Prod.ext ?_ ?_⟩
      · exact hG₀ v
      · have h1 := congrFun hG_lift (1, v)
        have hδ₁ := congrArg Prod.snd (ContinuousMap.congr_fun hδ (pullV v))
        exact h1.trans hδ₁
    · rw [TauCeti.strictSectionalCategory_def, TauCeti.strictSectionalCategory_def]
      refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
      let push : C(Y × Y, X × Y) := sec₀.prodMap (ContinuousMap.id Y)
      refine TauCeti.StrictSectionalCover.strictSectionalCategoryCount_le
        { opens := fun i ↦ Opens.comap push (c.opens i)
          subset_iUnion := fun q _ ↦ by simpa [push] using c.subset_iUnion (mem_univ (push q))
          hasStrictSection := fun i ↦ ?_ }
      obtain ⟨s', hs'⟩ := c.hasStrictSection i
      let U := Opens.comap push (c.opens i)
      let pushU : C(U, c.opens i) := ⟨fun u ↦ ⟨push u.1, u.2⟩, by fun_prop⟩
      let δ : C(U, C(I, Y)) :=
        ⟨fun u ↦ f.comp (s' (pushU u)), continuous_postcomp f |>.comp (s'.comp pushU).continuous⟩
      refine ⟨δ, ContinuousMap.ext fun u ↦ Prod.ext ?_ ?_⟩
      · have hs₀ : s' (pushU u) 0 = sec₀ u.1.1 :=
          congrArg Prod.fst (ContinuousMap.congr_fun hs' (pushU u))
        change f (s' (pushU u) 0) = u.1.1
        rw [hs₀]
        exact hsec₀ u.1.1
      · have hs₁ : f (s' (pushU u) 1) = u.1.2 :=
          congrArg Prod.snd (ContinuousMap.congr_fun hs' (pushU u))
        exact hs₁

/-- Non-empty, non-trivial witness for `sectionalNumber` and `pavesicMapTC`:
`TC^P(id_{S^1}) = 1`. -/
theorem pavesicMapTC_id_circle :
    pavesicMapTC (ContinuousMap.id Circle) = 1 := by
  have hle : pavesicMapTC (ContinuousMap.id Circle) ≤ 1 := by
    calc pavesicMapTC (ContinuousMap.id Circle)
        ≤ pavesicFibrationTC (ContinuousMap.id Circle) :=
          pavesicMapTC_le_pavesicFibrationTC.{0, 0, 0}
            ((Homeomorph.refl Circle).isHurewiczFibration.{0})
      _ = TauCeti.topologicalComplexity Circle := pavesicFibrationTC_id_eq Circle
      _ = 1 := TauCeti.topologicalComplexity_circle
  refine le_antisymm hle ?_
  by_contra hlt
  have hzero : pavesicMapTC (ContinuousMap.id Circle) = 0 :=
    Order.lt_one_iff.mp (lt_of_not_ge hlt)
  rw [pavesicMapTC, sectionalNumber, tsub_eq_zero_iff_le] at hzero
  let S := {n : ℕ // Nonempty (IncreasingOpenChainCover
    (pavesicEndpoints (ContinuousMap.id Circle)) n)}
  have hne : Nonempty S := by
    by_contra hemp
    have : IsEmpty S := not_nonempty_iff.mp hemp
    have htop : (⨅ (n : ℕ) (_ : Nonempty (IncreasingOpenChainCover
        (pavesicEndpoints (ContinuousMap.id Circle)) n)), (n : ℕ∞)) = ⊤ := by
      rw [iInf_subtype']
      exact iInf_of_empty _
    rw [htop] at hzero
    simp at hzero
  rw [iInf_subtype'] at hzero
  obtain ⟨⟨n, ⟨c⟩⟩, hn_eq⟩ := ENat.exists_eq_iInf (fun s : S ↦ (s.1 : ℕ∞))
  have hn_le : n ≤ 1 := Nat.cast_le.mp (hn_eq.trans_le hzero)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn_le with rfl | rfl
  · have hbot_top : (⊥ : Opens (Circle × Circle)) = ⊤ := c.zero_eq.symm.trans c.last_eq
    have : ((1 : Circle), (1 : Circle)) ∈ (⊥ : Opens (Circle × Circle)) := by
      rw [hbot_top]
      trivial
    exact this
  · have hsec := c.hasStrictSection 0
    have hdiff : ((c.opens (0 : Fin 1).succ : Set (Circle × Circle)) \
        (c.opens (0 : Fin 1).castSucc : Set (Circle × Circle))) = univ := by
      have hsucc : (0 : Fin 1).succ = Fin.last 1 := rfl
      have hcast : (0 : Fin 1).castSucc = 0 := rfl
      rw [hsucc, hcast, c.last_eq, c.zero_eq]
      simp
    rw [hdiff] at hsec
    have hfree : (TauCeti.freePathEndpoints Circle).HasStrictSectionOn univ := hsec
    have hsc0 : TauCeti.strictSectionalCategory (TauCeti.freePathEndpoints Circle) = 0 := by
      rw [TauCeti.strictSectionalCategory_def, TauCeti.strictSectionalCategoryCount_def]
      refine tsub_eq_zero_iff_le.mpr ?_
      exact iInf₂_le 1 ⟨TauCeti.StrictSectionalCover.single ⊤ (subset_univ _) hfree⟩
    have htc0 : TauCeti.topologicalComplexity Circle = 0 := by
      rw [TauCeti.topologicalComplexity_def,
        ← (TauCeti.isHurewiczFibration_freePathEndpoints.{0} Circle).strictSectionalCategory_eq]
      exact hsc0
    rw [TauCeti.topologicalComplexity_circle] at htc0
    exact one_ne_zero htc0

/-! ### 2. Scott's Pullback Complexity `TC^S(f)` and Murillo--Wu's `TC^{MW}(f)` -/

section ScottAndMurilloWu

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An `f`-motion planner on `Z ⊆ X × X`: a continuous map `\sigma : Z → Y^I` such that
`\sigma(x_0, x_1)(0) = f(x_0)` and `\sigma(x_0, x_1)(1) = f(x_1)` (Scott `[13, Definition 3.1]`;
Aghili--Mirebrahimi--Babaee, Section 2, Definition). -/
@[expose] def ScottMotionPlannerOn (f : C(X, Y)) (Z : Set (X × X)) : Prop :=
  ∃ planner : C(Z, C(I, Y)), ∀ q : Z, planner q 0 = f q.1.1 ∧ planner q 1 = f q.1.2

/-- An `f`-motion planner on `Z ⊆ X × X` exists if and only if the two projections composed with
`f` are homotopic on `Z`. -/
theorem scottMotionPlannerOn_iff_homotopic (f : C(X, Y)) (Z : Set (X × X)) :
    ScottMotionPlannerOn f Z ↔
      (f.comp (ContinuousMap.fst.comp (subtypeVal Z))).Homotopic
        (f.comp (ContinuousMap.snd.comp (subtypeVal Z))) := by
  refine ⟨fun ⟨planner, hplanner⟩ ↦ ?_, fun ⟨H⟩ ↦ ?_⟩
  · refine ⟨{
      toFun := fun p ↦ planner p.2 p.1
      continuous_toFun := continuous_eval.comp ((planner.continuous.comp continuous_snd).prodMk
        continuous_fst)
      map_zero_left := fun q ↦ (hplanner q).1
      map_one_left := fun q ↦ (hplanner q).2 }⟩
  · let Hswap : C(Z × I, Y) :=
      H.toContinuousMap.comp ⟨fun p : Z × I ↦ (p.2, p.1), continuous_snd.prodMk continuous_fst⟩
    exact ⟨Hswap.curry, fun q ↦ ⟨H.apply_zero q, H.apply_one q⟩⟩

/-- An open cover of `X × X` of size `n` admitting `f`-motion planners on each open set. -/
structure ScottMotionPlanningCover (f : C(X, Y)) (n : ℕ) where
  /-- Open sets covering `X × X`. -/
  opens : Fin n → Opens (X × X)
  /-- Union of the open sets is `univ`. -/
  iUnion_eq : (⋃ i, (opens i : Set (X × X))) = univ
  /-- Each open set admits an `f`-motion planner. -/
  hasPlanner : ∀ i, ScottMotionPlannerOn f (opens i : Set (X × X))

/-- Unnormalized count of open sets in a Scott `f`-motion planning cover of `X × X`. -/
@[expose] noncomputable def scottMapTCCount (f : C(X, Y)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (ScottMotionPlanningCover f n)), (n : ℕ∞)

/-- **Scott's pullback topological complexity of a map** `TC^S(f)` (Scott `[13, Definition 3.1]`;
Aghili--Mirebrahimi--Babaee, Section 2, Definition): the least integer `k ≥ 0` such that `X × X`
is covered by `k + 1` open subsets admitting `f`-motion planners (`0` if `X` is empty). -/
@[expose] noncomputable def scottMapTC (f : C(X, Y)) : ℕ∞ :=
  scottMapTCCount f - 1

theorem scottMapTC_def (f : C(X, Y)) :
    scottMapTC f = scottMapTCCount f - 1 := rfl

/-- **Identification with homotopic distance** (Section 6, line 617; Macías-Virgós--Mosquera-Lois):
`TC^S(f) = D(f \circ p_1, f \circ p_2)`. -/
theorem scottMapTC_eq_homotopicDistance₂ (f : C(X, Y)) :
    scottMapTC f =
      homotopicDistance₂ (f.comp ContinuousMap.fst) (f.comp ContinuousMap.snd) := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · have hc : ScottMotionPlanningCover f 0 := {
      opens := Fin.elim0
      iUnion_eq := by ext q; exact False.elim (hemp.false q.1)
      hasPlanner := fun i ↦ i.elim0 }
    have h0 : scottMapTCCount f = 0 :=
      nonpos_iff_eq_zero.mp (iInf₂_le 0 ⟨hc⟩)
    rw [scottMapTC, h0, homotopicDistance₂_def, homotopicDistance_of_isEmpty]
    rfl
  · have hcount : scottMapTCCount f =
        homotopicDistanceCount
          (fun b : Bool ↦ bif b then f.comp ContinuousMap.snd else f.comp ContinuousMap.fst) := by
      refine le_antisymm ?_ ?_
      · refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
        refine iInf₂_le n ⟨{
          opens := c.opens
          iUnion_eq := eq_univ_of_forall fun q ↦ c.subset_iUnion (mem_univ q)
          hasPlanner := fun i ↦
            (scottMotionPlannerOn_iff_homotopic f (c.opens i : Set (X × X))).mpr
              (c.pairwise_homotopic i false true) }⟩
      · refine le_iInf₂ fun n ⟨c⟩ ↦ ?_
        have hn_ne : n ≠ 0 := by
          rintro rfl
          have : (univ : Set (X × X)) = ∅ := by simpa using c.iUnion_eq.symm
          exact univ_nonempty.ne_empty this
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn_ne
        refine iInf₂_le (k + 1) ⟨{
          opens := c.opens
          subset_iUnion := fun q _ ↦ c.iUnion_eq ▸ mem_univ q
          pairwise_homotopic := fun i a b ↦ ?_ }⟩
        have h01 := (scottMotionPlannerOn_iff_homotopic f (c.opens i : Set (X × X))).mp
          (c.hasPlanner i)
        cases a <;> cases b
        · exact Homotopic.refl _
        · exact h01
        · exact h01.symm
        · exact Homotopic.refl _
    rw [scottMapTC, homotopicDistance₂_def, homotopicDistance_def, hcount]

/-- **Scott's domain upper bound**: `TC^S(f) ≤ TC(X)`. -/
theorem scottMapTC_le_topologicalComplexity_left (f : C(X, Y)) :
    scottMapTC f ≤ TauCeti.topologicalComplexity X := by
  rw [scottMapTC_eq_homotopicDistance₂, TauCeti.topologicalComplexity_def]
  rcases isEmpty_or_nonempty X with hemp | hne
  · rw [homotopicDistance₂_def, homotopicDistance_of_isEmpty]
    simp
  · rw [TauCeti.sectionalCategory_def, ← TauCeti.topologicalComplexityCount_def]
    refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
    have hn_ne : n ≠ 0 := by
      rintro rfl
      exact univ_nonempty.ne_empty (TauCeti.SectionalCover.nonempty_zero_iff.mp ⟨c⟩)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn_ne
    refine iInf₂_le (k + 1) ⟨{
      opens := c.opens
      subset_iUnion := fun q _ ↦ c.subset_iUnion (mem_univ q)
      pairwise_homotopic := fun i a b ↦ ?_ }⟩
    obtain ⟨s, hs⟩ := TauCeti.hasHomotopySectionOn_freePathEndpoints_iff.mp (c.hasHomotopySection i)
    have h01 : (f.comp (ContinuousMap.fst.comp (subtypeVal (c.opens i : Set (X × X))))).Homotopic
        (f.comp (ContinuousMap.snd.comp (subtypeVal (c.opens i : Set (X × X))))) := by
      refine ⟨{
        toFun := fun p ↦ f (s p.2 p.1)
        continuous_toFun := f.continuous.comp
          (continuous_eval.comp ((s.continuous.comp continuous_snd).prodMk continuous_fst))
        map_zero_left := fun q ↦ congrArg f (hs q).1
        map_one_left := fun q ↦ congrArg f (hs q).2 }⟩
    cases a <;> cases b
    · exact Homotopic.refl _
    · exact h01
    · exact h01.symm
    · exact Homotopic.refl _

/-- **Scott's codomain upper bound**: `TC^S(f) ≤ TC(Y)`. -/
theorem scottMapTC_le_topologicalComplexity_right (f : C(X, Y)) :
    scottMapTC f ≤ TauCeti.topologicalComplexity Y := by
  rw [scottMapTC_eq_homotopicDistance₂]
  have hid : (f.comp ContinuousMap.fst).Homotopic
      ((ContinuousMap.fst : C(Y × Y, Y)).comp (f.prodMap f)) :=
    Homotopic.refl _
  have hid₂ : (f.comp ContinuousMap.snd).Homotopic
      ((ContinuousMap.snd : C(Y × Y, Y)).comp (f.prodMap f)) :=
    Homotopic.refl _
  have h1 := homotopicDistance_congr_homotopic
    (f := fun b : Bool ↦ bif b then f.comp ContinuousMap.snd else f.comp ContinuousMap.fst)
    (g := fun b : Bool ↦
      (bif b then (ContinuousMap.snd : C(Y × Y, Y)) else ContinuousMap.fst).comp (f.prodMap f))
    (fun b ↦ by cases b <;> [exact hid; exact hid₂])
  have h2 := homotopicDistance_comp_right_le
    (fun b : Bool ↦ bif b then (ContinuousMap.snd : C(Y × Y, Y)) else ContinuousMap.fst)
    (f.prodMap f)
  have h3 : homotopicDistance₂ (ContinuousMap.fst : C(Y × Y, Y)) ContinuousMap.snd ≤
      TauCeti.topologicalComplexity Y := by
    have heq : scottMapTC (ContinuousMap.id Y) =
        homotopicDistance₂ (ContinuousMap.fst : C(Y × Y, Y)) ContinuousMap.snd := by
      rw [scottMapTC_eq_homotopicDistance₂]
      rfl
    rw [← heq]
    exact scottMapTC_le_topologicalComplexity_left (ContinuousMap.id Y)
  exact (h1.trans_le h2).trans h3

/-- **Scott `[13, Corollary 3.9]`**: when `Y` is nonempty, `TC^S(f) = 0` if and only if `f` is
nullhomotopic. -/
theorem scottMapTC_eq_zero_iff [Nonempty Y] (f : C(X, Y)) :
    scottMapTC f = 0 ↔ f.Nullhomotopic := by
  rcases isEmpty_or_nonempty X with hemp | hne
  · simp only [scottMapTC_eq_homotopicDistance₂, homotopicDistance₂_def,
      homotopicDistance_of_isEmpty, true_iff]
    refine ⟨Classical.arbitrary Y, ⟨{
      toFun := fun p ↦ False.elim (hemp.false p.2)
      continuous_toFun := continuous_of_discreteTopology
      map_zero_left := fun x ↦ False.elim (hemp.false x)
      map_one_left := fun x ↦ False.elim (hemp.false x) }⟩⟩
  · rw [scottMapTC_eq_homotopicDistance₂, homotopicDistance₂_eq_zero_iff]
    refine ⟨fun ⟨H⟩ ↦ ?_, fun ⟨y₀, ⟨H⟩⟩ ↦ ?_⟩
    · let x₀ : X := Classical.arbitrary X
      refine ⟨f x₀, ⟨{
        toFun := fun p ↦ H (p.1, (p.2, x₀))
        continuous_toFun := H.continuous.comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
        map_zero_left := fun x ↦ H.apply_zero (x, x₀)
        map_one_left := fun x ↦ H.apply_one (x, x₀) }⟩⟩
    · exact ⟨(H.compContinuousMap ContinuousMap.fst).trans
        (H.compContinuousMap ContinuousMap.snd).symm⟩

/-- An open subset `U ⊆ B` is `g`-categorical for `p : C(E, B)` and `g : C(B, Z)` if there exists
`s : C(U, E)` with `(g \circ p \circ s) \simeq g|_U` (Murillo--Wu `[10]`;
Aghili--Mirebrahimi--Babaee, Section 2, Definition). -/
@[expose] def HasMapRelativeHomotopySectionOn {E B Z : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace Z] (g : C(B, Z)) (p : C(E, B)) (U : Set B) : Prop :=
  ∃ s : C(U, E), (g.comp (p.comp s)).Homotopic (g.comp (subtypeVal U))

/-- Murillo--Wu's `g`-sectional category `Secat_g(p)` (Section 2, Definition `[10]`). -/
@[expose] noncomputable def mapRelativeSectionalCategory {E B Z : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [TopologicalSpace Z] (g : C(B, Z)) (p : C(E, B)) : ℕ∞ :=
  (⨅ (n : ℕ) (_ : ∃ U : Fin n → Opens B,
    (⋃ i, (U i : Set B)) = univ ∧ ∀ i, HasMapRelativeHomotopySectionOn g p (U i : Set B)),
    (n : ℕ∞)) - 1

/-- **Murillo--Wu topological complexity of a map** `TC^{MW}(f) := Secat_{f × f}(\pi_X)`
(Murillo--Wu `[10]`; Aghili--Mirebrahimi--Babaee, Section 2, line 177). -/
@[expose] noncomputable def murilloWuMapTC (f : C(X, Y)) : ℕ∞ :=
  mapRelativeSectionalCategory (f.prodMap f) (TauCeti.freePathEndpoints X)

/-- **Scott's equivalence** (`[13]`; Aghili--Mirebrahimi--Babaee, Section 2, line 182 &
Section 6, line 617): `TC^{MW}(f) = TC^S(f)` for every continuous map `f : C(X, Y)`. -/
theorem murilloWuMapTC_eq_scottMapTC (f : C(X, Y)) :
    murilloWuMapTC f = scottMapTC f := by
  rw [murilloWuMapTC, mapRelativeSectionalCategory, scottMapTC, scottMapTCCount]
  congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun n ⟨c⟩ ↦ iInf₂_le n ⟨c.opens, c.iUnion_eq, fun i ↦ ?_⟩
    obtain ⟨planner, hplanner⟩ := c.hasPlanner i
    let cpath : C(X, C(I, X)) :=
      ⟨fun x ↦ ContinuousMap.const I x,
        ContinuousMap.continuous_of_continuous_uncurry _ continuous_fst⟩
    refine ⟨cpath.comp (ContinuousMap.fst.comp (subtypeVal (c.opens i : Set (X × X)))), ?_⟩
    have hcomp : ((f.prodMap f).comp ((TauCeti.freePathEndpoints X).comp
        (cpath.comp (ContinuousMap.fst.comp (subtypeVal (c.opens i : Set (X × X))))))).Homotopic
        ((f.prodMap f).comp (subtypeVal (c.opens i : Set (X × X)))) := by
      refine ⟨{
        toFun := fun p ↦ (f p.2.1.1, planner p.2 p.1)
        continuous_toFun :=
          (f.continuous.comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
            (continuous_eval.comp ((planner.continuous.comp continuous_snd).prodMk continuous_fst))
        map_zero_left := fun q ↦ Prod.ext rfl (hplanner q).1
        map_one_left := fun q ↦ Prod.ext rfl (hplanner q).2 }⟩
    exact hcomp
  · refine le_iInf₂ fun n ⟨U, hU, hsec⟩ ↦ iInf₂_le n ⟨{
      opens := U
      iUnion_eq := hU
      hasPlanner := fun i ↦ ?_ }⟩
    obtain ⟨s, ⟨H⟩⟩ := hsec i
    let ev0 : C(C(I, X), X) := ⟨fun γ ↦ γ 0, continuous_eval_const 0⟩
    let ev1 : C(C(I, X), X) := ⟨fun γ ↦ γ 1, continuous_eval_const 1⟩
    let Hfst : (f.comp (ContinuousMap.fst.comp (subtypeVal (U i : Set (X × X))))).Homotopic
        (f.comp (ev0.comp s)) :=
      ((Homotopic.refl (ContinuousMap.fst : C(Y × Y, Y))).comp ⟨H⟩).symm
    let Hsnd : (f.comp (ev1.comp s)).Homotopic
        (f.comp (ContinuousMap.snd.comp (subtypeVal (U i : Set (X × X))))) :=
      (Homotopic.refl (ContinuousMap.snd : C(Y × Y, Y))).comp ⟨H⟩
    let Hmid : (f.comp (ev0.comp s)).Homotopic (f.comp (ev1.comp s)) := by
      refine ⟨{
        toFun := fun p ↦ f (s p.2 p.1)
        continuous_toFun := f.continuous.comp
          (continuous_eval.comp ((s.continuous.comp continuous_snd).prodMk continuous_fst))
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun _ ↦ rfl }⟩
    exact (scottMotionPlannerOn_iff_homotopic f (U i : Set (X × X))).mpr
      ((Hfst.trans Hmid).trans Hsnd)

end ScottAndMurilloWu

/-! ### 3. Mixed Topological Complexity `TC^{1/2}(f)` and Inequality `(1)` -/

section MixedMapTC

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A mixed `f`-motion planner on `Z ⊆ Y × X`: a continuous map `\sigma : Z → Y^I` such that
`\sigma(y, x)(0) = y` and `\sigma(y, x)(1) = f(x)` (Scott `[13]`; Aghili--Mirebrahimi--Babaee,
Section 2, Definition). -/
@[expose] def MixedMotionPlannerOn (f : C(X, Y)) (Z : Set (Y × X)) : Prop :=
  ∃ planner : C(Z, C(I, Y)), ∀ q : Z, planner q 0 = q.1.1 ∧ planner q 1 = f q.1.2

/-- An open cover of `Y × X` of size `n` admitting mixed `f`-motion planners. -/
structure MixedMotionPlanningCover (f : C(X, Y)) (n : ℕ) where
  /-- Open sets covering `Y × X`. -/
  opens : Fin n → Opens (Y × X)
  /-- Union of the open sets is `univ`. -/
  iUnion_eq : (⋃ i, (opens i : Set (Y × X))) = univ
  /-- Each open set admits a mixed `f`-motion planner. -/
  hasPlanner : ∀ i, MixedMotionPlannerOn f (opens i : Set (Y × X))

/-- Unnormalized count of open sets in a mixed `f`-motion planning cover of `Y × X`. -/
@[expose] noncomputable def mixedMapTCCount (f : C(X, Y)) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Nonempty (MixedMotionPlanningCover f n)), (n : ℕ∞)

/-- **Mixed topological complexity of a map** `TC^{1/2}(f)` (Scott `[13]`;
Aghili--Mirebrahimi--Babaee, Section 2, Definition): the least `k ≥ 0` such that `Y × X` is
covered by `k + 1` open subsets admitting mixed `f`-motion planners (`0` if `Y × X` is empty). -/
@[expose] noncomputable def mixedMapTC (f : C(X, Y)) : ℕ∞ :=
  mixedMapTCCount f - 1

/-- **Left half of Inequality `(1)`** (, Section 2, line 198):
`TC^S(f) ≤ TC^{1/2}(f)` for every continuous map `f : C(X, Y)`. -/
theorem scottMapTC_le_mixedMapTC (f : C(X, Y)) :
    scottMapTC f ≤ mixedMapTC f := by
  rw [scottMapTC, mixedMapTC]
  refine tsub_le_tsub_right (le_iInf₂ fun n ⟨c⟩ ↦ ?_) 1
  let mapYX : C(X × X, Y × X) := f.prodMap (ContinuousMap.id X)
  refine iInf₂_le n ⟨{
    opens := fun i ↦ Opens.comap mapYX (c.opens i)
    iUnion_eq := by
      refine eq_univ_of_forall fun q ↦ ?_
      obtain ⟨i, hi⟩ := mem_iUnion.mp (c.iUnion_eq ▸ mem_univ (mapYX q))
      exact mem_iUnion.mpr ⟨i, hi⟩
    hasPlanner := fun i ↦ ?_ }⟩
  obtain ⟨planner, hplanner⟩ := c.hasPlanner i
  let V := Opens.comap mapYX (c.opens i)
  let mapV : C(V, c.opens i) := ⟨fun v ↦ ⟨mapYX v.1, v.2⟩, by fun_prop⟩
  exact ⟨planner.comp mapV, fun v ↦ ⟨(hplanner (mapV v)).1, (hplanner (mapV v)).2⟩⟩

private def clampUnit (r : ℝ) : I :=
  ⟨max 0 (min 1 r), le_max_left 0 _, max_le zero_le_one (min_le_left 1 r)⟩

private theorem continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

private theorem clampUnit_zero : clampUnit 0 = 0 := by
  ext
  simp [clampUnit]

private theorem clampUnit_one : clampUnit 1 = 1 := by
  ext
  simp [clampUnit]

private noncomputable def concatUnitPathLocal {Z : Type*} [TopologicalSpace Z]
    (α β : C(Z, C(I, Y))) (h : ∀ z : Z, α z 1 = β z 0) :
    C(Z, C(I, Y)) :=
  let uncurried : C(Z × I, Y) :=
    { toFun := fun p ↦
        if (p.2 : ℝ) ≤ 1 / 2 then α p.1 (clampUnit (2 * (p.2 : ℝ)))
        else β p.1 (clampUnit (2 * (p.2 : ℝ) - 1))
      continuous_toFun := by
        refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd) continuous_const
          (fun p hp ↦ ?_)
        · exact continuous_eval.comp
            ((α.continuous.comp continuous_fst).prodMk
              (continuous_clampUnit.comp
                (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
        · exact continuous_eval.comp
            ((β.continuous.comp continuous_fst).prodMk
              (continuous_clampUnit.comp
                ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
                  continuous_const)))
        · have h2 : 2 * (p.2 : ℝ) = 1 := by linarith
          rw [h2, sub_self, clampUnit_one, clampUnit_zero]
          exact h p.1 }
  uncurried.curry

private theorem concatUnitPathLocal_zero {Z : Type*} [TopologicalSpace Z]
    (α β : C(Z, C(I, Y))) (h : ∀ z : Z, α z 1 = β z 0) (z : Z) :
    concatUnitPathLocal α β h z 0 = α z 0 := by
  change (if ((0 : I) : ℝ) ≤ 1 / 2 then α z (clampUnit (2 * ((0 : I) : ℝ)))
    else β z (clampUnit (2 * ((0 : I) : ℝ) - 1))) = α z 0
  split_ifs with hle
  · rw [show ((0 : I) : ℝ) = 0 from rfl, mul_zero, clampUnit_zero]
  · exact False.elim (hle (by norm_num))

private theorem concatUnitPathLocal_one {Z : Type*} [TopologicalSpace Z]
    (α β : C(Z, C(I, Y))) (h : ∀ z : Z, α z 1 = β z 0) (z : Z) :
    concatUnitPathLocal α β h z 1 = β z 1 := by
  change (if ((1 : I) : ℝ) ≤ 1 / 2 then α z (clampUnit (2 * ((1 : I) : ℝ)))
    else β z (clampUnit (2 * ((1 : I) : ℝ) - 1))) = β z 1
  split_ifs with hle
  · exact False.elim (by norm_num at hle)
  · rw [show ((1 : I) : ℝ) = 1 from rfl, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, clampUnit_one]

/-- **Right half of Inequality `(1)`** (, Section 2, line 198):
`TC^{1/2}(f) ≤ Secat(\pi_f)` (`mixedMapTC f ≤ pavesicFibrationTC f`) for every continuous
map `f : C(X, Y)`. -/
theorem mixedMapTC_le_pavesicFibrationTC (f : C(X, Y)) :
    mixedMapTC f ≤ pavesicFibrationTC f := by
  rw [mixedMapTC, mixedMapTCCount, pavesicFibrationTC_def, TauCeti.sectionalCategory_def]
  refine tsub_le_tsub_right ?_ 1
  cases hcov : TauCeti.sectionalCategoryCount (pavesicEndpoints f) univ with
  | top => exact le_top
  | coe n =>
    obtain ⟨c⟩ := TauCeti.nonempty_sectionalCover_of_sectionalCategoryCount_eq hcov
    let swap : C(Y × X, X × Y) := ⟨Prod.swap, continuous_swap⟩
    refine iInf₂_le n ⟨{
      opens := fun i ↦ Opens.comap swap (c.opens i)
      iUnion_eq := by
        refine eq_univ_of_forall fun q ↦ ?_
        obtain ⟨i, hi⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ (swap q)))
        exact mem_iUnion.mpr ⟨i, hi⟩
      hasPlanner := fun i ↦ ?_ }⟩
    obtain ⟨s, ⟨H⟩⟩ := c.hasHomotopySection i
    let U := Opens.comap swap (c.opens i)
    let swapU : C(U, c.opens i) := ⟨fun u ↦ ⟨swap u.1, u.2⟩, by fun_prop⟩
    let γ₁ : C(U, C(I, Y)) :=
      (⟨fun p : U × I ↦ (H (unitInterval.symm p.2, swapU p.1)).2,
        continuous_snd.comp (H.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_snd).prodMk
            (swapU.continuous.comp continuous_fst)))⟩ : C(U × I, Y)).curry
    let γ₂ : C(U, C(I, Y)) :=
      (⟨fun p : U × I ↦ f (s (swapU p.1) (unitInterval.symm p.2)),
        f.continuous.comp (continuous_eval.comp
          (((s.comp swapU).continuous.comp continuous_fst).prodMk
            (unitInterval.continuous_symm.comp continuous_snd)))⟩ : C(U × I, Y)).curry
    let γ₃ : C(U, C(I, Y)) :=
      (⟨fun p : U × I ↦ f ((H (p.2, swapU p.1)).1),
        f.continuous.comp (continuous_fst.comp (H.continuous.comp
          (continuous_snd.prodMk (swapU.continuous.comp continuous_fst))))⟩ : C(U × I, Y)).curry
    have h₁₂ : ∀ u : U, γ₁ u 1 = γ₂ u 0 := fun u ↦ by
      change (H (unitInterval.symm 1, swapU u)).2 = f (s (swapU u) (unitInterval.symm 0))
      rw [unitInterval.symm_one, unitInterval.symm_zero]
      exact congrArg Prod.snd (H.apply_zero (swapU u))
    let γ₁₂ := concatUnitPathLocal γ₁ γ₂ h₁₂
    have h₂₃ : ∀ u : U, γ₁₂ u 1 = γ₃ u 0 := fun u ↦ by
      rw [concatUnitPathLocal_one]
      change f (s (swapU u) (unitInterval.symm 1)) = f ((H (0, swapU u)).1)
      rw [unitInterval.symm_one]
      exact congrArg f (congrArg Prod.fst (H.apply_zero (swapU u))).symm
    let planner := concatUnitPathLocal γ₁₂ γ₃ h₂₃
    refine ⟨planner, fun u ↦ ⟨?_, ?_⟩⟩
    · rw [concatUnitPathLocal_zero, concatUnitPathLocal_zero]
      change (H (unitInterval.symm 0, swapU u)).2 = u.1.1
      rw [unitInterval.symm_zero]
      exact congrArg Prod.snd (H.apply_one (swapU u))
    · rw [concatUnitPathLocal_one]
      change f ((H (1, swapU u)).1) = f u.1.2
      exact congrArg f (congrArg Prod.fst (H.apply_one (swapU u)))

end MixedMapTC

/-! ### 4. Short's Relative Topological Complexity and the `2`-Sphere -/

section RelativeAndSphere

/-- **Short's relative topological complexity** `TC(X, B)` of a pair `(X, B)` (`[14]`;
Aghili--Mirebrahimi--Babaee, Section 2, Definition), coinciding with
`TauCeti.relativeTopologicalComplexity X B`. -/
@[expose] noncomputable def shortRelativeTC (X : Type*) [TopologicalSpace X] (B : Set X) : ℕ∞ :=
  TauCeti.relativeTopologicalComplexity X B

theorem shortRelativeTC_def (X : Type*) [TopologicalSpace X] (B : Set X) :
    shortRelativeTC X B = TauCeti.relativeTopologicalComplexity X B := rfl

/-- The unit `2`-sphere `S^2 ⊆ ℝ^3` (Aghili--Mirebrahimi--Babaee, Section 4, Example). -/
abbrev Sphere2 : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Normalized Lusternik--Schnirelmann category of `S^2` is `1` (`cat(S^2) = 1`, Section 4,
line 402). -/
theorem normalizedLSCategory_sphere2 :
    TauCeti.normalizedLSCategory Sphere2 = 1 :=
  TauCeti.normalizedLSCategory_sphere (E := EuclideanSpace ℝ (Fin 3))

/-- Lusternik--Schnirelmann category of the identity map on `S^2` is `1` (`cat(id_{S^2}) = 1`). -/
@[simp] theorem lsCategoryMap_id_sphere2 :
    lsCategoryMap (ContinuousMap.id Sphere2) = 1 := by
  rw [lsCategoryMap_id_eq, normalizedLSCategory_sphere2]

end RelativeAndSphere

end Papers.arxiv_2209_06494
