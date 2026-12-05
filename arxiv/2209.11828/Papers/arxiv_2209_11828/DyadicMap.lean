module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Netillard, "Almost bi-Lipschitz
   embeddings and proper subsets of a Banach space -- An extension of a theorem by M.I.
   Ostrovskii", arXiv:2209.11828, https://arxiv.org/abs/2209.11828. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2209_11828.PrelimLemmas

/-!
# Compact Dyadic Nets, Local Series Maps, and Dyadic Interpolation

This module constructs the dyadic net approximations and global interpolation map used in the
proof of Theorem `P872` (`main.tex`, lines 380--414):

* `dyadicBall` (`B_k = {x ∈ M : ‖x‖ ≤ 2^(k+1)}`, `main.tex:382-383`): compact dyadic balls
  in a proper subset `M ⊆ X` containing `0`.
* `netMesh` (`ε_{k,n} = (1 / (2 B)) * min(2^(-k), 2^k) * min(σ(-n) / η, 1)`, `main.tex:402`):
  the mesh parameters and finite `ε_{k,n}`-nets `G_{k,n}` containing `0` with nearest-point
  projections `φ_{k,n} : B_k → G_{k,n}` satisfying `φ_{k,n}(0) = 0` and
  `‖x - φ_{k,n}(x)‖ ≤ ε_{k,n}` (`main.tex:384-388`).
* `localSeriesMap` (`f_k(x) = ∑_{n=1}^∞ 2^(-n) R_{k,n}(φ_{k,n}(x))`, `main.tex:393-407`):
  convergent local series approximations on `B_k`, satisfying `f_k(0) = 0`,
  `‖f_k(x)‖ ≤ ‖x‖ + 2^(k+1)`, `‖f_k(x) - f_k(y)‖ ≤ ‖x - y‖ + (1 / B) * min(2^(-k), 2^k)`, and
  the block-projection identity `Q_{r, n+1}(f_k(x)) = δ_{r,k} 2^(-(n+1)) φ_{k, n+1}(x)`
  (`main.tex:482-486`).
* `dyadicInterpMap` (`f(x) = λ_x f_k(x) + (1 - λ_x) f_{k+1}(x)`, `main.tex:409-414`):
  continuous dyadic partition-of-unity interpolation across shells `2^k ≤ ‖x‖ ≤ 2^(k+1)`.

## Main declarations

* `Papers.arxiv_2209_11828.dyadicBall`
* `Papers.arxiv_2209_11828.netMesh`,
  `Papers.arxiv_2209_11828.exists_origin_net`,
  `Papers.arxiv_2209_11828.netProj`
* `Papers.arxiv_2209_11828.localSeriesMap`,
  `Papers.arxiv_2209_11828.localSeriesMap_zero`,
  `Papers.arxiv_2209_11828.norm_localSeriesMap_le`,
  `Papers.arxiv_2209_11828.norm_localSeriesMap_sub_le`,
  `Papers.arxiv_2209_11828.indexedBlockProj_localSeriesMap`
* `Papers.arxiv_2209_11828.dyadicShellIndex`,
  `Papers.arxiv_2209_11828.dyadicWeight`,
  `Papers.arxiv_2209_11828.dyadicInterpMap`,
  `Papers.arxiv_2209_11828.dyadicInterpMap_zero`,
  `Papers.arxiv_2209_11828.dyadicInterpMap_eq_of_mem_shell`

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:382-388`: `dyadicBall`, `exists_origin_net`, `netProj`.
* `main.tex:393-407`: `netMesh`, `localSeriesMap`, `norm_localSeriesMap_sub_le`.
* `main.tex:409-414`: `dyadicShellIndex`, `dyadicWeight`, `dyadicInterpMap`.
* `main.tex:482-486`: `indexedBlockProj_localSeriesMap`.

## Formalization Notes

None.
-/

open Filter Set Topology

public section

namespace Papers.arxiv_2209_11828

section DyadicNets

/-- Dyadic ball `B_k = {x ∈ M : ‖x‖ ≤ 2^(k+1)}` inside `M : Set X` (`main.tex:382`). -/
def dyadicBall {X : Type*} [NormedAddCommGroup X] (M : Set X) (k : ℤ) : Set X :=
  {x ∈ M | ‖x‖ ≤ (2 : ℝ) ^ (k + 1)}

/-- Membership characterization of `dyadicBall`. -/
theorem mem_dyadicBall_iff {X : Type*} [NormedAddCommGroup X] {M : Set X} {k : ℤ} {x : X} :
    x ∈ dyadicBall M k ↔ x ∈ M ∧ ‖x‖ ≤ (2 : ℝ) ^ (k + 1) :=
  Iff.rfl

/-- `0` lies in `dyadicBall M k` whenever `0 ∈ M`. -/
theorem zero_mem_dyadicBall {X : Type*} [NormedAddCommGroup X] {M : Set X} (h0 : (0 : X) ∈ M)
    (k : ℤ) : (0 : X) ∈ dyadicBall M k :=
  ⟨h0, by rw [norm_zero]; exact (zpow_pos zero_lt_two _).le⟩

/-- Nested monotonicity `dyadicBall M k ⊆ dyadicBall M (k + 1)`. -/
theorem dyadicBall_subset_succ {X : Type*} [NormedAddCommGroup X] (M : Set X) (k : ℤ) :
    dyadicBall M k ⊆ dyadicBall M (k + 1) := by
  intro x hx
  refine ⟨hx.1, hx.2.trans ?_⟩
  exact zpow_le_zpow_right₀ one_le_two (by omega)

/-- Compactness of `dyadicBall M k` when `M` is a proper subset of `X` (`main.tex:383`). -/
theorem isCompact_dyadicBall {X : Type*} [NormedAddCommGroup X] {M : Set X}
    [hM : ProperSpace M] (h0 : (0 : X) ∈ M) (k : ℤ) :
    IsCompact (dyadicBall M k) := by
  let p0 : M := ⟨0, h0⟩
  have himg : Subtype.val '' Metric.closedBall p0 ((2 : ℝ) ^ (k + 1)) = dyadicBall M k := by
    ext x
    simp only [Set.mem_image, Metric.mem_closedBall, Subtype.dist_eq, dist_zero_right,
      Subtype.exists, p0, mem_dyadicBall_iff]
    exact ⟨fun ⟨a, haM, ha_le, hval⟩ ↦ hval ▸ ⟨haM, ha_le⟩,
      fun ⟨hxM, hx_le⟩ ↦ ⟨x, hxM, hx_le, rfl⟩⟩
  rw [← himg]
  exact (isCompact_closedBall p0 ((2 : ℝ) ^ (k + 1))).image continuous_subtype_val

/-- Mesh width `ε_{k, m} = (1 / (2 B)) * min(2^(-k), 2^k) * min(s(m) / η, 1)` for `k : ℤ` and
`m ≥ 1` (`main.tex:402`). -/
noncomputable def netMesh (B η : ℝ) (s : ℕ → ℝ) (k : ℤ) (m : ℕ) : ℝ :=
  (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) * min (s m / η) 1

/-- Defining equation for `netMesh`. -/
theorem netMesh_def (B η : ℝ) (s : ℕ → ℝ) (k : ℤ) (m : ℕ) :
    netMesh B η s k m = (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) * min (s m / η) 1 := by
  simp [netMesh]

/-- Positivity of `netMesh B η s k m` for `B > 0`, `η > 0`, and `s m > 0`. -/
theorem netMesh_pos {B η : ℝ} (hB : 0 < B) (hη : 0 < η) {s : ℕ → ℝ} (hs : ∀ m, 1 ≤ m → 0 < s m)
    (k : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    0 < netMesh B η s k m := by
  unfold netMesh
  have h1 : 0 < 1 / (2 * B) := by positivity
  have h2 : 0 < min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) :=
    lt_min (zpow_pos zero_lt_two _) (zpow_pos zero_lt_two _)
  have h3 : 0 < min (s m / η) 1 := lt_min (div_pos (hs m hm) hη) zero_lt_one
  positivity

/-- Upper bound `netMesh B η s k m ≤ (1 / (2 B)) * min(2^(-k), 2^k)`. -/
theorem netMesh_le_min_zpow {B η : ℝ} (hB : 0 < B) {s : ℕ → ℝ} (k : ℤ) (m : ℕ) :
    netMesh B η s k m ≤ (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) := by
  unfold netMesh
  have h12 : 0 ≤ (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) := by
    have h2 : 0 ≤ min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) :=
      le_min (zpow_pos zero_lt_two _).le (zpow_pos zero_lt_two _).le
    positivity
  calc (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) * min (s m / η) 1
      ≤ (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) * 1 :=
        mul_le_mul_of_nonneg_left (min_le_right _ 1) h12
    _ = (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) := mul_one _

/-- Upper bound `netMesh B η s k m ≤ 1 / (2 B)`. -/
theorem netMesh_le_inv_two_B {B η : ℝ} (hB : 0 < B) {s : ℕ → ℝ} (k : ℤ) (m : ℕ) :
    netMesh B η s k m ≤ 1 / (2 * B) := by
  have hmin : min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) ≤ 1 := by
    rcases le_total k 0 with hk | hk
    · exact (min_le_right _ _).trans (zpow_le_one_of_nonpos₀ one_le_two hk)
    · exact (min_le_left _ _).trans (zpow_le_one_of_nonpos₀ one_le_two (by omega))
  calc netMesh B η s k m
      ≤ (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) := netMesh_le_min_zpow hB k m
    _ ≤ (1 / (2 * B)) * 1 := mul_le_mul_of_nonneg_left hmin (by positivity)
    _ = 1 / (2 * B) := mul_one _

/-- Upper bound `netMesh B η s k m ≤ 2^(k - 1)` when `B ≥ 1`. -/
theorem netMesh_le_zpow_pred {B η : ℝ} (hB : 1 ≤ B) {s : ℕ → ℝ} (k : ℤ) (m : ℕ) :
    netMesh B η s k m ≤ (2 : ℝ) ^ (k - 1) := by
  have hBpos : 0 < B := by linarith
  have hB1 : 1 / (2 * B) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hmin : min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) ≤ (2 : ℝ) ^ k := min_le_right _ _
  calc netMesh B η s k m
      ≤ (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) := netMesh_le_min_zpow hBpos k m
    _ ≤ (1 / 2) * (2 : ℝ) ^ k :=
        mul_le_mul hB1 hmin (le_min (zpow_pos zero_lt_two _).le (zpow_pos zero_lt_two _).le)
          (by norm_num)
    _ = (2 : ℝ) ^ (k - 1) := by
        rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]; ring

/-- Upper bound `netMesh B η s k m ≤ s m / η` when `B ≥ 1`, `η > 0`, and `s m > 0`
(`main.tex:495`). -/
theorem netMesh_le_thresh_div {B η : ℝ} (hB : 1 ≤ B) (hη : 0 < η) {s : ℕ → ℝ}
    {m : ℕ} (hsm : 0 < s m) (k : ℤ) :
    netMesh B η s k m ≤ s m / η := by
  have hBpos : 0 < B := by linarith
  have h12 : (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) ≤ 1 := by
    have hB1 : 1 / (2 * B) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hmin : min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) ≤ 1 := by
      rcases le_total k 0 with hk | hk
      · exact (min_le_right _ _).trans (zpow_le_one_of_nonpos₀ one_le_two hk)
      · exact (min_le_left _ _).trans (zpow_le_one_of_nonpos₀ one_le_two (by omega))
    calc (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k)
        ≤ 1 * 1 := mul_le_mul hB1 hmin (le_min (zpow_pos zero_lt_two _).le
          (zpow_pos zero_lt_two _).le) zero_le_one
      _ = 1 := one_mul 1
  have h3 : min (s m / η) 1 ≤ s m / η := min_le_left _ 1
  have h3_nn : 0 ≤ min (s m / η) 1 := le_min (div_pos hsm hη).le zero_le_one
  unfold netMesh
  calc (1 / (2 * B)) * min ((2 : ℝ) ^ (-k)) ((2 : ℝ) ^ k) * min (s m / η) 1
      ≤ 1 * (s m / η) := mul_le_mul h12 h3 h3_nn zero_le_one
    _ = s m / η := one_mul _

/-- Existence of a finite `ε`-net `G ⊆ K` containing `0` for any compact set `K` with `0 ∈ K`
and `ε > 0` (`main.tex:384`). -/
theorem exists_origin_net {X : Type*} [NormedAddCommGroup X] {K : Set X} (hK : IsCompact K)
    (h0 : (0 : X) ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ G : Finset X, (0 : X) ∈ G ∧ (G : Set X) ⊆ K ∧
      ∀ x ∈ K, ∃ g ∈ G, ‖x - g‖ ≤ ε := by
  classical
  obtain ⟨S, hSK, hS_fin, hS_cov⟩ := hK.elim_finite_subcover_image
    (fun c _ ↦ Metric.isOpen_ball (x := c) (ε := ε))
    (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hε))
  let G : Finset X := insert 0 hS_fin.toFinset
  refine ⟨G, Finset.mem_insert_self 0 _, ?_, fun x hx ↦ ?_⟩
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgS
    · exact h0
    · exact hSK (hS_fin.mem_toFinset.mp hgS)
  · obtain ⟨c, hcS, hxc⟩ := Set.mem_iUnion₂.mp (hS_cov hx)
    refine ⟨c, Finset.mem_insert_of_mem (hS_fin.mem_toFinset.mpr hcS), ?_⟩
    simpa [dist_eq_norm] using (Metric.mem_ball.mp hxc).le

/-- Nearest-point net retraction `φ_net : X → X` into a finite net `G` with `0 ∈ G`, sending `0` to
`0` and approximating every `x ∈ K` within `ε` (`main.tex:385-388`). -/
noncomputable def netProj {X : Type*} [NormedAddCommGroup X] (G : Finset X) (h0 : (0 : X) ∈ G)
    (x : X) : X := by
  classical
  exact if x = 0 then 0
    else Classical.choose (G.exists_min_image (fun g ↦ ‖x - g‖) ⟨0, h0⟩)

/-- `netProj` maps `0` to `0`. -/
theorem netProj_zero {X : Type*} [NormedAddCommGroup X] (G : Finset X) (h0 : (0 : X) ∈ G) :
    netProj G h0 0 = 0 := by
  simp [netProj]

/-- `netProj` lands in `G`. -/
theorem netProj_mem {X : Type*} [NormedAddCommGroup X] (G : Finset X) (h0 : (0 : X) ∈ G)
    (x : X) : netProj G h0 x ∈ G := by
  by_cases hx0 : x = 0
  · subst hx0; simpa [netProj] using h0
  · simp only [netProj, hx0, ↓reduceIte]
    exact (Classical.choose_spec (G.exists_min_image (fun g ↦ ‖x - g‖) ⟨0, h0⟩)).1

/-- Approximation error `‖x - netProj G h0 x‖ ≤ ε` for every `x ∈ K` (`main.tex:386`). -/
theorem norm_sub_netProj_le {X : Type*} [NormedAddCommGroup X] {K : Set X} {G : Finset X}
    (h0 : (0 : X) ∈ G) {ε : ℝ} (hε : 0 ≤ ε)
    (hnet : ∀ x ∈ K, ∃ g ∈ G, ‖x - g‖ ≤ ε)
    {x : X} (hx : x ∈ K) :
    ‖x - netProj G h0 x‖ ≤ ε := by
  by_cases hx0 : x = 0
  · subst hx0; simpa [netProj] using hε
  · obtain ⟨g, hgG, hxg⟩ := hnet x hx
    simp only [netProj, hx0, ↓reduceIte]
    have hmin := (Classical.choose_spec (G.exists_min_image (fun g ↦ ‖x - g‖) ⟨0, h0⟩)).2 g hgG
    exact hmin.trans hxg

/-- Two-sided distance distortion bound for `netProj` on `K` (`main.tex:388`). -/
theorem netProj_dist_bounds {X : Type*} [NormedAddCommGroup X] {K : Set X} {G : Finset X}
    (h0 : (0 : X) ∈ G) {ε : ℝ} (hε : 0 ≤ ε)
    (hnet : ∀ x ∈ K, ∃ g ∈ G, ‖x - g‖ ≤ ε)
    {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    ‖x - y‖ - 2 * ε ≤ ‖netProj G h0 x - netProj G h0 y‖ ∧
      ‖netProj G h0 x - netProj G h0 y‖ ≤ ‖x - y‖ + 2 * ε := by
  have hx_err := norm_sub_netProj_le h0 hε hnet hx
  have hy_err := norm_sub_netProj_le h0 hε hnet hy
  refine ⟨?_, ?_⟩
  · have htri : ‖x - y‖ ≤ ‖x - netProj G h0 x‖ +
        ‖netProj G h0 x - netProj G h0 y‖ + ‖netProj G h0 y - y‖ := by
      calc ‖x - y‖ = ‖(x - netProj G h0 x) +
              (netProj G h0 x - netProj G h0 y) + (netProj G h0 y - y)‖ := by
            congr 1; abel
        _ ≤ ‖(x - netProj G h0 x) + (netProj G h0 x - netProj G h0 y)‖ +
              ‖netProj G h0 y - y‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    rw [norm_sub_rev (netProj G h0 y) y] at htri
    linarith
  · calc ‖netProj G h0 x - netProj G h0 y‖
        = ‖(netProj G h0 x - x) + (x - y) + (y - netProj G h0 y)‖ := by congr 1; abel
      _ ≤ ‖(netProj G h0 x - x) + (x - y)‖ + ‖y - netProj G h0 y‖ := norm_add_le _ _
      _ ≤ ‖netProj G h0 x - x‖ + ‖x - y‖ + ‖y - netProj G h0 y‖ := by
          gcongr; exact norm_add_le _ _
      _ = ‖x - netProj G h0 x‖ + ‖x - y‖ + ‖y - netProj G h0 y‖ := by
          rw [norm_sub_rev (netProj G h0 x) x]
      _ ≤ ε + ‖x - y‖ + ε := by linarith
      _ = ‖x - y‖ + 2 * ε := by ring

end DyadicNets

section LocalSeriesAndInterp

/-- Single-scale FDD-mapped net term `R_{k, m}(φ_{k, m}(x)) ∈ Z` (`main.tex:393`). -/
noncomputable def scaleTerm {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    (R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p))
    (φ : ℤ × ℕ → X → X) (hφG : ∀ p x, φ p x ∈ G p)
    (k : ℤ) (m : ℕ) (x : X) : (⨆ j, H j).topologicalClosure :=
  ⟨((R (k, m) ⟨φ (k, m) x, Submodule.subset_span (hφG (k, m) x)⟩ : H (pairIndexEquiv (k, m))) : Y),
    (⨆ j, H j).le_topologicalClosure
      ((le_iSup H (pairIndexEquiv (k, m)))
        (R (k, m) ⟨φ (k, m) x, Submodule.subset_span (hφG (k, m) x)⟩).2)⟩

/-- `scaleTerm` vanishes at `0` when `φ (k, m) 0 = 0`. -/
theorem scaleTerm_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    (R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p))
    (φ : ℤ × ℕ → X → X) (hφG : ∀ p x, φ p x ∈ G p)
    (hφ0 : ∀ p, φ p 0 = 0) (k : ℤ) (m : ℕ) :
    scaleTerm R φ hφG k m 0 = 0 := by
  ext
  have hsub : (⟨φ (k, m) 0, Submodule.subset_span (hφG (k, m) 0)⟩ :
      Submodule.span ℝ (G (k, m) : Set X)) = 0 := Subtype.ext (hφ0 (k, m))
  simp [scaleTerm, hsub]

/-- Norm bound `‖scaleTerm ... x‖ ≤ ‖x‖ + ε_{k,m}` when `‖R_{k,m}‖ ≤ 1`. -/
theorem norm_scaleTerm_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p)}
    (hR1 : ∀ p, ‖(R p : (Submodule.span ℝ (G p : Set X)) →L[ℝ] H (pairIndexEquiv p))‖ ≤ 1)
    {φ : ℤ × ℕ → X → X} (hφG : ∀ p x, φ p x ∈ G p)
    {ε : ℤ × ℕ → ℝ} {K : ℤ → Set X}
    (hφ_err : ∀ k m, ∀ x ∈ K k, ‖x - φ (k, m) x‖ ≤ ε (k, m))
    {k : ℤ} {x : X} (hx : x ∈ K k) (m : ℕ) :
    ‖scaleTerm R φ hφG k m x‖ ≤ ‖x‖ + ε (k, m) := by
  have h1 : ‖scaleTerm R φ hφG k m x‖ ≤ ‖φ (k, m) x‖ := by
    change ‖((R (k, m) ⟨φ (k, m) x, Submodule.subset_span (hφG (k, m) x)⟩ :
      H (pairIndexEquiv (k, m))) : Y)‖ ≤ _
    rw [Submodule.norm_coe]
    let Rkm : (Submodule.span ℝ (G (k, m) : Set X)) →L[ℝ] H (pairIndexEquiv (k, m)) := R (k, m)
    calc ‖Rkm ⟨φ (k, m) x, Submodule.subset_span (hφG (k, m) x)⟩‖
        ≤ ‖Rkm‖ * ‖(⟨φ (k, m) x, Submodule.subset_span (hφG (k, m) x)⟩ :
            Submodule.span ℝ (G (k, m) : Set X))‖ := Rkm.le_opNorm _
      _ ≤ 1 * ‖φ (k, m) x‖ :=
          mul_le_mul (hR1 (k, m)) le_rfl (norm_nonneg _) zero_le_one
      _ = ‖φ (k, m) x‖ := one_mul _
  have h2 : ‖φ (k, m) x‖ ≤ ‖x‖ + ε (k, m) := by
    calc ‖φ (k, m) x‖ = ‖x + (φ (k, m) x - x)‖ := by congr 1; abel
      _ ≤ ‖x‖ + ‖φ (k, m) x - x‖ := norm_add_le _ _
      _ = ‖x‖ + ‖x - φ (k, m) x‖ := by rw [norm_sub_rev]
      _ ≤ ‖x‖ + ε (k, m) := by gcongr; exact hφ_err k m x hx
  exact h1.trans h2

/-- Difference norm bound `‖scaleTerm ... x - scaleTerm ... y‖ ≤ ‖x - y‖ + 2 * ε_{k,m}`. -/
theorem norm_scaleTerm_sub_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p)}
    (hR1 : ∀ p, ‖(R p : (Submodule.span ℝ (G p : Set X)) →L[ℝ] H (pairIndexEquiv p))‖ ≤ 1)
    {φ : ℤ × ℕ → X → X} (hφG : ∀ p x, φ p x ∈ G p)
    {ε : ℤ × ℕ → ℝ} {K : ℤ → Set X}
    (hφ_err : ∀ k m, ∀ x ∈ K k, ‖x - φ (k, m) x‖ ≤ ε (k, m))
    {k : ℤ} {x y : X} (hx : x ∈ K k) (hy : y ∈ K k) (m : ℕ) :
    ‖scaleTerm R φ hφG k m x - scaleTerm R φ hφG k m y‖ ≤ ‖x - y‖ + 2 * ε (k, m) := by
  let vx : Submodule.span ℝ (G (k, m) : Set X) :=
    ⟨φ (k, m) x, Submodule.subset_span (hφG (k, m) x)⟩
  let vy : Submodule.span ℝ (G (k, m) : Set X) :=
    ⟨φ (k, m) y, Submodule.subset_span (hφG (k, m) y)⟩
  let Rkm : (Submodule.span ℝ (G (k, m) : Set X)) →L[ℝ] H (pairIndexEquiv (k, m)) := R (k, m)
  have h1 : ‖scaleTerm R φ hφG k m x - scaleTerm R φ hφG k m y‖ ≤ ‖φ (k, m) x - φ (k, m) y‖ := by
    change ‖((R (k, m) vx : H (pairIndexEquiv (k, m))) : Y) -
      ((R (k, m) vy : H (pairIndexEquiv (k, m))) : Y)‖ ≤ _
    rw [← Submodule.coe_sub, Submodule.norm_coe, ← map_sub]
    calc ‖Rkm (vx - vy)‖
        ≤ ‖Rkm‖ * ‖vx - vy‖ := Rkm.le_opNorm _
      _ ≤ 1 * ‖φ (k, m) x - φ (k, m) y‖ :=
          mul_le_mul (hR1 (k, m)) le_rfl (norm_nonneg _) zero_le_one
      _ = ‖φ (k, m) x - φ (k, m) y‖ := one_mul _
  have hx_err := hφ_err k m x hx
  have hy_err := hφ_err k m y hy
  have h2 : ‖φ (k, m) x - φ (k, m) y‖ ≤ ‖x - y‖ + 2 * ε (k, m) := by
    calc ‖φ (k, m) x - φ (k, m) y‖
        = ‖(φ (k, m) x - x) + (x - y) + (y - φ (k, m) y)‖ := by congr 1; abel
      _ ≤ ‖(φ (k, m) x - x) + (x - y)‖ + ‖y - φ (k, m) y‖ := norm_add_le _ _
      _ ≤ ‖φ (k, m) x - x‖ + ‖x - y‖ + ‖y - φ (k, m) y‖ := by gcongr; exact norm_add_le _ _
      _ = ‖x - φ (k, m) x‖ + ‖x - y‖ + ‖y - φ (k, m) y‖ := by rw [norm_sub_rev (φ (k, m) x) x]
      _ ≤ ε (k, m) + ‖x - y‖ + ε (k, m) := by linarith
      _ = ‖x - y‖ + 2 * ε (k, m) := by ring
  exact h1.trans h2

/-- Local dyadic series map `f_k(x) = ∑_{n=0}^∞ 2^(-(n+1)) R_{k, n+1}(φ_{k, n+1}(x))`
(`main.tex:397-399`). -/
noncomputable def localSeriesMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    (R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p))
    (φ : ℤ × ℕ → X → X) (hφG : ∀ p x, φ p x ∈ G p)
    (k : ℤ) (x : X) : (⨆ j, H j).topologicalClosure :=
  ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) • scaleTerm R φ hφG k (n + 1) x

/-- Summability of the dyadic series defining `localSeriesMap` on `dyadicBall M k`. -/
theorem summable_localSeriesMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p)}
    (hR1 : ∀ p, ‖(R p : (Submodule.span ℝ (G p : Set X)) →L[ℝ] H (pairIndexEquiv p))‖ ≤ 1)
    {φ : ℤ × ℕ → X → X} (hφG : ∀ p x, φ p x ∈ G p)
    {B η : ℝ} (hB : 1 ≤ B) {s : ℕ → ℝ}
    {M : Set X}
    (hφ_err : ∀ k m, ∀ x ∈ dyadicBall M k, ‖x - φ (k, m) x‖ ≤ netMesh B η s k m)
    {k : ℤ} {x : X} (hx : x ∈ dyadicBall M k) :
    Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) • scaleTerm R φ hφG k (n + 1) x) := by
  have hZ_complete : CompleteSpace ((⨆ j, H j).topologicalClosure) :=
    (⨆ j, H j).isClosed_topologicalClosure.completeSpace_coe
  have hgeom : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) * (‖x‖ + (2 : ℝ) ^ (k - 1))) :=
    (Summable.mul_right ((1 / 2 : ℝ) * (‖x‖ + (2 : ℝ) ^ (k - 1)))
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))).congr
      fun n ↦ by ring
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_scaleTerm_le (ε := fun p ↦ netMesh B η s p.1 p.2) hR1 hφG hφ_err hx (n + 1)).trans
    (add_le_add le_rfl (netMesh_le_zpow_pred hB k (n + 1)))

/-- `localSeriesMap` vanishes at `0`. -/
theorem localSeriesMap_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    (R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p))
    (φ : ℤ × ℕ → X → X) (hφG : ∀ p x, φ p x ∈ G p)
    (hφ0 : ∀ p, φ p 0 = 0) (k : ℤ) :
    localSeriesMap R φ hφG k 0 = 0 := by
  simp [localSeriesMap, scaleTerm_zero R φ hφG hφ0]

/-- Norm upper bound `‖localSeriesMap ... k x‖ ≤ ‖x‖ + 2^(k + 1)` on `dyadicBall M k`
(`main.tex:429, 447, 464`). -/
theorem norm_localSeriesMap_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p)}
    (hR1 : ∀ p, ‖(R p : (Submodule.span ℝ (G p : Set X)) →L[ℝ] H (pairIndexEquiv p))‖ ≤ 1)
    {φ : ℤ × ℕ → X → X} (hφG : ∀ p x, φ p x ∈ G p)
    {B η : ℝ} (hB : 1 ≤ B) {s : ℕ → ℝ}
    {M : Set X}
    (hφ_err : ∀ k m, ∀ x ∈ dyadicBall M k, ‖x - φ (k, m) x‖ ≤ netMesh B η s k m)
    {k : ℤ} {x : X} (hx : x ∈ dyadicBall M k) :
    ‖localSeriesMap R φ hφG k x‖ ≤ ‖x‖ + (2 : ℝ) ^ (k + 1) := by
  let _ : CompleteSpace ((⨆ j, H j).topologicalClosure) :=
    (⨆ j, H j).isClosed_topologicalClosure.completeSpace_coe
  have hsum := summable_localSeriesMap hR1 hφG hB hφ_err hx
  have hgeom_val : (∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) * (‖x‖ + (2 : ℝ) ^ (k - 1))) =
      ‖x‖ + (2 : ℝ) ^ (k - 1) := by
    have h1 : (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) * (‖x‖ + (2 : ℝ) ^ (k - 1))) =
        fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * (‖x‖ + (2 : ℝ) ^ (k - 1))) := by
      ext n; ring
    rw [h1, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hgeom_sum : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) * (‖x‖ + (2 : ℝ) ^ (k - 1))) :=
    (Summable.mul_right ((1 / 2 : ℝ) * (‖x‖ + (2 : ℝ) ^ (k - 1)))
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))).congr
      fun n ↦ by ring
  have hbound : ∀ n : ℕ,
      ‖((1 / 2 : ℝ) ^ (n + 1)) • scaleTerm R φ hφG k (n + 1) x‖ ≤
      ((1 / 2 : ℝ) ^ (n + 1)) * (‖x‖ + (2 : ℝ) ^ (k - 1)) := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      ((norm_scaleTerm_le (ε := fun p ↦ netMesh B η s p.1 p.2) hR1 hφG hφ_err hx (n + 1)).trans
        (add_le_add le_rfl (netMesh_le_zpow_pred hB k (n + 1)))) (by positivity)
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖((1 / 2 : ℝ) ^ (n + 1)) • scaleTerm R φ hφG k (n + 1) x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom_sum
  calc ‖localSeriesMap R φ hφG k x‖
      ≤ ∑' n : ℕ, ‖((1 / 2 : ℝ) ^ (n + 1)) • scaleTerm R φ hφG k (n + 1) x‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) * (‖x‖ + (2 : ℝ) ^ (k - 1)) :=
        Summable.tsum_le_tsum hbound hnorm_sum hgeom_sum
    _ = ‖x‖ + (2 : ℝ) ^ (k - 1) := hgeom_val
    _ ≤ ‖x‖ + (2 : ℝ) ^ (k + 1) := by
        gcongr
        · norm_num
        · omega

/-- Lipschitz-plus-slack bound `‖localSeriesMap ... k x - localSeriesMap ... k y‖ ≤ ‖x - y‖ + 1 / B`
on `dyadicBall M k` (`main.tex:403-407`). -/
theorem norm_localSeriesMap_sub_le {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p)}
    (hR1 : ∀ p, ‖(R p : (Submodule.span ℝ (G p : Set X)) →L[ℝ] H (pairIndexEquiv p))‖ ≤ 1)
    {φ : ℤ × ℕ → X → X} (hφG : ∀ p x, φ p x ∈ G p)
    {B η : ℝ} (hB : 1 ≤ B) {s : ℕ → ℝ}
    {M : Set X}
    (hφ_err : ∀ k m, ∀ x ∈ dyadicBall M k, ‖x - φ (k, m) x‖ ≤ netMesh B η s k m)
    {k : ℤ} {x y : X} (hx : x ∈ dyadicBall M k) (hy : y ∈ dyadicBall M k) :
    ‖localSeriesMap R φ hφG k x - localSeriesMap R φ hφG k y‖ ≤ ‖x - y‖ + 1 / B := by
  let _ : CompleteSpace ((⨆ j, H j).topologicalClosure) :=
    (⨆ j, H j).isClosed_topologicalClosure.completeSpace_coe
  have hBpos : 0 < B := by linarith
  have hsum_x := summable_localSeriesMap hR1 hφG hB hφ_err hx
  have hsum_y := summable_localSeriesMap hR1 hφG hB hφ_err hy
  have hdiff : localSeriesMap R φ hφG k x - localSeriesMap R φ hφG k y =
      ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) •
        (scaleTerm R φ hφG k (n + 1) x - scaleTerm R φ hφG k (n + 1) y) := by
    rw [localSeriesMap, localSeriesMap, ← hsum_x.tsum_sub hsum_y]
    exact tsum_congr fun n ↦ (smul_sub _ _ _).symm
  have hterm_bound : ∀ n : ℕ,
      ‖((1 / 2 : ℝ) ^ (n + 1)) •
        (scaleTerm R φ hφG k (n + 1) x - scaleTerm R φ hφG k (n + 1) y)‖ ≤
      ((1 / 2 : ℝ) ^ (n + 1)) * (‖x - y‖ + 1 / B) := fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hmesh := netMesh_le_inv_two_B (η := η) (s := s) hBpos k (n + 1)
    have h2mesh : 2 * netMesh B η s k (n + 1) ≤ 1 / B := by
      calc 2 * netMesh B η s k (n + 1) ≤ 2 * (1 / (2 * B)) := by linarith
        _ = 1 / B := by field_simp [hBpos.ne']
    exact (norm_scaleTerm_sub_le (ε := fun p ↦ netMesh B η s p.1 p.2)
      hR1 hφG hφ_err hx hy (n + 1)).trans (by linarith)
  have hgeom_sum : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) * (‖x - y‖ + 1 / B)) :=
    (Summable.mul_right ((1 / 2 : ℝ) * (‖x - y‖ + 1 / B))
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))).congr
      fun n ↦ by ring
  have hgeom_val : (∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) * (‖x - y‖ + 1 / B)) = ‖x - y‖ + 1 / B := by
    have h1 : (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1)) * (‖x - y‖ + 1 / B)) =
        fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) * (‖x - y‖ + 1 / B)) := by
      ext n; ring
    rw [h1, tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    ring
  have hnorm_sum : Summable (fun n : ℕ ↦
      ‖((1 / 2 : ℝ) ^ (n + 1)) •
        (scaleTerm R φ hφG k (n + 1) x - scaleTerm R φ hφG k (n + 1) y)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bound hgeom_sum
  rw [hdiff]
  calc ‖∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) •
          (scaleTerm R φ hφG k (n + 1) x - scaleTerm R φ hφG k (n + 1) y)‖
      ≤ ∑' n : ℕ, ‖((1 / 2 : ℝ) ^ (n + 1)) •
          (scaleTerm R φ hφG k (n + 1) x - scaleTerm R φ hφG k (n + 1) y)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, ((1 / 2 : ℝ) ^ (n + 1)) * (‖x - y‖ + 1 / B) :=
        Summable.tsum_le_tsum hterm_bound hnorm_sum hgeom_sum
    _ = ‖x - y‖ + 1 / B := hgeom_val

/-- Block-projection identity `Q_{r, m}(f_k(x)) = δ_{r, k} * 2^(-m) * φ_{k, m}(x)` for `m ≥ 1`
(`main.tex:482-486`). -/
theorem indexedBlockProj_localSeriesMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {G : ℤ × ℕ → Finset X}
    {H : ℕ → Submodule ℝ Y}
    {R : ∀ p : ℤ × ℕ, (Submodule.span ℝ (G p : Set X)) ≃L[ℝ] H (pairIndexEquiv p)}
    (hR1 : ∀ p, ‖(R p : (Submodule.span ℝ (G p : Set X)) →L[ℝ] H (pairIndexEquiv p))‖ ≤ 1)
    {P : ℕ → ((⨆ j, H j).topologicalClosure) →L[ℝ] ((⨆ j, H j).topologicalClosure)}
    (hP_fix : ∀ j x, x ∈ ⨆ i ≤ j, H i →
      ∀ hx : x ∈ (⨆ j, H j).topologicalClosure, P j ⟨x, hx⟩ = ⟨x, hx⟩)
    (hP_ran : ∀ j (z : (⨆ j, H j).topologicalClosure),
      ((P j z : (⨆ j, H j).topologicalClosure) : Y) ∈ ⨆ i ≤ j, H i)
    (hP_comp : ∀ j k : ℕ, P j ∘L P k = P (min j k))
    (hP_ker : ∀ j (z : (⨆ j, H j).topologicalClosure),
      P j z = 0 ↔ (z : Y) ∈ (⨆ i > j, H i).topologicalClosure)
    {φ : ℤ × ℕ → X → X} (hφG : ∀ p x, φ p x ∈ G p)
    {B η : ℝ} (hB : 1 ≤ B) {s : ℕ → ℝ}
    {M : Set X}
    (hφ_err : ∀ k m, ∀ x ∈ dyadicBall M k, ‖x - φ (k, m) x‖ ≤ netMesh B η s k m)
    {k r : ℤ} {x : X} (hx : x ∈ dyadicBall M k) (n : ℕ) :
    ((indexedBlockProj R hP_fix hP_ran hP_comp hP_ker (r, n + 1)
      (localSeriesMap R φ hφG k x) :
      Submodule.span ℝ (G (r, n + 1) : Set X)) : X) =
      if r = k then ((1 / 2 : ℝ) ^ (n + 1)) • φ (k, n + 1) x else 0 := by
  have hsum := summable_localSeriesMap hR1 hφG hB hφ_err hx
  have hmap : indexedBlockProj R hP_fix hP_ran hP_comp hP_ker (r, n + 1)
      (localSeriesMap R φ hφG k x) =
      ∑' j : ℕ, ((1 / 2 : ℝ) ^ (j + 1)) •
        indexedBlockProj R hP_fix hP_ran hP_comp hP_ker (r, n + 1)
          (scaleTerm R φ hφG k (j + 1) x) := by
    rw [localSeriesMap, (indexedBlockProj R hP_fix hP_ran hP_comp hP_ker (r, n + 1)).map_tsum hsum]
    exact tsum_congr fun j ↦ map_smul _ _ _
  have hterm : ∀ j : ℕ,
      ((1 / 2 : ℝ) ^ (j + 1)) •
        indexedBlockProj R hP_fix hP_ran hP_comp hP_ker (r, n + 1)
          (scaleTerm R φ hφG k (j + 1) x) =
      if j = n then
        if h : r = k then
          ((1 / 2 : ℝ) ^ (n + 1)) •
            ⟨φ (r, n + 1) x, Submodule.subset_span (hφG (r, n + 1) x)⟩
        else 0
      else 0 := fun j ↦ by
    by_cases hjn : j = n
    · subst hjn
      by_cases hrk : r = k
      · subst hrk
        simp only [↓reduceIte, ↓reduceDIte]
        congr 1
        exact indexedBlockProj_apply_mem hP_fix hP_ran hP_comp hP_ker (r, j + 1)
          ⟨φ (r, j + 1) x, Submodule.subset_span (hφG (r, j + 1) x)⟩ _
      · have hne : (k, j + 1) ≠ (r, j + 1) := fun h ↦ hrk (Prod.mk.inj h).1.symm
        simp only [↓reduceIte, hrk, ↓reduceDIte]
        dsimp only [scaleTerm]
        rw [indexedBlockProj_apply_mem_of_ne hP_fix hP_ran hP_comp hP_ker hne
          (R (k, j + 1) ⟨φ (k, j + 1) x, Submodule.subset_span (hφG (k, j + 1) x)⟩).2 _,
          smul_zero]
    · have hne : (k, j + 1) ≠ (r, n + 1) := fun h ↦ hjn (Nat.succ.inj (Prod.mk.inj h).2)
      simp only [hjn, ↓reduceIte]
      dsimp only [scaleTerm]
      rw [indexedBlockProj_apply_mem_of_ne hP_fix hP_ran hP_comp hP_ker hne
        (R (k, j + 1) ⟨φ (k, j + 1) x, Submodule.subset_span (hφG (k, j + 1) x)⟩).2 _,
        smul_zero]
  rw [hmap, tsum_congr hterm, tsum_ite_eq]
  by_cases hrk : r = k
  · subst hrk; simp
  · simp [hrk]

/-- Dyadic shell index `k = ⌊log_2 ‖x‖⌋` satisfying `2^k ≤ ‖x‖ < 2^(k + 1)` for `x ≠ 0`. -/
noncomputable def dyadicShellIndex {X : Type*} [NormedAddCommGroup X] (x : X) : ℤ :=
  ⌊Real.logb 2 ‖x‖⌋

/-- Shell inequalities `2^(dyadicShellIndex x) ≤ ‖x‖ < 2^(dyadicShellIndex x + 1)` for `x ≠ 0`. -/
theorem zpow_dyadicShellIndex_bounds {X : Type*} [NormedAddCommGroup X] {x : X} (hx : x ≠ 0) :
    (2 : ℝ) ^ dyadicShellIndex x ≤ ‖x‖ ∧ ‖x‖ < (2 : ℝ) ^ (dyadicShellIndex x + 1) := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1 : (dyadicShellIndex x : ℝ) ≤ Real.logb 2 ‖x‖ := Int.floor_le _
  have h2 : Real.logb 2 ‖x‖ < (dyadicShellIndex x : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨?_, ?_⟩
  · have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two h1
    rwa [Real.rpow_logb zero_lt_two (by norm_num) hx_pos, Real.rpow_intCast] at hpow
  · have hpow := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h2
    rw [Real.rpow_logb zero_lt_two (by norm_num) hx_pos, ← Int.cast_one, ← Int.cast_add,
      Real.rpow_intCast] at hpow
    exact hpow

/-- Uniqueness of the dyadic shell index `k` with `2^k ≤ ‖x‖ < 2^(k + 1)`. -/
theorem dyadicShellIndex_eq_of_bounds {X : Type*} [NormedAddCommGroup X] {x : X} {k : ℤ}
    (hlo : (2 : ℝ) ^ k ≤ ‖x‖) (hhi : ‖x‖ < (2 : ℝ) ^ (k + 1)) :
    dyadicShellIndex x = k := by
  have hx : x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hlo
    exact not_lt.mpr hlo (zpow_pos zero_lt_two k)
  obtain ⟨hlo', hhi'⟩ := zpow_dyadicShellIndex_bounds hx
  have h1 : dyadicShellIndex x < k + 1 :=
    (zpow_lt_zpow_iff_right₀ one_lt_two).mp (hlo'.trans_lt hhi)
  have h2 : k < dyadicShellIndex x + 1 :=
    (zpow_lt_zpow_iff_right₀ one_lt_two).mp (hlo.trans_lt hhi')
  omega

/-- Dyadic interpolation weight `λ_{k, x} = (2^(k + 1) - ‖x‖) / 2^k` (`main.tex:414`). -/
noncomputable def dyadicWeight {X : Type*} [NormedAddCommGroup X] (k : ℤ) (x : X) : ℝ :=
  ((2 : ℝ) ^ (k + 1) - ‖x‖) / (2 : ℝ) ^ k

/-- Defining equation for `dyadicWeight`. -/
theorem dyadicWeight_def {X : Type*} [NormedAddCommGroup X] (k : ℤ) (x : X) :
    dyadicWeight k x = ((2 : ℝ) ^ (k + 1) - ‖x‖) / (2 : ℝ) ^ k := by
  simp [dyadicWeight]

/-- Weight bounds `0 ≤ dyadicWeight k x ≤ 1` on the closed shell `2^k ≤ ‖x‖ ≤ 2^(k + 1)`. -/
theorem dyadicWeight_bounds {X : Type*} [NormedAddCommGroup X] {k : ℤ} {x : X}
    (hlo : (2 : ℝ) ^ k ≤ ‖x‖) (hhi : ‖x‖ ≤ (2 : ℝ) ^ (k + 1)) :
    0 ≤ dyadicWeight k x ∧ dyadicWeight k x ≤ 1 := by
  have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos zero_lt_two k
  have hk1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  refine ⟨div_nonneg (by linarith) hk_pos.le, ?_⟩
  rw [dyadicWeight, div_le_one hk_pos]
  linarith

/-- Global dyadic interpolation map `f : X → Y` (`main.tex:409-414`): sends `0 ↦ 0` and
interpolates `λ_x f_k(x) + (1 - λ_x) f_{k+1}(x)` on `2^k ≤ ‖x‖ < 2^(k + 1)`. -/
noncomputable def dyadicInterpMap {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (fk : ℤ → X → Y) (x : X) : Y := by
  classical
  exact if x = 0 then 0
    else
      let k := dyadicShellIndex x
      dyadicWeight k x • fk k x + (1 - dyadicWeight k x) • fk (k + 1) x

/-- Defining equation for `dyadicInterpMap` at `x ≠ 0`. -/
theorem dyadicInterpMap_of_ne_zero {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (fk : ℤ → X → Y) {x : X} (hx : x ≠ 0) :
    dyadicInterpMap fk x =
      let k := dyadicShellIndex x
      dyadicWeight k x • fk k x + (1 - dyadicWeight k x) • fk (k + 1) x := by
  simp [dyadicInterpMap, hx]

/-- `dyadicInterpMap fk 0 = 0` (`main.tex:422`). -/
theorem dyadicInterpMap_zero {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (fk : ℤ → X → Y) :
    dyadicInterpMap fk 0 = 0 := by
  simp [dyadicInterpMap]

/-- On every closed dyadic shell `2^k ≤ ‖x‖ ≤ 2^(k + 1)`, `dyadicInterpMap` equals the convex
combination `dyadicWeight k x • fk k x + (1 - dyadicWeight k x) • fk (k + 1) x` (`main.tex:413`). -/
theorem dyadicInterpMap_eq_of_mem_shell {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (fk : ℤ → X → Y) {k : ℤ} {x : X}
    (hlo : (2 : ℝ) ^ k ≤ ‖x‖) (hhi : ‖x‖ ≤ (2 : ℝ) ^ (k + 1)) :
    dyadicInterpMap fk x =
      dyadicWeight k x • fk k x + (1 - dyadicWeight k x) • fk (k + 1) x := by
  have hx : x ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hlo
    exact not_lt.mpr hlo (zpow_pos zero_lt_two k)
  rcases hhi.eq_or_lt with heq | hlt
  · have hidx : dyadicShellIndex x = k + 1 := by
      refine dyadicShellIndex_eq_of_bounds (heq ▸ le_rfl) ?_
      rw [heq]
      exact zpow_lt_zpow_right₀ one_lt_two (by omega)
    have hwk : dyadicWeight k x = 0 := by
      simp [dyadicWeight, heq]
    have hwk1 : dyadicWeight (k + 1) x = 1 := by
      have hk1_pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := zpow_pos zero_lt_two (k + 1)
      have hk2 : (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1) := by
        rw [zpow_add₀ (by norm_num), zpow_one]; ring
      rw [dyadicWeight, heq, hk2, show 2 * (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k + 1) =
        (2 : ℝ) ^ (k + 1) by ring, div_self hk1_pos.ne']
    simp [dyadicInterpMap, hx, hidx, hwk, hwk1]
  · have hidx : dyadicShellIndex x = k := dyadicShellIndex_eq_of_bounds hlo hlt
    simp [dyadicInterpMap, hx, hidx]

end LocalSeriesAndInterp

end Papers.arxiv_2209_11828

end
