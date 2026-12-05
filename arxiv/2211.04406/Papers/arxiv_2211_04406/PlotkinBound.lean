module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Shashank Vatedka, "Multiple
   Packing: Lower and Upper Bounds", arXiv:2211.04406, https://arxiv.org/abs/2211.04406.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import PaperLib.Geometry.Sphere.Cap
public import Papers.arxiv_2211_04406.RadiiAndReduction

/-!
# Plotkin-Type Upper Bound and Ramsey Subcode Extraction

This module formalizes Section 14 (`\label{sec:plotkin}`) of `arXiv:2211.04406` under standard
Lean axioms:

1. **Diagonal multicolor Ramsey numbers (`\label{def:ramsey-number}`,
   `\label{thm:bound-ramsey-number}`)**: `diagonalRamsey N M` via
   `SimpleGraph.multicolorCliqueRamsey`, monotonicity in both parameters, and the exponential upper
   bound `diagonalRamsey N M ≤ 2 ^ (N * M ^ (N - 1))` for `2 ≤ N` and `1 ≤ M`.
2. **Ramsey subcode extraction (`\label{lem:subcode-extraction}`)**: extraction of a nearly
   equidistant `M`-element subcode from any sufficiently large finite code in `closedBall v R`,
   together with the ball-code specialization on `closedBall 0 √(n * P)`.
3. **Ball and spherical caps**: `ballCap`, `sphericalCap`, radial scaling identification with
   `Metric.closedSphericalCap`, and the enclosing-ball inclusion `ballCap_subset_closedBall` for
   `0 < α ≤ π / 2`.
4. **Equidistant radius pinching and double counting (`\label{eqn:ub-doublecount}`)**: exact
   centroid-distance identity, pinching of `avgRadSq` and `chebRadSq` on nearly equidistant
   `L`-tuples, and the pairwise squared-distance double-counting upper bound in a closed ball.
5. **Plotkin-type bound and capacity vanishing (`\label{thm:plotkin}`)**: uniform dimension-free
   cardinality bound on a ball cap or spherical cap of angular radius `0 < α ≤ π / 2`, and
   vanishing of `boundedCapacity P N L` and `boundedAvgRadCapacity P N L` for `N > ((L - 1)/L) P`.

## Main declarations

- `Papers.«arxiv-2211.04406».diagonalRamsey`,
  `Papers.«arxiv-2211.04406».diagonalRamsey_le_two_pow`: diagonal `N`-color Ramsey number and its
  exponential upper bound for `2 ≤ N`, `1 ≤ M`.
- `Papers.«arxiv-2211.04406».subcode_extraction_closedBall`,
  `Papers.«arxiv-2211.04406».subcode_extraction`: quantitative Ramsey subcode extraction on closed
  Euclidean balls.
- `Papers.«arxiv-2211.04406».ballCap`, `Papers.«arxiv-2211.04406».sphericalCap`,
  `Papers.«arxiv-2211.04406».sphericalCap_eq_smul_closedSphericalCap`,
  `Papers.«arxiv-2211.04406».ballCap_subset_closedBall`: ball and spherical caps and enclosing-ball
  inclusion.
- `Papers.«arxiv-2211.04406».norm_sub_centroid_sq_eq`,
  `Papers.«arxiv-2211.04406».le_avgRadSq_of_near_equidistant`,
  `Papers.«arxiv-2211.04406».chebRadSq_le_of_near_equidistant`,
  `Papers.«arxiv-2211.04406».mean_pairwise_dist_sq_le_of_mem_closedBall`: equidistant radius
  pinching and double-counting bound.
- `Papers.«arxiv-2211.04406».plotkinCapBound`, `Papers.«arxiv-2211.04406».plotkinCapBound_mono`,
  `Papers.«arxiv-2211.04406».plotkin_bound_ballCap`,
  `Papers.«arxiv-2211.04406».plotkin_bound_sphericalCap`,
  `Papers.«arxiv-2211.04406».plotkin_boundedCapacity_eq_zero`: Plotkin-type upper bound and
  capacity vanishing above the Plotkin threshold.

## Source correspondence

Corresponds to Section 14 (`\label{sec:plotkin}`, `\label{thm:plotkin}`,
`\label{def:ramsey-number}`, `\label{thm:bound-ramsey-number}`, `\label{lem:subcode-extraction}`,
`\label{eqn:cap-assump}`, `\label{eqn:ub-doublecount}`) of `arXiv:2211.04406`.

## Formalization notes

Two statements in Section 14 of `arXiv:2211.04406` require narrowed parameter ranges:
- `\label{thm:bound-ramsey-number}` states `N ≥ 1`, whereas `R_1(M) = M` exceeds `2 ^ (1 * M ^ 0)`
  for `M ≥ 3`; the bound holds for `2 ≤ N` and `1 ≤ M`.
- `\label{thm:plotkin}` states `0 < α < π`, whereas for `π / 2 < α < π` the cap contains a full
  hemisphere while `(sin α) ^ 2` decreases toward `0`; the bound holds for `0 < α ≤ π / 2`.
See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2211_04406

open Metric Set Filter
open scoped RealInnerProductSpace Pointwise

/-! ### Private Arithmetic and Combinatorial Helpers -/

private lemma nat_le_two_pow_sub_one {N : ℕ} (hN : 1 ≤ N) : N ≤ 2 ^ (N - 1) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · norm_num
    · calc k + 1 + 1 ≤ 2 * (k + 1) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 (ih (by omega))
        _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

private lemma mul_sub_one_le_pow {k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M) :
    k * (M - 1) ≤ M ^ k := by
  induction k with
  | zero => omega
  | succ j ih =>
    rcases j with _ | j
    · simp
    · have hstep : M - 1 ≤ (M - 1) * M ^ (j + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hM)
      have hmul : M ^ (j + 1) + (M - 1) * M ^ (j + 1) = M ^ (j + 2) := by
        calc M ^ (j + 1) + (M - 1) * M ^ (j + 1)
            = (1 + (M - 1)) * M ^ (j + 1) := by ring
          _ = M * M ^ (j + 1) := by rw [Nat.add_sub_of_le hM]
          _ = M ^ (j + 2) := (pow_succ' M (j + 1)).symm
      calc (j + 2) * (M - 1) = (j + 1) * (M - 1) + (M - 1) := by ring
        _ ≤ M ^ (j + 1) + (M - 1) * M ^ (j + 1) := Nat.add_le_add (ih (by omega)) hstep
        _ = M ^ (j + 2) := hmul

private lemma multinomial_const_le_pow (N r : ℕ) :
    Nat.multinomial (Finset.univ : Finset (Fin N)) (fun _ : Fin N ↦ r) ≤ N ^ (N * r) := by
  have hsum := Finset.sum_pow_eq_sum_piAntidiag Finset.univ (fun _ : Fin N ↦ (1 : ℕ)) (N * r)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    one_pow, Finset.prod_const_one] at hsum
  rw [hsum]
  have hmem : (fun _ : Fin N ↦ r) ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) (N * r) := by
    rw [Finset.mem_piAntidiag]
    exact ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
  exact Finset.single_le_sum (f := fun k : Fin N → ℕ ↦ Nat.multinomial Finset.univ k)
    (fun _ _ ↦ Nat.zero_le _) hmem

private lemma bucket_abs_sub_le {K : ℕ} (hK : 2 ≤ K) {w t : ℝ} (hw : 0 < w)
    (ht0 : 0 ≤ t) (htK : t ≤ (K : ℝ) * w) :
    let k := min (K - 1) (Nat.floor (t / w))
    |t - ((k : ℝ) + 1 / 2) * w| ≤ w / 2 := by
  intro k
  have hlo : (k : ℝ) * w ≤ t := by
    have hk_le : (k : ℝ) ≤ (Nat.floor (t / w) : ℝ) := by
      exact_mod_cast min_le_right (K - 1) (Nat.floor (t / w))
    exact (le_div_iff₀ hw).1 (hk_le.trans (Nat.floor_le (div_nonneg ht0 hw.le)))
  have hhi : t ≤ ((k : ℝ) + 1) * w := by
    by_cases hcmp : Nat.floor (t / w) ≤ K - 1
    · rw [show k = Nat.floor (t / w) from min_eq_right hcmp]
      exact ((div_lt_iff₀ hw).1 (Nat.lt_floor_add_one (t / w))).le
    · have hk_eq : k = K - 1 := min_eq_left (by omega)
      have hK_eq : ((k : ℝ) + 1) = (K : ℝ) := by
        rw [hk_eq, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
        ring
      rwa [hK_eq]
  rw [abs_sub_le_iff]
  constructor <;> linarith

private lemma offDiag_univ_card_cast (L : ℕ) :
    (((Finset.univ : Finset (Fin L)).offDiag.card : ℕ) : ℝ) = (L : ℝ) * ((L : ℝ) - 1) := by
  have hcard : (Finset.univ : Finset (Fin L)).offDiag.card = L * L - L := by
    rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Nat.cast_sub (Nat.le_mul_self L), Nat.cast_mul]
  ring

public section

/-! ### 1. Diagonal Multicolor Ramsey Numbers and Upper Bound -/

/-- The diagonal `N`-color Ramsey number `R_N(M)`: the smallest `K` such that every `N`-coloring
of the edges of the complete graph `K_K` contains a monochromatic `M`-clique
(`\label{def:ramsey-number}`). -/
noncomputable def diagonalRamsey (N M : ℕ) : ℕ :=
  SimpleGraph.multicolorCliqueRamsey (fun _ : Fin N ↦ M)

theorem diagonalRamsey_def (N M : ℕ) :
    diagonalRamsey N M = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin N ↦ M) := by
  rfl

/-- `diagonalRamsey N M` is monotone in the target clique size `M`. -/
theorem diagonalRamsey_mono_right {N M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    diagonalRamsey N M₁ ≤ diagonalRamsey N M₂ := by
  rw [diagonalRamsey_def, diagonalRamsey_def]
  exact SimpleGraph.multicolorCliqueRamsey_mono fun _ ↦ hM

/-- `diagonalRamsey N M` is monotone in the number of colors `N` for `1 ≤ N₁`. -/
theorem diagonalRamsey_mono_left {N₁ N₂ M : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    diagonalRamsey N₁ M ≤ diagonalRamsey N₂ M := by
  rw [diagonalRamsey_def, diagonalRamsey_def]
  rcases M with _ | _ | M
  · rw [SimpleGraph.multicolorCliqueRamsey_eq_zero_of_exists_eq_zero ⟨⟨0, hN₁⟩, rfl⟩]
    exact Nat.zero_le _
  · rw [SimpleGraph.multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl)
        ⟨⟨0, hN₁⟩, rfl⟩,
      SimpleGraph.multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl)
        ⟨⟨0, lt_of_lt_of_le hN₁ hN⟩, rfl⟩]
  · rw [SimpleGraph.multicolorCliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey_iff]
    intro C
    let C' := C.compRight (Fin.castLE hN)
    obtain ⟨j, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp
      (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin N₂ ↦ M + 2)) C'
    have h01 : (0 : Fin (M + 2)) ≠ 1 := by simp
    obtain ⟨hne, hcol⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f 0) (f 1)).mp (f.toHom.map_adj h01)
    have hcol' : Fin.castLE hN (C.get (f 0) (f 1) hne) = j := hcol
    refine ⟨C.get (f 0) (f 1) hne, ?_⟩
    have hlg := C.labelGraph_compRight_of_injective (Fin.castLE_injective hN)
      (C.get (f 0) (f 1) hne)
    rw [← hlg, hcol']
    exact ⟨f⟩

/-- Exponential upper bound on the diagonal `N`-color Ramsey number: for `2 ≤ N` and `1 ≤ M`,
`diagonalRamsey N M ≤ 2 ^ (N * M ^ (N - 1))` (repaired `\label{thm:bound-ramsey-number}`). -/
theorem diagonalRamsey_le_two_pow {N M : ℕ} (hN : 2 ≤ N) (hM : 1 ≤ M) :
    diagonalRamsey N M ≤ 2 ^ (N * M ^ (N - 1)) := by
  rw [diagonalRamsey_def]
  by_cases hM1 : M = 1
  · subst hM1
    rw [SimpleGraph.multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl)
      ⟨⟨0, by omega⟩, rfl⟩]
    exact Nat.one_le_two_pow
  · have : Nontrivial (Fin N) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
    have h1 := SimpleGraph.multicolorCliqueRamsey_le_multinomial (k := fun _ : Fin N ↦ M)
      (fun _ ↦ hM)
    have h2 := multinomial_const_le_pow N (M - 1)
    have h3 : N ^ (N * (M - 1)) ≤ 2 ^ ((N - 1) * (N * (M - 1))) := by
      calc N ^ (N * (M - 1)) ≤ (2 ^ (N - 1)) ^ (N * (M - 1)) :=
            Nat.pow_le_pow_left (nat_le_two_pow_sub_one (by omega)) _
        _ = 2 ^ ((N - 1) * (N * (M - 1))) := (pow_mul 2 _ _).symm
    have h4 : (N - 1) * (N * (M - 1)) ≤ N * M ^ (N - 1) := by
      calc (N - 1) * (N * (M - 1)) = N * ((N - 1) * (M - 1)) := by ring
        _ ≤ N * M ^ (N - 1) := Nat.mul_le_mul_left N (mul_sub_one_le_pow (by omega) hM)
    exact (h1.trans h2).trans (h3.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h4))

/-! ### 2. Ramsey Subcode Extraction (`\label{lem:subcode-extraction}`) -/

/-- Quantitative Ramsey subcode extraction on a closed Euclidean ball `closedBall v R`: any finite
code `C ⊆ closedBall v R` of size at least `diagonalRamsey K_colors M`, with
`K_colors = max 2 ⌈2 R² / (n ε)⌉`, contains an `M`-element subcode `C'` whose pairwise squared
distances all lie within `n * ε` of a common value `n * d` with `0 ≤ d ≤ 4 * R ^ 2 / n`. -/
theorem subcode_extraction_closedBall {n M : ℕ} (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Fin n)} {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_fin : C.Finite) (hC_sub : C ⊆ closedBall v R)
    (hcard : diagonalRamsey (max 2 (Nat.ceil (2 * R ^ 2 / ((n : ℝ) * ε)))) M ≤ C.ncard) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 4 * R ^ 2 / (n : ℝ) ∧
      ∃ C' : Set (EuclideanSpace ℝ (Fin n)), C' ⊆ C ∧ C'.ncard = M ∧
        ∀ x ∈ C', ∀ y ∈ C', x ≠ y → |‖x - y‖ ^ 2 - (n : ℝ) * d| ≤ (n : ℝ) * ε := by
  classical
  set K : ℕ := max 2 (Nat.ceil (2 * R ^ 2 / ((n : ℝ) * ε)))
  set V : ℕ := SimpleGraph.multicolorCliqueRamsey (fun _ : Fin K ↦ M)
  have hK2 : 2 ≤ K := le_max_left 2 _
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set w : ℝ := 4 * R ^ 2 / (K : ℝ)
  have hw_pos : 0 < w := div_pos (by positivity) hKpos
  have hKw : (K : ℝ) * w = 4 * R ^ 2 := mul_div_cancel₀ _ hKpos.ne'
  have hw_half_le : w / 2 ≤ (n : ℝ) * ε := by
    have hK_ge : 2 * R ^ 2 / ((n : ℝ) * ε) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 _)
    have hmul : 2 * R ^ 2 ≤ (K : ℝ) * ((n : ℝ) * ε) := (div_le_iff₀ (mul_pos hn_pos hε)).1 hK_ge
    have hdiv : 2 * R ^ 2 / (K : ℝ) ≤ (n : ℝ) * ε := (div_le_iff₀ hKpos).2 (by linarith)
    rwa [show w / 2 = 2 * R ^ 2 / (K : ℝ) by dsimp [w]; ring]
  have hcard_finset : V ≤ hC_fin.toFinset.card := by
    rw [diagonalRamsey_def] at hcard
    rwa [← Set.ncard_eq_toFinset_card C hC_fin]
  have hcard_ty : Fintype.card (Fin V) ≤ Fintype.card hC_fin.toFinset := by
    simpa [Fintype.card_fin, Fintype.card_coe] using hcard_finset
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_ty
  let φ : Fin V → EuclideanSpace ℝ (Fin n) := fun i ↦ (emb i).1
  have hφ_inj : Function.Injective φ := fun i j hij ↦ emb.injective (Subtype.ext hij)
  have hφ_mem : ∀ i, φ i ∈ C := fun i ↦ (hC_fin.mem_toFinset).1 (emb i).2
  let col : SimpleGraph.TopEdgeLabeling (Fin V) (Fin K) :=
    SimpleGraph.EdgeLabeling.mk
      (fun i j _ ↦ ⟨min (K - 1) (Nat.floor (‖φ i - φ j‖ ^ 2 / w)), by omega⟩)
      (fun i j _ ↦ Fin.ext (by simp only [norm_sub_rev]))
  obtain ⟨c, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp
    (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey (fun _ : Fin K ↦ M)) col
  let d : ℝ := ((c.1 : ℝ) + 1 / 2) * w / (n : ℝ)
  have hd_le : d ≤ 4 * R ^ 2 / (n : ℝ) := by
    have hc_le : (c.1 : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast c.2
    have hmul : ((c.1 : ℝ) + 1 / 2) * w ≤ (K : ℝ) * w :=
      mul_le_mul_of_nonneg_right (by linarith) hw_pos.le
    rw [hKw] at hmul
    exact div_le_div_of_nonneg_right hmul hn_pos.le
  let g : Fin M → EuclideanSpace ℝ (Fin n) := fun a ↦ φ (f a)
  have hg_inj : Function.Injective g := hφ_inj.comp f.injective
  refine ⟨d, by positivity, hd_le, Set.range g, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact hφ_mem (f a)
  · rw [← Set.image_univ, Set.ncard_image_of_injective _ hg_inj, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    have hab : a ≠ b := fun h ↦ hne (congrArg g h)
    obtain ⟨hfab, hget⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f a) (f b)).mp (f.toHom.map_adj hab)
    dsimp only [col] at hget
    rw [SimpleGraph.EdgeLabeling.get_mk] at hget
    have hc_eq : min (K - 1) (Nat.floor (‖g a - g b‖ ^ 2 / w)) = c.1 := congrArg Fin.val hget
    have hdist_le : ‖g a - g b‖ ≤ 2 * R := by
      have hga : dist (g a) v ≤ R := mem_closedBall.1 (hC_sub (hφ_mem (f a)))
      have hgb : dist (g b) v ≤ R := mem_closedBall.1 (hC_sub (hφ_mem (f b)))
      calc ‖g a - g b‖ = dist (g a) (g b) := (dist_eq_norm _ _).symm
        _ ≤ dist (g a) v + dist v (g b) := dist_triangle _ _ _
        _ = dist (g a) v + dist (g b) v := by rw [dist_comm v (g b)]
        _ ≤ R + R := add_le_add hga hgb
        _ = 2 * R := by ring
    have hsq_le : ‖g a - g b‖ ^ 2 ≤ (K : ℝ) * w := by
      rw [hKw]
      have hsq : ‖g a - g b‖ ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdist_le 2
      linarith
    have hbuck := bucket_abs_sub_le hK2 hw_pos (sq_nonneg _) hsq_le
    dsimp only at hbuck
    rw [hc_eq, ← mul_div_cancel₀ (((c.1 : ℝ) + 1 / 2) * w) hn_pos.ne'] at hbuck
    exact hbuck.trans hw_half_le

/-- Ball-code specialization of Ramsey subcode extraction (`\label{lem:subcode-extraction}`): any
finite code `C ⊆ Bⁿ(√(n * P))` of size at least `diagonalRamsey (max 2 ⌈2 P / ε⌉) M` contains an
`M`-element nearly equidistant subcode `C'` with common normalized squared distance `d ∈ [0, 4 P]`.
-/
theorem subcode_extraction {n M : ℕ} (hn : 1 ≤ n)
    {P ε : ℝ} (hP : 0 < P) (hε : 0 < ε)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_fin : C.Finite)
    (hC_sub : C ⊆ closedBall 0 (Real.sqrt ((n : ℝ) * P)))
    (hcard : diagonalRamsey (max 2 (Nat.ceil (2 * P / ε))) M ≤ C.ncard) :
    ∃ d : ℝ, 0 ≤ d ∧ d ≤ 4 * P ∧
      ∃ C' : Set (EuclideanSpace ℝ (Fin n)), C' ⊆ C ∧ C'.ncard = M ∧
        ∀ x ∈ C', ∀ y ∈ C', x ≠ y → |‖x - y‖ ^ 2 - (n : ℝ) * d| ≤ (n : ℝ) * ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hR_pos : 0 < Real.sqrt ((n : ℝ) * P) := Real.sqrt_pos.2 (mul_pos hn_pos hP)
  have hR_sq : (Real.sqrt ((n : ℝ) * P)) ^ 2 = (n : ℝ) * P :=
    Real.sq_sqrt (mul_nonneg hn_pos.le hP.le)
  have hratio : 2 * (Real.sqrt ((n : ℝ) * P)) ^ 2 / ((n : ℝ) * ε) = 2 * P / ε := by
    rw [hR_sq]; field_simp [hn_pos.ne']
  have h4P : 4 * (Real.sqrt ((n : ℝ) * P)) ^ 2 / (n : ℝ) = 4 * P := by
    rw [hR_sq]; field_simp [hn_pos.ne']
  rw [← hratio] at hcard
  obtain ⟨d, hd0, hd_le, C', hsub, hnc, heq⟩ :=
    subcode_extraction_closedBall hn hR_pos hε hC_fin hC_sub hcard
  rw [h4P] at hd_le
  exact ⟨d, hd0, hd_le, C', hsub, hnc, heq⟩

/-! ### 3. Ball Caps, Spherical Caps, and Enclosing-Ball Inclusion -/

/-- The cap of angular radius `α` in direction `u` on the Euclidean ball `Bⁿ(√(n * P))`:
`{x ∈ closedBall 0 √(n * P) | √(n * P) * cos α ≤ ⟪x, u⟫}` (`\label{eqn:cap-assump}`). -/
noncomputable def ballCap (n : ℕ) (P α : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ closedBall 0 (Real.sqrt ((n : ℝ) * P)) | Real.sqrt ((n : ℝ) * P) * Real.cos α ≤ ⟪x, u⟫}

theorem ballCap_def (n : ℕ) (P α : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ballCap n P α u =
      {x ∈ closedBall 0 (Real.sqrt ((n : ℝ) * P)) |
        Real.sqrt ((n : ℝ) * P) * Real.cos α ≤ ⟪x, u⟫} := by
  rfl

@[simp]
theorem mem_ballCap {n : ℕ} {P α : ℝ} {u x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ballCap n P α u ↔
      x ∈ closedBall 0 (Real.sqrt ((n : ℝ) * P)) ∧
        Real.sqrt ((n : ℝ) * P) * Real.cos α ≤ ⟪x, u⟫ := by
  rfl

/-- The cap of angular radius `α` in direction `u` on the Euclidean sphere `S^{n-1}(√(n * P))`:
`{x ∈ sphere 0 √(n * P) | √(n * P) * cos α ≤ ⟪x, u⟫}`. -/
noncomputable def sphericalCap (n : ℕ) (P α : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ sphere 0 (Real.sqrt ((n : ℝ) * P)) | Real.sqrt ((n : ℝ) * P) * Real.cos α ≤ ⟪x, u⟫}

theorem sphericalCap_def (n : ℕ) (P α : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    sphericalCap n P α u =
      {x ∈ sphere 0 (Real.sqrt ((n : ℝ) * P)) |
        Real.sqrt ((n : ℝ) * P) * Real.cos α ≤ ⟪x, u⟫} := by
  rfl

@[simp]
theorem mem_sphericalCap {n : ℕ} {P α : ℝ} {u x : EuclideanSpace ℝ (Fin n)} :
    x ∈ sphericalCap n P α u ↔
      x ∈ sphere 0 (Real.sqrt ((n : ℝ) * P)) ∧
        Real.sqrt ((n : ℝ) * P) * Real.cos α ≤ ⟪x, u⟫ := by
  rfl

/-- Every spherical cap of radius `√(n * P)` is contained in the corresponding ball cap. -/
theorem sphericalCap_subset_ballCap (n : ℕ) (P α : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    sphericalCap n P α u ⊆ ballCap n P α u :=
  fun _ hx ↦ ⟨sphere_subset_closedBall hx.1, hx.2⟩

/-- For `1 ≤ n` and `0 < P`, the spherical cap `sphericalCap n P α u` on `sphere 0 √(n * P)` is
the radial dilation by `√(n * P)` of the canonical unit-sphere cap
`Metric.closedSphericalCap u (Real.cos α)`. -/
theorem sphericalCap_eq_smul_closedSphericalCap {n : ℕ} (hn : 1 ≤ n) {P : ℝ} (hP : 0 < P)
    (α : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    sphericalCap n P α u =
      Real.sqrt ((n : ℝ) * P) •
        (Subtype.val '' Metric.closedSphericalCap u (Real.cos α)) := by
  set r : ℝ := Real.sqrt ((n : ℝ) * P)
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos (Nat.cast_pos.2 hn) hP)
  ext x
  simp only [mem_sphericalCap, mem_sphere_zero_iff_norm, Set.mem_smul_set, Set.mem_image,
    Metric.mem_closedSphericalCap]
  constructor
  · rintro ⟨hxnorm, hxinner⟩
    have hz_mem : r⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr),
        hxnorm, inv_mul_cancel₀ hr.ne']
    refine ⟨r⁻¹ • x, ⟨⟨r⁻¹ • x, hz_mem⟩, ?_, rfl⟩, ?_⟩
    · rw [real_inner_smul_left]
      exact (le_inv_mul_iff₀ hr).2 hxinner
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  · rintro ⟨_, ⟨z, hzcap, rfl⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.1 z.2, mul_one]
    · rw [real_inner_smul_left]
      exact mul_le_mul_of_nonneg_left hzcap hr.le

/-- For `0 ≤ P`, `0 < α ≤ π / 2`, and a unit vector `u`, the ball cap `ballCap n P α u` is
contained in the closed ball centered at `(√(n * P) * cos α) • u` of radius
`√(n * P) * sin α`. -/
theorem ballCap_subset_closedBall {n : ℕ} {P α : ℝ} (hP : 0 ≤ P) (hα0 : 0 < α)
    (hαpi : α ≤ Real.pi / 2) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) :
    ballCap n P α u ⊆
      closedBall ((Real.sqrt ((n : ℝ) * P) * Real.cos α) • u)
        (Real.sqrt ((n : ℝ) * P) * Real.sin α) := by
  set r : ℝ := Real.sqrt ((n : ℝ) * P)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = (n : ℝ) * P := Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg n) hP)
  have hcos : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hαpi⟩
  have hsin : 0 ≤ Real.sin α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hα0.le (by linarith [Real.pi_pos])
  intro x hx
  rw [mem_ballCap, mem_closedBall_zero_iff] at hx
  rw [mem_closedBall, dist_eq_norm]
  have hx_sq : ‖x‖ ^ 2 ≤ (n : ℝ) * P := hr_sq ▸ pow_le_pow_left₀ (norm_nonneg _) hx.1 2
  have hinner : r ^ 2 * (Real.cos α) ^ 2 ≤ r * Real.cos α * ⟪x, u⟫ := by
    have hmul := mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hr0 hcos)
    linarith
  have hnorm_sq : ‖x - (r * Real.cos α) • u‖ ^ 2 ≤ (r * Real.sin α) ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    nlinarith [hr_sq, hx_sq, hinner, Real.sin_sq_add_cos_sq α]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr0 hsin)).1 hnorm_sq

/-! ### 4. Equidistant Radius Pinching and Double-Counting Bound -/

/-- Exact identity relating the squared distance of any tuple entry `x i` from the centroid to the
average squared distance from `x i` to all entries and `avgRadSq x`. -/
theorem norm_sub_centroid_sq_eq {n L : ℕ} (hL : 1 ≤ L)
    (x : Fin L → EuclideanSpace ℝ (Fin n)) (i : Fin L) :
    ‖x i - centroid x‖ ^ 2 = ((L : ℝ)⁻¹) * (∑ j : Fin L, ‖x i - x j‖ ^ 2) - avgRadSq x := by
  have h := mean_norm_sub_sq_eq_avgRadSq_add hL x (x i)
  have hsum : ∑ j : Fin L, ‖x j - x i‖ ^ 2 = ∑ j : Fin L, ‖x i - x j‖ ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
  rw [hsum, norm_sub_rev (centroid x) (x i)] at h
  linarith

/-- Lower pinching of `avgRadSq x` for a nearly equidistant `L`-tuple (`2 ≤ L`). -/
theorem le_avgRadSq_of_near_equidistant {n L : ℕ} (hL : 2 ≤ L) {d ε : ℝ}
    {x : Fin L → EuclideanSpace ℝ (Fin n)}
    (h : ∀ i j : Fin L, i ≠ j → |‖x i - x j‖ ^ 2 - (n : ℝ) * d| ≤ (n : ℝ) * ε) :
    ((L : ℝ) - 1) / (2 * (L : ℝ)) * (n : ℝ) * (d - ε) ≤ avgRadSq x := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  rw [avgRadSq_eq_pairwise_dist_sq (by omega : 1 ≤ L) x]
  have hsum :
      ((L : ℝ) * ((L : ℝ) - 1)) * ((n : ℝ) * (d - ε)) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1 - x p.2‖ ^ 2 := by
    calc ((L : ℝ) * ((L : ℝ) - 1)) * ((n : ℝ) * (d - ε))
        = ∑ _p ∈ (Finset.univ : Finset (Fin L)).offDiag, ((n : ℝ) * (d - ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul, offDiag_univ_card_cast L]
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin L)).offDiag, ‖x p.1 - x p.2‖ ^ 2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have habs := (abs_sub_le_iff.1 (h p.1 p.2 (Finset.mem_offDiag.1 hp).2.2)).2
          linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 * (L : ℝ) ^ 2))
  have hEq :
      (1 / (2 * (L : ℝ) ^ 2)) * (((L : ℝ) * ((L : ℝ) - 1)) * ((n : ℝ) * (d - ε))) =
        ((L : ℝ) - 1) / (2 * (L : ℝ)) * (n : ℝ) * (d - ε) := by
    field_simp [hLpos.ne']
  rwa [hEq] at hmul

/-- Upper pinching of `chebRadSq x` for a nearly equidistant `L`-tuple (`2 ≤ L`). -/
theorem chebRadSq_le_of_near_equidistant {n L : ℕ} (hL : 2 ≤ L) {d ε : ℝ}
    {x : Fin L → EuclideanSpace ℝ (Fin n)}
    (h : ∀ i j : Fin L, i ≠ j → |‖x i - x j‖ ^ 2 - (n : ℝ) * d| ≤ (n : ℝ) * ε) :
    chebRadSq x ≤ ((L : ℝ) - 1) / (2 * (L : ℝ)) * (n : ℝ) * (d + 3 * ε) := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have havg := le_avgRadSq_of_near_equidistant hL h
  refine chebRadSq_le_of_forall_norm_sub_sq_le (by omega : 1 ≤ L) (y := centroid x) fun i ↦ ?_
  rw [norm_sub_centroid_sq_eq (by omega : 1 ≤ L) x i]
  have hsum : ∑ j : Fin L, ‖x i - x j‖ ^ 2 ≤ ((L : ℝ) - 1) * ((n : ℝ) * (d + ε)) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ‖x i - x j‖ ^ 2) (Finset.mem_univ i),
      sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
    calc ∑ j ∈ (Finset.univ : Finset (Fin L)).erase i, ‖x i - x j‖ ^ 2
        ≤ ∑ _j ∈ (Finset.univ : Finset (Fin L)).erase i, ((n : ℝ) * (d + ε)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have habs := (abs_sub_le_iff.1 (h i j (Finset.ne_of_mem_erase hj).symm)).1
          linarith
      _ = ((L : ℝ) - 1) * ((n : ℝ) * (d + ε)) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  have hfirst := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hLpos.le)
  have hcomb :
      ((L : ℝ)⁻¹) * (((L : ℝ) - 1) * ((n : ℝ) * (d + ε))) -
        ((L : ℝ) - 1) / (2 * (L : ℝ)) * (n : ℝ) * (d - ε) =
      ((L : ℝ) - 1) / (2 * (L : ℝ)) * (n : ℝ) * (d + 3 * ε) := by
    field_simp [hLpos.ne']; ring
  linarith

/-- Double-counting upper bound on the mean pairwise squared distance of `M ≥ 2` points inside a
closed Euclidean ball `closedBall v R` (`\label{eqn:ub-doublecount}`). -/
theorem mean_pairwise_dist_sq_le_of_mem_closedBall {n M : ℕ} (hM : 2 ≤ M)
    {v : EuclideanSpace ℝ (Fin n)} {R : ℝ} {x : Fin M → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i : Fin M, x i ∈ closedBall v R) :
    (1 / ((M : ℝ) * ((M : ℝ) - 1))) *
        ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag, ‖x p.1 - x p.2‖ ^ 2 ≤
      2 * (M : ℝ) / ((M : ℝ) - 1) * R ^ 2 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  let x' : Fin M → EuclideanSpace ℝ (Fin n) := fun i ↦ x i - v
  have hdiff :
      ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag, ‖x p.1 - x p.2‖ ^ 2 =
        ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag, ‖x' p.1 - x' p.2‖ ^ 2 :=
    Finset.sum_congr rfl fun p _ ↦ by dsimp [x']; rw [sub_sub_sub_cancel_right]
  have hsum_x' : ∑ i : Fin M, ‖x' i‖ ^ 2 ≤ (M : ℝ) * R ^ 2 := by
    calc ∑ i : Fin M, ‖x' i‖ ^ 2
        ≤ ∑ _i : Fin M, R ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hi : ‖x' i‖ ≤ R := by simpa [x', mem_closedBall, dist_eq_norm] using hx i
          exact pow_le_pow_left₀ (norm_nonneg _) hi 2
      _ = (M : ℝ) * R ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have havg_le : avgRadSq x' ≤ R ^ 2 := by
    rw [avgRadSq_eq_mean_norm_sq_sub_norm_centroid_sq (by omega : 1 ≤ M) x']
    have hmean := mul_le_mul_of_nonneg_left hsum_x' (inv_nonneg.2 hMpos.le)
    rw [inv_mul_cancel_left₀ hMpos.ne'] at hmean
    linarith [sq_nonneg ‖centroid x'‖]
  rw [avgRadSq_eq_pairwise_dist_sq (by omega : 1 ≤ M) x'] at havg_le
  have hsum_le :
      ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag, ‖x p.1 - x p.2‖ ^ 2 ≤
        2 * (M : ℝ) ^ 2 * R ^ 2 := by
    rw [hdiff]
    have hm := mul_le_mul_of_nonneg_left havg_le (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) ^ 2)
    have hcancel :
        2 * (M : ℝ) ^ 2 *
          ((1 / (2 * (M : ℝ) ^ 2)) *
            ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag, ‖x' p.1 - x' p.2‖ ^ 2) =
        ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag, ‖x' p.1 - x' p.2‖ ^ 2 := by
      field_simp [hMpos.ne']
    rwa [hcancel] at hm
  have hmul := mul_le_mul_of_nonneg_left hsum_le
    (by positivity : (0 : ℝ) ≤ 1 / ((M : ℝ) * ((M : ℝ) - 1)))
  have hEq :
      (1 / ((M : ℝ) * ((M : ℝ) - 1))) * (2 * (M : ℝ) ^ 2 * R ^ 2) =
        2 * (M : ℝ) / ((M : ℝ) - 1) * R ^ 2 := by
    field_simp [hMpos.ne', hM1.ne']
  rwa [hEq] at hmul

/-! ### 5. Plotkin-Type Bound (`\label{thm:plotkin}`) and Capacity Vanishing -/

/-- Explicit dimension-free cardinality bound `F(t)` for `(P, N, L - 1)`-list-decodable codes on a
spherical cap in `\label{thm:plotkin}`. -/
noncomputable def plotkinCapBound (L : ℕ) (t : ℝ) : ℕ :=
  diagonalRamsey (max 2 (Nat.ceil (16 * t))) (max L (Nat.ceil (2 * t) + 2))

theorem plotkinCapBound_def (L : ℕ) (t : ℝ) :
    plotkinCapBound L t =
      diagonalRamsey (max 2 (Nat.ceil (16 * t))) (max L (Nat.ceil (2 * t) + 2)) := by
  rfl

/-- For fixed `L`, `plotkinCapBound L` is monotone on `ℝ`. -/
theorem plotkinCapBound_mono (L : ℕ) : Monotone (plotkinCapBound L) := by
  intro t₁ t₂ ht
  rw [plotkinCapBound_def, plotkinCapBound_def]
  have h1 : max 2 (Nat.ceil (16 * t₁)) ≤ max 2 (Nat.ceil (16 * t₂)) :=
    max_le_max_left 2 (Nat.ceil_mono (by linarith))
  have h2 : max L (Nat.ceil (2 * t₁) + 2) ≤ max L (Nat.ceil (2 * t₂) + 2) :=
    max_le_max_left L (Nat.add_le_add_right (Nat.ceil_mono (by linarith)) 2)
  exact (diagonalRamsey_mono_left (le_trans (by decide : 1 ≤ 2) (le_max_left 2 _)) h1).trans
    (diagonalRamsey_mono_right h2)

end

private lemma noise_lt_of_near_equidistant_subcode {n L M : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L)
    (hLM : L ≤ M) {P N R d ε : ℝ} (hN : 0 ≤ N) {v : EuclideanSpace ℝ (Fin n)}
    {C C' : Set (EuclideanSpace ℝ (Fin n))} (hC : IsBoundedMultiplePacking n P N L C)
    (hC'_fin : C'.Finite) (hC'_sub : C' ⊆ C) (hC'_ball : C' ⊆ closedBall v R)
    (hC'_card : C'.ncard = M)
    (hC'_eq : ∀ x ∈ C', ∀ y ∈ C', x ≠ y → |‖x - y‖ ^ 2 - (n : ℝ) * d| ≤ (n : ℝ) * ε) :
    N < ((L : ℝ) - 1) / (2 * (L : ℝ)) *
      (2 * (M : ℝ) / ((M : ℝ) - 1) * (R ^ 2 / (n : ℝ)) + 4 * ε) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hM2 : 2 ≤ M := le_trans hL hLM
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    linarith
  have htoFinset_card : hC'_fin.toFinset.card = M := by
    rw [← Set.ncard_eq_toFinset_card C' hC'_fin, hC'_card]
  let e : Fin M ≃ hC'_fin.toFinset :=
    (Fintype.equivFinOfCardEq (by simp [htoFinset_card])).symm
  let z : Fin M → EuclideanSpace ℝ (Fin n) := fun i ↦ (e i).1
  have hz_inj : Function.Injective z := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hz_mem : ∀ i, z i ∈ C' := fun i ↦ (hC'_fin.mem_toFinset).1 (e i).2
  have hdc := mean_pairwise_dist_sq_le_of_mem_closedBall hM2 (x := z) (fun i ↦ hC'_ball (hz_mem i))
  have hsum_lo :
      ((M : ℝ) * ((M : ℝ) - 1)) * ((n : ℝ) * (d - ε)) ≤
        ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag, ‖z p.1 - z p.2‖ ^ 2 := by
    calc ((M : ℝ) * ((M : ℝ) - 1)) * ((n : ℝ) * (d - ε))
        = ∑ _p ∈ (Finset.univ : Finset (Fin M)).offDiag, ((n : ℝ) * (d - ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul, offDiag_univ_card_cast M]
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin M)).offDiag, ‖z p.1 - z p.2‖ ^ 2 := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hne := (Finset.mem_offDiag.1 hp).2.2
          have habs := (abs_sub_le_iff.1 (hC'_eq _ (hz_mem p.1) _ (hz_mem p.2) (hz_inj.ne hne))).2
          linarith
  have hd_sub_le : (n : ℝ) * (d - ε) ≤ 2 * (M : ℝ) / ((M : ℝ) - 1) * R ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum_lo
      (by positivity : (0 : ℝ) ≤ 1 / ((M : ℝ) * ((M : ℝ) - 1)))
    have hcancel :
        (1 / ((M : ℝ) * ((M : ℝ) - 1))) * (((M : ℝ) * ((M : ℝ) - 1)) * ((n : ℝ) * (d - ε))) =
          (n : ℝ) * (d - ε) := by
      field_simp [hMpos.ne', hM1_pos.ne']
    rw [hcancel] at hmul
    exact hmul.trans hdc
  have hd_le : d - ε ≤ 2 * (M : ℝ) / ((M : ℝ) - 1) * (R ^ 2 / (n : ℝ)) := by
    have hrew : 2 * (M : ℝ) / ((M : ℝ) - 1) * R ^ 2 =
        (n : ℝ) * (2 * (M : ℝ) / ((M : ℝ) - 1) * (R ^ 2 / (n : ℝ))) := by
      field_simp [hn_pos.ne']
    rw [hrew] at hd_sub_le
    exact le_of_mul_le_mul_left hd_sub_le hn_pos
  let x : Fin L → EuclideanSpace ℝ (Fin n) := fun i ↦ z (Fin.castLE hLM i)
  have hx_inj : Function.Injective x := hz_inj.comp (Fin.castLE_injective hLM)
  have hcheb_gt : (n : ℝ) * N < chebRadSq x :=
    (isUnboundedMultiplePacking_iff_forall_chebRadSq_gt (by omega : 1 ≤ L) hN).1
      (isBoundedMultiplePacking_iff.1 hC).2 x hx_inj (fun i ↦ hC'_sub (hz_mem _))
  have hcheb_le : chebRadSq x ≤ ((L : ℝ) - 1) / (2 * (L : ℝ)) * (n : ℝ) * (d + 3 * ε) :=
    chebRadSq_le_of_near_equidistant hL fun i j hij ↦
      hC'_eq _ (hz_mem _) _ (hz_mem _) (hx_inj.ne hij)
  have hN_lt : N < ((L : ℝ) - 1) / (2 * (L : ℝ)) * (d + 3 * ε) := by
    have hcomb := lt_of_lt_of_le hcheb_gt hcheb_le
    rw [show ((L : ℝ) - 1) / (2 * (L : ℝ)) * (n : ℝ) * (d + 3 * ε) =
        (n : ℝ) * (((L : ℝ) - 1) / (2 * (L : ℝ)) * (d + 3 * ε)) by ring] at hcomb
    exact lt_of_mul_lt_mul_left hcomb hn_pos.le
  have hfac_nonneg : 0 ≤ ((L : ℝ) - 1) / (2 * (L : ℝ)) := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have : (0 : ℝ) < (L : ℝ) - 1 := by linarith
    positivity
  exact lt_of_lt_of_le hN_lt (mul_le_mul_of_nonneg_left (by linarith) hfac_nonneg)

public section

/-- Plotkin-type upper bound on a ball cap (repaired `\label{thm:plotkin}`): for `1 ≤ n`, `2 ≤ L`,
`0 < P`, `0 < N`, `0 < α ≤ π / 2`, `0 < ρ`, and a unit direction `u`, if
`((L - 1) / L) * (sin α) ^ 2 * (1 + ρ) ≤ N / P`, then every bounded `(P, N, L - 1)`-multiple
packing `C ⊆ ballCap n P α u` is finite of cardinality at most `plotkinCapBound L (ρ⁻¹ + 1)`. -/
theorem plotkin_bound_ballCap {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L)
    {P N α ρ : ℝ} (hP : 0 < P) (hN : 0 < N) (hα0 : 0 < α) (hαpi : α ≤ Real.pi / 2)
    (hρ : 0 < ρ) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hNP : ((L : ℝ) - 1) / (L : ℝ) * (Real.sin α) ^ 2 * (1 + ρ) ≤ N / P)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_cap : C ⊆ ballCap n P α u)
    (hC : IsBoundedMultiplePacking n P N L C) :
    C.Finite ∧ C.ncard ≤ plotkinCapBound L (ρ⁻¹ + 1) := by
  have hfin : C.Finite := hC.finite hn hN
  refine ⟨hfin, ?_⟩
  by_contra hgt
  push Not at hgt
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  set r : ℝ := Real.sqrt ((n : ℝ) * P)
  set v : EuclideanSpace ℝ (Fin n) := (r * Real.cos α) • u
  set R : ℝ := r * Real.sin α
  have hR_pos : 0 < R := mul_pos (Real.sqrt_pos.2 (mul_pos hn_pos hP)) hsin_pos
  have hR_sq : R ^ 2 = (n : ℝ) * P * (Real.sin α) ^ 2 := by
    dsimp [R, r]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hP.le)]
  have hR_sq_div : R ^ 2 / (n : ℝ) = P * (Real.sin α) ^ 2 := by
    rw [hR_sq]; field_simp [hn_pos.ne']
  have hC_ball : C ⊆ closedBall v R :=
    hC_cap.trans (ballCap_subset_closedBall hP.le hα0 hαpi hu)
  set t : ℝ := ρ⁻¹ + 1
  have ht_pos : 0 < t := by positivity
  have hinv_t_lt : t⁻¹ < ρ := by
    rw [inv_lt_iff_one_lt_mul₀ ht_pos]
    have : ρ * t = 1 + ρ := by dsimp [t]; field_simp [hρ.ne']
    linarith
  set ε : ℝ := P * (Real.sin α) ^ 2 / (8 * t)
  have hε_pos : 0 < ε := by positivity
  set M : ℕ := max L (Nat.ceil (2 * t) + 2)
  have hLM : L ≤ M := le_max_left L _
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans hL hLM
    linarith
  have h2t_le_M1 : 2 * t ≤ (M : ℝ) - 1 := by
    have hceil : 2 * t ≤ (Nat.ceil (2 * t) : ℝ) := Nat.le_ceil (2 * t)
    have hMge : (Nat.ceil (2 * t) : ℝ) + 2 ≤ (M : ℝ) := by
      exact_mod_cast le_max_right L (Nat.ceil (2 * t) + 2)
    linarith
  have hratio : 2 * R ^ 2 / ((n : ℝ) * ε) = 16 * t := by
    rw [hR_sq]; dsimp [ε]; field_simp [hn_pos.ne', hP.ne', hsin_pos.ne', ht_pos.ne']; ring
  have hcard :
      diagonalRamsey (max 2 (Nat.ceil (2 * R ^ 2 / ((n : ℝ) * ε)))) M ≤ C.ncard := by
    rw [hratio]
    exact le_of_lt (by simpa [plotkinCapBound_def, t, M] using hgt)
  obtain ⟨d, _, _, C', hC'_sub, hC'_card, hC'_eq⟩ :=
    subcode_extraction_closedBall hn hR_pos hε_pos hfin hC_ball hcard
  have hN_lt := noise_lt_of_near_equidistant_subcode hn hL hLM hN.le hC
    (hfin.subset hC'_sub) hC'_sub (hC'_sub.trans hC_ball) hC'_card hC'_eq
  rw [hR_sq_div] at hN_lt
  have hM_ratio : (M : ℝ) / ((M : ℝ) - 1) ≤ 1 + 1 / (2 * t) := by
    have h1 : (M : ℝ) / ((M : ℝ) - 1) = 1 + 1 / ((M : ℝ) - 1) := by
      field_simp [hM1_pos.ne']; ring
    have h2 : 1 / ((M : ℝ) - 1) ≤ 1 / (2 * t) :=
      one_div_le_one_div_of_le (by positivity) h2t_le_M1
    linarith
  have hinner_le :
      2 * (M : ℝ) / ((M : ℝ) - 1) * (P * (Real.sin α) ^ 2) + 4 * ε ≤
        2 * (P * (Real.sin α) ^ 2) * (1 + 3 / (4 * t)) := by
    have hPsin_nonneg : 0 ≤ 2 * (P * (Real.sin α) ^ 2) := by positivity
    have hmulM := mul_le_mul_of_nonneg_right hM_ratio hPsin_nonneg
    have hε_eq : 4 * ε = P * (Real.sin α) ^ 2 / (2 * t) := by
      dsimp [ε]; field_simp [ht_pos.ne']; ring
    have hLHS : (M : ℝ) / ((M : ℝ) - 1) * (2 * (P * (Real.sin α) ^ 2)) =
        2 * (M : ℝ) / ((M : ℝ) - 1) * (P * (Real.sin α) ^ 2) := by ring
    have hRHS : (1 + 1 / (2 * t)) * (2 * (P * (Real.sin α) ^ 2)) +
        P * (Real.sin α) ^ 2 / (2 * t) =
        2 * (P * (Real.sin α) ^ 2) * (1 + 3 / (4 * t)) := by
      field_simp [ht_pos.ne']; ring
    linarith
  have houter_le :
      ((L : ℝ) - 1) / (2 * (L : ℝ)) *
          (2 * (M : ℝ) / ((M : ℝ) - 1) * (P * (Real.sin α) ^ 2) + 4 * ε) ≤
        ((L : ℝ) - 1) / (L : ℝ) * (P * (Real.sin α) ^ 2) * (1 + 3 / (4 * t)) := by
    have hfac_nn : 0 ≤ ((L : ℝ) - 1) / (2 * (L : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hinner_le hfac_nn
    have hsimp :
        ((L : ℝ) - 1) / (2 * (L : ℝ)) * (2 * (P * (Real.sin α) ^ 2) * (1 + 3 / (4 * t))) =
          ((L : ℝ) - 1) / (L : ℝ) * (P * (Real.sin α) ^ 2) * (1 + 3 / (4 * t)) := by
      field_simp [hLpos.ne']
    linarith
  have h34_lt : 3 / (4 * t) < ρ := by
    have h1 : 3 / (4 * t) < t⁻¹ := by
      rw [inv_eq_one_div, div_lt_div_iff₀ (by positivity) ht_pos]
      linarith
    exact h1.trans hinv_t_lt
  have hstrict :
      ((L : ℝ) - 1) / (L : ℝ) * (P * (Real.sin α) ^ 2) * (1 + 3 / (4 * t)) <
        ((L : ℝ) - 1) / (L : ℝ) * (P * (Real.sin α) ^ 2) * (1 + ρ) :=
    mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have hN_ge : ((L : ℝ) - 1) / (L : ℝ) * (P * (Real.sin α) ^ 2) * (1 + ρ) ≤ N := by
    have hmul := (le_div_iff₀ hP).1 hNP
    linarith
  linarith

/-- Spherical-cap specialization of the Plotkin-type upper bound (repaired `\label{thm:plotkin}`).
-/
theorem plotkin_bound_sphericalCap {n L : ℕ} (hn : 1 ≤ n) (hL : 2 ≤ L)
    {P N α ρ : ℝ} (hP : 0 < P) (hN : 0 < N) (hα0 : 0 < α) (hαpi : α ≤ Real.pi / 2)
    (hρ : 0 < ρ) {u : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1)
    (hNP : ((L : ℝ) - 1) / (L : ℝ) * (Real.sin α) ^ 2 * (1 + ρ) ≤ N / P)
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_cap : C ⊆ sphericalCap n P α u)
    (hC : IsBoundedMultiplePacking n P N L C) :
    C.Finite ∧ C.ncard ≤ plotkinCapBound L (ρ⁻¹ + 1) :=
  plotkin_bound_ballCap hn hL hP hN hα0 hαpi hρ hu hNP
    (hC_cap.trans (sphericalCap_subset_ballCap n P α u)) hC

/-- Vanishing of bounded list-decoding capacity and average-radius capacity above the Plotkin
threshold: for `2 ≤ L`, `0 < P`, `0 < N`, and `((L - 1) / L) * P < N`, both
`boundedCapacity P N L` and `boundedAvgRadCapacity P N L` equal `0`. -/
theorem plotkin_boundedCapacity_eq_zero {L : ℕ} (hL : 2 ≤ L) {P N : ℝ} (hP : 0 < P) (hN : 0 < N)
    (hNP : ((L : ℝ) - 1) / (L : ℝ) * P < N) :
    boundedCapacity P N L = 0 ∧ boundedAvgRadCapacity P N L = 0 := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  have hL1_pos : (0 : ℝ) < (L : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hcoef_pos : 0 < ((L : ℝ) - 1) / (L : ℝ) := div_pos hL1_pos hLpos
  set ρ : ℝ := (N / P) / (((L : ℝ) - 1) / (L : ℝ)) - 1
  have hρ : 0 < ρ :=
    sub_pos.2 ((one_lt_div hcoef_pos).2 ((lt_div_iff₀ hP).2 hNP))
  have hNP' : ((L : ℝ) - 1) / (L : ℝ) * (Real.sin (Real.pi / 2)) ^ 2 * (1 + ρ) ≤ N / P := by
    rw [Real.sin_pi_div_two, one_pow, mul_one]
    have hEq : ((L : ℝ) - 1) / (L : ℝ) * (1 + ρ) = N / P := by
      dsimp [ρ]; field_simp [hcoef_pos.ne']; ring
    exact hEq.le
  set B : ℕ := 2 * plotkinCapBound L (ρ⁻¹ + 1)
  have hball_bound : ∀ {n : ℕ}, 1 ≤ n → ∀ C : Set (EuclideanSpace ℝ (Fin n)),
      IsBoundedMultiplePacking n P N L C → C.Finite ∧ C.ncard ≤ B := by
    intro n hn C hC
    let u : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have hu : ‖u‖ = 1 := by simp [u]
    have hnegu : ‖-u‖ = 1 := by rw [norm_neg, hu]
    let C₁ : Set (EuclideanSpace ℝ (Fin n)) := C ∩ ballCap n P (Real.pi / 2) u
    let C₂ : Set (EuclideanSpace ℝ (Fin n)) := C ∩ ballCap n P (Real.pi / 2) (-u)
    have hsub : C ⊆ C₁ ∪ C₂ := by
      intro x hx
      have hxB := (isBoundedMultiplePacking_iff.1 hC).1 hx
      rcases le_total 0 ⟪x, u⟫ with h0 | h0
      · exact Or.inl ⟨hx, hxB, by simp [Real.cos_pi_div_two, h0]⟩
      · exact Or.inr ⟨hx, hxB, by simp [Real.cos_pi_div_two, inner_neg_right, h0]⟩
    have h1 := plotkin_bound_ballCap hn hL hP hN (half_pos Real.pi_pos) le_rfl hρ hu hNP'
      Set.inter_subset_right (hC.subset Set.inter_subset_left)
    have h2 := plotkin_bound_ballCap hn hL hP hN (half_pos Real.pi_pos) le_rfl hρ hnegu hNP'
      Set.inter_subset_right (hC.subset Set.inter_subset_left)
    refine ⟨(h1.1.union h2.1).subset hsub, ?_⟩
    calc C.ncard ≤ (C₁ ∪ C₂).ncard := Set.ncard_le_ncard hsub (h1.1.union h2.1)
      _ ≤ C₁.ncard + C₂.ncard := Set.ncard_union_le C₁ C₂
      _ ≤ plotkinCapBound L (ρ⁻¹ + 1) + plotkinCapBound L (ρ⁻¹ + 1) := Nat.add_le_add h1.2 h2.2
      _ = B := by dsimp [B]; ring
  have hcap_le : boundedCapacity P N L ≤ (0 : EReal) := by
    refine boundedCapacity_le_of_eventually (R := 0) fun ε hε ↦ ?_
    refine Filter.eventually_atTop.2 ⟨max 1 (Nat.ceil (Real.log ((B : ℝ) + 1) / ε) + 1),
      fun n hn C hC ↦ ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
    obtain ⟨hC_fin, hC_card⟩ := hball_bound hn1 C hC
    rcases C.eq_empty_or_nonempty with rfl | hne
    · rw [boundedRate_empty hn1]
      exact bot_le
    · rw [boundedRate_eq_of_finite_nonempty hC_fin hne, EReal.coe_le_coe_iff, zero_add]
      have hpos_card : (0 : ℝ) < (C.ncard : ℝ) := Nat.cast_pos.2 ((Set.ncard_pos hC_fin).2 hne)
      have hcard_le : (C.ncard : ℝ) ≤ (B : ℝ) + 1 := by
        have : (C.ncard : ℝ) ≤ (B : ℝ) := by exact_mod_cast hC_card
        linarith
      have hlog_le := Real.log_le_log hpos_card hcard_le
      have hn_ge : Real.log ((B : ℝ) + 1) / ε ≤ (n : ℝ) := by
        have hceil := Nat.le_ceil (Real.log ((B : ℝ) + 1) / ε)
        have hnge : (Nat.ceil (Real.log ((B : ℝ) + 1) / ε) : ℝ) + 1 ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_max_right 1 _) hn
        linarith
      have hmul : Real.log ((B : ℝ) + 1) ≤ (n : ℝ) * ε := by
        have := (div_le_iff₀ hε).1 hn_ge; linarith
      have hdiv : (n : ℝ)⁻¹ * Real.log ((B : ℝ) + 1) ≤ ε := (inv_mul_le_iff₀ hn_pos).2 hmul
      exact (mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.2 hn_pos.le)).trans hdiv
  exact ⟨le_antisymm hcap_le (zero_le_boundedCapacity hL),
    le_antisymm ((boundedAvgRadCapacity_le_boundedCapacity hN.le (by omega)).trans hcap_le)
      (zero_le_boundedAvgRadCapacity hL)⟩

end

end Papers.arxiv_2211_04406
