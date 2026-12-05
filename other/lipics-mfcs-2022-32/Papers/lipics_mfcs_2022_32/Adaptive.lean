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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.lipics_mfcs_2022_32.Defs
public import Papers.lipics_mfcs_2022_32.LovaszCancellation
public import Papers.lipics_mfcs_2022_32.MorphismEquiv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Adaptive Left Homomorphism Query Algorithms (Section 7)

Formalization of the positive results of Section 7 of Chen, Flum, Liu, and Xun (MFCS 2022):
- **Star homomorphism formula** `hom(Sᵣ, G) = ∑_{v ∈ V(G)} deg(v)^(r - 1)`.
- **Proposition 7.1**: for `n`-vertex graphs, `hom(Sᵣ, G)` determines the full degree multiplicity
  vector `(d₀, ..., d_{n-1})` whenever `n * (n - 2)^(r - 1) < (n - 1)^(r - 1)` (in particular for
  both `r = ⌊n log₂ n⌋` and `r = ⌈n log₂ n⌉` for all `n ≥ 2`), yielding a 2-adaptive `hom`
  algorithm for `C(∀ x ∃ y E x y)`.
- **Lemma 7.7**: collapsing a finite set `K` of pattern graphs into a single graph `F_K` on
  `n`-vertex targets via Eq. (5) and prime-factorization uniqueness.
- **Lemma 7.10**: `K_t = {F | hom(F, C_{2t+1}) > 0 ∧ |V(F)| ≤ (2t+1)²}` determines `n`-vertex
  graphs up to isomorphism (for `2 ≤ n ≤ 2t`).
- **Theorem 7.4**: two graphs `F₁(n), F₂(n)` determine every `n`-vertex graph up to isomorphism.
- **Theorem 7.3 & Corollary 7.5**: every isomorphism-closed graph class has a 3-adaptive `hom`
  algorithm, and 3 adaptive `hom` queries determine any graph up to isomorphism.
-/

public section

namespace Papers.lipics_mfcs_2022_32

open SimpleGraph

section StarAndProposition71

/-- Number of vertices of degree `i` in a finite graph `G`. -/
noncomputable def degreeCount {V : Type*} [Fintype V] (G : SimpleGraph V) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦ G.degree v = i).card

/-- Star homomorphism formula: `hom(Sᵣ, G) = ∑_{v ∈ V(G)} deg(v) ^ (r - 1)` for `1 ≤ r`. -/
theorem homCount_starGraph {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {r : ℕ} (hr : 1 ≤ r) :
    homCount (starGraph r) G = ∑ v : V, G.degree v ^ (r - 1) := by
  classical
  let z : Fin r := ⟨0, hr⟩
  have e : (starGraph r →g G) ≃ Σ v : V, ({ i : Fin r // i ≠ z } → G.neighborSet v) :=
    { toFun := fun f ↦
        ⟨f z, fun ⟨i, hi⟩ ↦ ⟨f i, f.map_rel (by
          rw [starGraph_adj]
          exact Or.inl ⟨rfl, fun h ↦ hi (Fin.ext h)⟩)⟩⟩
      invFun := fun ⟨v, g⟩ ↦
        { toFun := fun i ↦ if h : i = z then v else (g ⟨i, h⟩).1
          map_rel' := by
            intro a b hab
            rw [starGraph_adj] at hab
            rcases hab with ⟨ha0, hb0⟩ | ⟨ha0, hb0⟩
            · have ha : a = z := Fin.ext ha0
              have hb : b ≠ z := fun h ↦ hb0 (congrArg Fin.val h)
              simp only [ha, hb, ↓reduceDIte]
              exact (g ⟨b, hb⟩).2
            · have hb : b = z := Fin.ext hb0
              have ha : a ≠ z := fun h ↦ ha0 (congrArg Fin.val h)
              simp only [ha, hb, ↓reduceDIte]
              exact ((g ⟨a, ha⟩).2).symm }
      left_inv := fun f ↦ by
        ext i
        change (if h : i = z then f z else f i) = f i
        split_ifs with h
        · rw [h]
        · rfl
      right_inv := fun ⟨v, g⟩ ↦ by
        refine Sigma.ext (by simp) (heq_of_eq ?_)
        funext ⟨i, hi⟩
        apply Subtype.ext
        simp [hi] }
  rw [homCount_eq_card_hom, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Fintype.card_fun, G.card_neighborSet_eq_degree v]
  congr 1
  have h1 := Fintype.card_subtype_compl (fun i : Fin r ↦ i = z)
  simp only [Fintype.card_subtype_eq, Fintype.card_fin] at h1
  omega

/-- Grouping the star homomorphism count by vertex degree:
`hom(Sᵣ, G) = ∑_{i < |V(G)|} dᵢ · i^(r - 1)`. -/
theorem homCount_starGraph_eq_sum_degreeCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) :
    homCount (starGraph r) G =
      ∑ i ∈ Finset.range (Fintype.card V), degreeCount G i * i ^ (r - 1) := by
  classical
  rw [homCount_starGraph G hr]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : V ↦ G.degree v)
    (fun v _ ↦ Finset.mem_range.mpr (G.degree_lt_card_verts v))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcongr : ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = i), G.degree v ^ (r - 1) =
      ∑ _v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = i), i ^ (r - 1) :=
    Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul]
  rfl

private lemma sum_degreeCount {U : Type*} [Fintype U] (K : SimpleGraph U) {n : ℕ}
    (hU : Fintype.card U = n) : ∑ i ∈ Finset.range n, degreeCount K i = n := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset U))
    (f := fun v : U ↦ K.degree v) (t := Finset.range n)
    (fun v _ ↦ Finset.mem_range.mpr (hU ▸ K.degree_lt_card_verts v))
  rw [Finset.card_univ, hU] at h
  exact h.symm

private lemma degreeCount_eq_zero_of_le {U : Type*} [Fintype U] (K : SimpleGraph U) {n : ℕ}
    (hU : Fintype.card U = n) {i : ℕ} (hi : n ≤ i) : degreeCount K i = 0 := by
  classical
  unfold degreeCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hvi
  have hlt := K.degree_lt_card_verts v
  omega

private lemma sum_degreeCount_pow_le {U : Type*} [Fintype U] (K : SimpleGraph U) {n k r : ℕ}
    (hU : Fintype.card U = n) (hkn : k < n) :
    ∑ i ∈ Finset.range k, degreeCount K i * i ^ (r - 1) ≤ n * (k - 1) ^ (r - 1) := by
  calc ∑ i ∈ Finset.range k, degreeCount K i * i ^ (r - 1)
      ≤ ∑ i ∈ Finset.range k, degreeCount K i * (k - 1) ^ (r - 1) := by
        refine Finset.sum_le_sum fun i hi ↦ Nat.mul_le_mul_left _ ?_
        exact Nat.pow_le_pow_left (by have := Finset.mem_range.mp hi; omega) _
    _ = (∑ i ∈ Finset.range k, degreeCount K i) * (k - 1) ^ (r - 1) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i ∈ Finset.range n, degreeCount K i) * (k - 1) ^ (r - 1) :=
        Nat.mul_le_mul_right _
          (Finset.sum_le_sum_of_subset (Finset.range_mono (le_of_lt hkn)))
    _ = n * (k - 1) ^ (r - 1) := by rw [sum_degreeCount K hU]

/-- **Proposition 7.1 (sharp criterion)**: for two `n`-vertex graphs `G` and `H` (`n ≥ 1`) and
`r ≥ 1` such that `r ≥ 2` and `n * (n - 2)^(r - 1) < (n - 1)^(r - 1)` when `n ≥ 2`, equality
`hom(Sᵣ, G) = hom(Sᵣ, H)` forces `degreeCount G i = degreeCount H i` for every `i : ℕ`. -/
theorem proposition_7_1_sharp {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {n r : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n) (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hcrit : 2 ≤ n → 2 ≤ r ∧ n * (n - 2) ^ (r - 1) < (n - 1) ^ (r - 1))
    (hhom : homCount (starGraph r) G = homCount (starGraph r) H) :
    ∀ i : ℕ, degreeCount G i = degreeCount H i := by
  classical
  by_cases hn1 : n = 1
  · intro i
    rcases i with _ | j
    · have hG := sum_degreeCount G hV
      have hH := sum_degreeCount H hW
      rw [hn1] at hG hH
      simpa using hG.trans hH.symm
    · rw [degreeCount_eq_zero_of_le G hV (by omega),
        degreeCount_eq_zero_of_le H hW (by omega)]
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨hr2, hbound⟩ := hcrit hn2
    rw [homCount_starGraph_eq_sum_degreeCount G hr,
      homCount_starGraph_eq_sum_degreeCount H hr, hV, hW] at hhom
    have hpos_eq : ∀ k : ℕ, 1 ≤ k → k < n → degreeCount G k = degreeCount H k := by
      by_contra hnot
      push Not at hnot
      let bad : Finset ℕ :=
        (Finset.range n).filter fun k ↦ 1 ≤ k ∧ degreeCount G k ≠ degreeCount H k
      have hbadNe : bad.Nonempty := by
        obtain ⟨k, hk1, hkn, hne⟩ := hnot
        exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hk1, hne⟩⟩
      let k := bad.max' hbadNe
      have hkMem : k ∈ bad := Finset.max'_mem bad hbadNe
      have hkn : k < n := Finset.mem_range.mp (Finset.mem_filter.mp hkMem).1
      have hk1 : 1 ≤ k := (Finset.mem_filter.mp hkMem).2.1
      have hkne : degreeCount G k ≠ degreeCount H k := (Finset.mem_filter.mp hkMem).2.2
      have hhi : ∀ j ∈ Finset.range n, k < j → degreeCount G j = degreeCount H j := by
        intro j hj hkj
        by_contra hne
        have hjMem : j ∈ bad := Finset.mem_filter.mpr ⟨hj, by omega, hne⟩
        have hle := Finset.le_max' bad j hjMem
        omega
      have hsplit : ∀ (f : ℕ → ℕ),
          ∑ i ∈ Finset.range n, f i =
            (∑ i ∈ Finset.range (k + 1), f i) +
            ∑ j ∈ (Finset.range n).filter (k < ·), f j := fun f ↦ by
        have hdisj : Disjoint (Finset.range (k + 1)) ((Finset.range n).filter (k < ·)) :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
            have := Finset.mem_range.mp hx1; have := (Finset.mem_filter.mp hx2).2; omega
        have hunion : Finset.range (k + 1) ∪ (Finset.range n).filter (k < ·) = Finset.range n := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
        rw [← Finset.sum_union hdisj, hunion]
      rw [hsplit (fun i ↦ degreeCount G i * i ^ (r - 1)),
        hsplit (fun i ↦ degreeCount H i * i ^ (r - 1))] at hhom
      have htail :
          ∑ j ∈ (Finset.range n).filter (k < ·), degreeCount G j * j ^ (r - 1) =
          ∑ j ∈ (Finset.range n).filter (k < ·), degreeCount H j * j ^ (r - 1) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [hhi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2]
      rw [htail] at hhom
      have hlow := Nat.add_right_cancel hhom
      rw [Finset.sum_range_succ, Finset.sum_range_succ] at hlow
      have hcontra : k ^ (r - 1) ≤ n * (k - 1) ^ (r - 1) := by
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have h1 : (degreeCount G k + 1) * k ^ (r - 1) ≤ degreeCount H k * k ^ (r - 1) :=
            Nat.mul_le_mul_right _ hlt
          have h2 := sum_degreeCount_pow_le (r := r) G hV hkn
          rw [add_mul, one_mul] at h1
          omega
        · have h1 : (degreeCount H k + 1) * k ^ (r - 1) ≤ degreeCount G k * k ^ (r - 1) :=
            Nat.mul_le_mul_right _ hgt
          have h2 := sum_degreeCount_pow_le (r := r) H hW hkn
          rw [add_mul, one_mul] at h1
          omega
      by_cases hk_eq1 : k = 1
      · rw [hk_eq1, Nat.sub_self, zero_pow (by omega : r - 1 ≠ 0), mul_zero, one_pow] at hcontra
        omega
      · have hk2 : 2 ≤ k := by omega
        have hratio : (k - 1) * (n - 1) ≤ k * (n - 2) := by
          zify [hk1, (by omega : 1 ≤ n), (by omega : 2 ≤ n)]
          nlinarith
        have hratio_pow : (k - 1) ^ (r - 1) * (n - 1) ^ (r - 1) ≤
            k ^ (r - 1) * (n - 2) ^ (r - 1) := by
          rw [← mul_pow, ← mul_pow]
          exact Nat.pow_le_pow_left hratio (r - 1)
        have hstep1 : k ^ (r - 1) * (n - 1) ^ (r - 1) ≤
            n * ((k - 1) ^ (r - 1) * (n - 1) ^ (r - 1)) := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right _ hcontra
        have hstep2 : n * ((k - 1) ^ (r - 1) * (n - 1) ^ (r - 1)) ≤
            k ^ (r - 1) * (n * (n - 2) ^ (r - 1)) := by
          have := Nat.mul_le_mul_left n hratio_pow
          linarith
        have hkpos : 0 < k ^ (r - 1) := Nat.pow_pos (by omega)
        have hstep3 : k ^ (r - 1) * (n * (n - 2) ^ (r - 1)) <
            k ^ (r - 1) * (n - 1) ^ (r - 1) := Nat.mul_lt_mul_of_pos_left hbound hkpos
        omega
    intro i
    by_cases hi0 : i = 0
    · subst hi0
      have hG := sum_degreeCount G hV
      have hH := sum_degreeCount H hW
      have hsplit0 : ∀ f : ℕ → ℕ, ∑ j ∈ Finset.range n, f j =
          f 0 + ∑ j ∈ (Finset.range n).erase 0, f j := fun f ↦
        (Finset.add_sum_erase _ _ (Finset.mem_range.mpr hn)).symm
      rw [hsplit0] at hG hH
      have hrest : ∑ j ∈ (Finset.range n).erase 0, degreeCount G j =
          ∑ j ∈ (Finset.range n).erase 0, degreeCount H j :=
        Finset.sum_congr rfl fun j hj ↦
          hpos_eq j (Nat.pos_of_ne_zero (Finset.mem_erase.mp hj).1)
            (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)
      rw [hrest] at hG
      omega
    · by_cases hin : i < n
      · exact hpos_eq i (Nat.pos_of_ne_zero hi0) hin
      · rw [degreeCount_eq_zero_of_le G hV (by omega),
          degreeCount_eq_zero_of_le H hW (by omega)]

/-- The base-2 log exponent `r = ⌊n * log₂ n⌋` satisfies the sharp criterion of Proposition 7.1
for all `n ≥ 2`. -/
theorem floor_mul_logb_two_satisfies_criterion {n : ℕ} (hn : 2 ≤ n) :
    let r := ⌊(n : ℝ) * Real.logb 2 (n : ℝ)⌋₊
    2 ≤ r ∧ n * (n - 2) ^ (r - 1) < (n - 1) ^ (r - 1) := by
  intro r
  by_cases hn2 : n = 2
  · subst hn2
    have hr2 : r = 2 := by
      dsimp only [r]
      simp only [Nat.cast_ofNat]
      have h1 : (2 : ℝ) * Real.logb 2 2 = (2 : ℝ) := by
        rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      rw [h1]
      exact Nat.floor_natCast 2
    rw [hr2]; decide
  · by_cases hn3 : n = 3
    · subst hn3
      have hlog3 : (4 : ℝ) ≤ (3 : ℝ) * Real.logb 2 3 := by
        rw [Real.logb, mul_div_assoc', le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
        have h1 : (4 : ℝ) * Real.log 2 < (3 : ℝ) * Real.log 3 := by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
            ← Real.log_pow, ← Real.log_pow]
          exact Real.log_lt_log (by norm_num) (by norm_num)
        linarith
      have hr4 : 4 ≤ r := Nat.le_floor hlog3
      refine ⟨by omega, ?_⟩
      have hpow : 4 ≤ 2 ^ (r - 1) := by
        have h1 : 2 ^ 3 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [show 3 - 2 = 1 by rfl, show 3 - 1 = 2 by rfl, one_pow, mul_one]
      omega
    · have hn4 : 4 ≤ n := by omega
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      have hlog2_lt : Real.log 2 < (7 : ℝ) / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have hlog2_gt : (69 : ℝ) / 100 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      have hlogn_ge : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
        have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have h1 : Real.log 4 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h4
        have h2 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith
      have hlogb_val : (n : ℝ) * Real.logb 2 (n : ℝ) = (n : ℝ) * Real.log (n : ℝ) / Real.log 2 := by
        rw [Real.logb, mul_div_assoc']
      have hnr_gt : ((n : ℝ) - 1) * Real.log (n : ℝ) + 2 < (n : ℝ) * Real.logb 2 (n : ℝ) := by
        rw [hlogb_val, lt_div_iff₀ hlog2_pos]
        have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        have hlogn_gt : (138 : ℝ) / 100 < Real.log (n : ℝ) := by linarith
        have hmul1 : ((n : ℝ) - 1) * Real.log (n : ℝ) * Real.log 2 ≤
            ((n : ℝ) - 1) * Real.log (n : ℝ) * (7 / 10) :=
          mul_le_mul_of_nonneg_left (le_of_lt hlog2_lt) (by nlinarith)
        nlinarith
      have hr_gt_real : ((n : ℝ) - 1) * Real.log (n : ℝ) < ((r : ℝ) - 1) := by
        have hfl := Nat.lt_floor_add_one ((n : ℝ) * Real.logb 2 (n : ℝ))
        change (n : ℝ) * Real.logb 2 (n : ℝ) < (r : ℝ) + 1 at hfl
        linarith
      have hr2 : 2 ≤ r := by
        have h1 : (2 : ℝ) < (r : ℝ) := by
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          have : 1 < Real.log (n : ℝ) := by linarith
          nlinarith
        exact_mod_cast (by linarith : (2 : ℝ) ≤ (r : ℝ))
      refine ⟨hr2, ?_⟩
      -- Exponentiate `log n < (r - 1) * log ((n - 1) / (n - 2))`.
      have hn4R : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      have hpos1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
      have hpos2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
      have hlog_step : 1 / ((n : ℝ) - 1) ≤ Real.log (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hpos1 hpos2)
        have heq : 1 - (((n : ℝ) - 1) / ((n : ℝ) - 2))⁻¹ = 1 / ((n : ℝ) - 1) := by
          field_simp; ring
        rwa [heq] at h
      have hlog_ineq : Real.log (n : ℝ) <
          ((r - 1 : ℕ) : ℝ) * Real.log (((n : ℝ) - 1) / ((n : ℝ) - 2)) := by
        have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        rw [hcast]
        have h1 : Real.log (n : ℝ) < ((r : ℝ) - 1) * (1 / ((n : ℝ) - 1)) := by
          rw [mul_one_div, lt_div_iff₀ hpos1]
          linarith
        have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_left hlog_step (by linarith))
      have hexp : (n : ℝ) < (((n : ℝ) - 1) / ((n : ℝ) - 2)) ^ (r - 1) := by
        rw [← Real.log_lt_log_iff (by positivity) (pow_pos (div_pos hpos1 hpos2) _),
          Real.log_pow]
        exact hlog_ineq
      rw [div_pow, lt_div_iff₀ (pow_pos hpos2 _)] at hexp
      have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      rw [← hcast1, ← hcast2] at hexp
      exact_mod_cast hexp

/-- **Proposition 7.1**: for any two `n`-vertex graphs `G` and `H` (`n ≥ 2`), the single star
homomorphism count `hom(S_{⌊n log₂ n⌋}, ·)` determines all degree multiplicities
`d₀, ..., d_{n-1}` (and likewise for `S_{⌈n log₂ n⌉}`). -/
theorem proposition_7_1 {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {n : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n) (hn : 2 ≤ n)
    (hhom : homCount (starGraph ⌊(n : ℝ) * Real.logb 2 (n : ℝ)⌋₊) G =
            homCount (starGraph ⌊(n : ℝ) * Real.logb 2 (n : ℝ)⌋₊) H) :
    ∀ i : ℕ, degreeCount G i = degreeCount H i := by
  obtain ⟨hr2, hcrit⟩ := floor_mul_logb_two_satisfies_criterion hn
  exact proposition_7_1_sharp G H hV hW (by omega) (by omega) (fun _ ↦ ⟨hr2, hcrit⟩) hhom

/-- **Proposition 7.1 (ceiling variant)**: `hom(S_{⌈n log₂ n⌉}, ·)` also determines all degree
multiplicities `d₀, ..., d_{n-1}` for all `n ≥ 2`. -/
theorem proposition_7_1_ceil {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) {n : ℕ}
    (hV : Fintype.card V = n) (hW : Fintype.card W = n) (hn : 2 ≤ n)
    (hhom : homCount (starGraph ⌈(n : ℝ) * Real.logb 2 (n : ℝ)⌉₊) G =
            homCount (starGraph ⌈(n : ℝ) * Real.logb 2 (n : ℝ)⌉₊) H) :
    ∀ i : ℕ, degreeCount G i = degreeCount H i := by
  obtain ⟨hr2, hcrit⟩ := floor_mul_logb_two_satisfies_criterion hn
  have hle : ⌊(n : ℝ) * Real.logb 2 (n : ℝ)⌋₊ ≤ ⌈(n : ℝ) * Real.logb 2 (n : ℝ)⌉₊ :=
    Nat.floor_le_ceil _
  set r₁ := ⌊(n : ℝ) * Real.logb 2 (n : ℝ)⌋₊
  set r₂ := ⌈(n : ℝ) * Real.logb 2 (n : ℝ)⌉₊
  have hcrit2 : n * (n - 2) ^ (r₂ - 1) < (n - 1) ^ (r₂ - 1) := by
    have hdiff : r₂ - 1 = (r₁ - 1) + (r₂ - r₁) := by omega
    rw [hdiff, pow_add, pow_add, ← mul_assoc]
    have hpowle : (n - 2) ^ (r₂ - r₁) ≤ (n - 1) ^ (r₂ - r₁) :=
      Nat.pow_le_pow_left (by omega) _
    have hpos : 0 < (n - 1) ^ (r₂ - r₁) := Nat.pow_pos (by omega)
    calc n * (n - 2) ^ (r₁ - 1) * (n - 2) ^ (r₂ - r₁)
        ≤ n * (n - 2) ^ (r₁ - 1) * (n - 1) ^ (r₂ - r₁) := Nat.mul_le_mul_left _ hpowle
      _ < (n - 1) ^ (r₁ - 1) * (n - 1) ^ (r₂ - r₁) := Nat.mul_lt_mul_of_pos_right hcrit hpos
  exact proposition_7_1_sharp G H hV hW (by omega) (by omega) (fun _ ↦ ⟨by omega, hcrit2⟩) hhom

/-- Consequence of Proposition 7.1 (Section 7): `C(∀ x ∃ y E x y)` has a 2-adaptive `hom`
algorithm (contrasting with Theorem 6.1). -/
theorem noIsolatedClass_hasTwoAdaptiveHomAlgorithm (E : GraphEnumeration) :
    HasAdaptiveHomAlgorithm E 2 noIsolatedClass := by
  classical
  rw [hasAdaptiveHomAlgorithm_iff]
  refine ⟨by omega, ?_⟩
  let idxOf (F : FinGraph) : ℕ := (E.iso_unique F).exists.choose
  have hidxOf : ∀ F : FinGraph, (E.enum (idxOf F)).Iso F :=
    fun F ↦ (E.iso_unique F).exists.choose_spec
  let sK1 : ℕ := idxOf (FinGraph.complete 1 Nat.zero_lt_one)
  let starOf (n : ℕ) : FinGraph :=
    if h : 2 ≤ n then
      FinGraph.star ⌊(n : ℝ) * Real.logb 2 (n : ℝ)⌋₊
        (by have := (floor_mul_logb_two_satisfies_criterion h).1; omega)
    else FinGraph.complete 1 Nat.zero_lt_one
  let g : ∀ i : Fin 2, (Fin i.val → ℕ) → ℕ := fun i prev ↦
    match i with
    | ⟨0, _⟩ => sK1
    | ⟨1, _⟩ => idxOf (starOf (prev ⟨0, Nat.zero_lt_one⟩))
  let X : Set (Fin 2 → ℕ) :=
    { v | ∃ H : FinGraph, noIsolatedClass H ∧ adaptiveHomTrace E g H = v }
  refine ⟨g, X, fun G ↦ ?_⟩
  constructor
  · intro hG; exact ⟨G, hG, rfl⟩
  · rintro ⟨H, hH, htrace⟩
    have h0 : adaptiveHomTrace E g H 0 = adaptiveHomTrace E g G 0 := congrFun htrace 0
    have h1 : adaptiveHomTrace E g H 1 = adaptiveHomTrace E g G 1 := congrFun htrace 1
    have hK1_eval : ∀ K : FinGraph, adaptiveHomTrace E g K 0 = K.n := fun K ↦ by
      change adaptiveHomTrace E g K (0 : Fin 1).castSucc = K.n
      rw [adaptiveHomTrace_succ, Fin.snoc_castSucc]
      change adaptiveHomTrace E (fun i : Fin 1 ↦ g i.castSucc) K (Fin.last 0) = K.n
      rw [adaptiveHomTrace_succ, Fin.snoc_last]
      change homCount (E.enum (idxOf (FinGraph.complete 1 Nat.zero_lt_one))).graph K.graph = K.n
      obtain ⟨e⟩ := FinGraph.iso_iff.mp (hidxOf (FinGraph.complete 1 Nat.zero_lt_one))
      rw [homCount_congr e Iso.refl]
      simpa [Nat.card_eq_fintype_card] using
        homCount_finGraph_complete_one_left K.graph Nat.zero_lt_one
    have hn : H.n = G.n := (hK1_eval H).symm.trans (h0.trans (hK1_eval G))
    have hstar_eval : ∀ K : FinGraph,
        adaptiveHomTrace E g K 1 = homCount (starOf K.n).graph K.graph := fun K ↦ by
      change adaptiveHomTrace E g K (Fin.last 1) = _
      rw [adaptiveHomTrace_succ, Fin.snoc_last]
      have hp0 : (adaptiveHomTrace E (fun i : Fin 1 ↦ g i.castSucc) K) ⟨0, Nat.zero_lt_one⟩ =
          K.n := by
        change adaptiveHomTrace E (fun i : Fin 1 ↦ g i.castSucc) K (Fin.last 0) = K.n
        rw [adaptiveHomTrace_succ, Fin.snoc_last]
        change homCount (E.enum (idxOf (FinGraph.complete 1 Nat.zero_lt_one))).graph K.graph = K.n
        obtain ⟨e⟩ := FinGraph.iso_iff.mp (hidxOf (FinGraph.complete 1 Nat.zero_lt_one))
        rw [homCount_congr e Iso.refl]
        simpa [Nat.card_eq_fintype_card] using
          homCount_finGraph_complete_one_left K.graph Nat.zero_lt_one
      change homCount (E.enum (idxOf (starOf
        ((adaptiveHomTrace E (fun i : Fin 1 ↦ g i.castSucc) K) ⟨0, Nat.zero_lt_one⟩)))).graph
          K.graph = _
      rw [hp0]
      obtain ⟨e⟩ := FinGraph.iso_iff.mp (hidxOf (starOf K.n))
      exact homCount_congr e Iso.refl
    rw [hstar_eval H, hstar_eval G] at h1
    rw [show starOf H.n = starOf G.n from congrArg starOf hn] at h1
    by_cases hG2 : 2 ≤ G.n
    · have hstar_eq : starOf G.n = FinGraph.star ⌊(G.n : ℝ) * Real.logb 2 (G.n : ℝ)⌋₊
          (by have := (floor_mul_logb_two_satisfies_criterion hG2).1; omega) := by
        simp only [starOf, hG2, ↓reduceDIte]
      rw [hstar_eq, homCount_congr (FinGraph.isoStar _ _) Iso.refl,
        homCount_congr (FinGraph.isoStar _ _) Iso.refl] at h1
      have hdeg := proposition_7_1 H.graph G.graph (by rw [Fintype.card_fin, hn])
        (Fintype.card_fin G.n) hG2 h1 0
      have hH0 : degreeCount H.graph 0 = 0 := by
        unfold degreeCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _ hv0
        have hv := (noIsolatedClass_iff.mp hH) v
        apply hv
        intro w hvw
        have hmem : w ∈ H.graph.neighborFinset v := (H.graph.mem_neighborFinset v w).mpr hvw
        have hpos : 0 < H.graph.degree v := by
          rw [← H.graph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨w, hmem⟩
        omega
      rw [hH0] at hdeg
      rw [noIsolatedClass_iff]
      intro v hv
      have hv0 : G.graph.degree v = 0 := by
        rw [← G.graph.card_neighborFinset_eq_degree, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw; exact hv w ((G.graph.mem_neighborFinset v w).mp hw)
      have hpos : 0 < degreeCount G.graph 0 :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩⟩
      omega
    · have hG1 : G.n = 1 := by have := G.hn; omega
      have hH1 : H.n = 1 := hn.trans hG1
      exfalso
      have hv := (noIsolatedClass_iff.mp hH) ⟨0, H.hn⟩
      apply hv
      intro w hw
      exact hw.ne (Fin.ext (by have := w.isLt; omega))

end StarAndProposition71

section Lemma77Combination

private lemma factor_eq_of_mul_pow_eq {x₁ y₁ x₂ y₂ r : ℕ}
    (hx₁ : 1 ≤ x₁) (hy₁ : 1 ≤ y₁) (hx₂ : 1 ≤ x₂) (hy₂ : 1 ≤ y₂)
    (hxr₁ : x₁ ≤ r) (hxr₂ : x₂ ≤ r)
    (heq : x₁ * y₁ ^ r = x₂ * y₂ ^ r) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hrpos : 0 < r := lt_of_lt_of_le hx₁ hxr₁
  have hfac : ∀ {x y : ℕ}, 1 ≤ x → 1 ≤ y → x ≤ r → ∀ p : ℕ, p.Prime →
      (x * y ^ r).factorization p = x.factorization p + r * y.factorization p ∧
      x.factorization p < r := by
    intro x y hx hy hxr p hp
    refine ⟨?_, ?_⟩
    · rw [Nat.factorization_mul (by omega) (by positivity), Nat.factorization_pow]
      simp
    · have h1 : p ^ (x.factorization p) ≤ x :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd x p)
      have h2 : 2 ^ (x.factorization p) ≤ p ^ (x.factorization p) :=
        Nat.pow_le_pow_left hp.two_le _
      have h3 : r < 2 ^ r := Nat.lt_two_pow_self
      by_contra hge
      push Not at hge
      have h4 : 2 ^ r ≤ 2 ^ (x.factorization p) := Nat.pow_le_pow_right (by omega) hge
      omega
  have hxEq : x₁ = x₂ := by
    refine Nat.eq_of_factorization_eq (by omega) (by omega) fun p ↦ ?_
    by_cases hp : p.Prime
    · obtain ⟨hf₁, hlt₁⟩ := hfac hx₁ hy₁ hxr₁ p hp
      obtain ⟨hf₂, hlt₂⟩ := hfac hx₂ hy₂ hxr₂ p hp
      have h1 : x₁.factorization p + r * y₁.factorization p =
          x₂.factorization p + r * y₂.factorization p := by
        rw [← hf₁, ← hf₂, heq]
      have hmod := congrArg (· % r) h1
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at hmod
      exact hmod
    · rw [Nat.factorization_eq_zero_of_not_prime x₁ hp,
        Nat.factorization_eq_zero_of_not_prime x₂ hp]
  subst hxEq
  have hyPow : y₁ ^ r = y₂ ^ r := Nat.eq_of_mul_eq_mul_left (by omega) heq
  exact ⟨rfl, (Nat.pow_left_injective (by omega : r ≠ 0)) hyPow⟩

/-- Combine two pattern graphs `A` and `B` into `A ∪ n^|V(A)| B` (Eq. (5)). -/
private def combineTwo (n : ℕ) (hn : 1 ≤ n) (A B : FinGraph) : FinGraph :=
  A.disjUnion (B.mulCopy (n ^ A.n) (Nat.pow_pos hn))

private lemma combineTwo_homCount (n : ℕ) (hn : 1 ≤ n) (A B G : FinGraph) :
    homCount (combineTwo n hn A B).graph G.graph =
      homCount A.graph G.graph * (homCount B.graph G.graph) ^ (n ^ A.n) := by
  rw [combineTwo, homCount_congr (FinGraph.isoDisjUnion _ _) Iso.refl, homCount_sum_left,
    homCount_congr (FinGraph.isoMulCopy _ _ _) Iso.refl, homCount_disjointCopy_left]

private lemma combineTwo_isBipartite {n : ℕ} {hn : 1 ≤ n} {A B : FinGraph}
    (hA : A.graph.IsBipartite) (hB : B.graph.IsBipartite) :
    (combineTwo n hn A B).graph.IsBipartite := by
  obtain ⟨cA⟩ := hA
  obtain ⟨cB⟩ := hB
  let e1 := FinGraph.isoDisjUnion A (B.mulCopy (n ^ A.n) (Nat.pow_pos hn))
  let e2 := FinGraph.isoMulCopy (n ^ A.n) (Nat.pow_pos hn) B
  let cSum : (A.graph ⊕g disjointCopy (n ^ A.n) B.graph).Coloring (Fin 2) :=
    { toFun := Sum.elim cA (fun p ↦ cB p.2)
      map_rel' := by
        rintro (a | ⟨i, a⟩) (b | ⟨j, b⟩) h
        · exact cA.valid h
        · exact False.elim (by simp at h)
        · exact False.elim (by simp at h)
        · exact cB.valid (disjointCopy_adj.mp h).2 }
  have e : (combineTwo n hn A B).graph ≃g (A.graph ⊕g disjointCopy (n ^ A.n) B.graph) :=
    e1.trans (Iso.sumCongr Iso.refl e2)
  exact ⟨cSum.comp e.toHom⟩

private lemma combineTwo_hasEdge_of_left {n : ℕ} {hn : 1 ≤ n} {A B : FinGraph}
    (hA : 0 < A.edgeCount) : 0 < (combineTwo n hn A B).edgeCount := by
  rw [FinGraph.edgeCount_eq_card_edgeSet] at hA ⊢
  obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hA).1
  induction e using Sym2.ind with
  | _ u v =>
    unfold combineTwo
    let iso := FinGraph.isoDisjUnion A (B.mulCopy (n ^ A.n) (Nat.pow_pos hn))
    have hadj : (A.disjUnion (B.mulCopy (n ^ A.n) (Nat.pow_pos hn))).graph.Adj
        (iso.symm (Sum.inl u)) (iso.symm (Sum.inl v)) := by
      rw [← iso.map_rel_iff, iso.apply_symm_apply, iso.apply_symm_apply]
      exact he
    exact Nat.card_pos_iff.mpr ⟨⟨⟨s(_, _), hadj⟩⟩, inferInstance⟩

private lemma combineTwo_hasEdge_of_right {n : ℕ} {hn : 1 ≤ n} {A B : FinGraph}
    (hB : 0 < B.edgeCount) : 0 < (combineTwo n hn A B).edgeCount := by
  rw [FinGraph.edgeCount_eq_card_edgeSet] at hB ⊢
  obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hB).1
  induction e using Sym2.ind with
  | _ u v =>
    unfold combineTwo
    let iso1 := FinGraph.isoDisjUnion A (B.mulCopy (n ^ A.n) (Nat.pow_pos hn))
    let iso2 := FinGraph.isoMulCopy (n ^ A.n) (Nat.pow_pos hn) B
    let x := iso1.symm (Sum.inr (iso2.symm (⟨0, Nat.pow_pos hn⟩, u)))
    let y := iso1.symm (Sum.inr (iso2.symm (⟨0, Nat.pow_pos hn⟩, v)))
    have hadj : (A.disjUnion (B.mulCopy (n ^ A.n) (Nat.pow_pos hn))).graph.Adj x y := by
      dsimp only [x, y]
      rw [← iso1.map_rel_iff, iso1.apply_symm_apply, iso1.apply_symm_apply]
      change (B.mulCopy _ _).graph.Adj _ _
      rw [← iso2.map_rel_iff, iso2.apply_symm_apply, iso2.apply_symm_apply]
      exact disjointCopy_adj.mpr ⟨rfl, he⟩
    exact Nat.card_pos_iff.mpr ⟨⟨⟨s(x, y), hadj⟩⟩, inferInstance⟩

/-- Recursive combination of a list of pattern graphs for `n`-vertex targets (Lemma 7.7). -/
private def combineList (n : ℕ) (hn : 1 ≤ n) : List FinGraph → FinGraph
  | [] => FinGraph.complete 1 Nat.zero_lt_one
  | [F] => F
  | F₁ :: F₂ :: rest => combineTwo n hn F₁ (combineList n hn (F₂ :: rest))

private lemma combineList_homCount_eq_zero_iff (n : ℕ) (hn : 1 ≤ n) :
    ∀ (l : List FinGraph) (K : FinGraph),
      homCount (combineList n hn l).graph K.graph = 0 ↔
        ∃ F ∈ l, homCount F.graph K.graph = 0
  | [], K => by
    have h1 : homCount (FinGraph.complete 1 Nat.zero_lt_one).graph K.graph = K.n := by
      simpa [Nat.card_eq_fintype_card] using
        homCount_finGraph_complete_one_left K.graph Nat.zero_lt_one
    have hpos := K.hn
    simp only [combineList, h1, List.not_mem_nil, false_and, exists_false, iff_false]
    omega
  | [F], K => by simp [combineList]
  | F₁ :: F₂ :: rest, K => by
    have ih := combineList_homCount_eq_zero_iff n hn (F₂ :: rest) K
    simp only [combineList, combineTwo_homCount, mul_eq_zero,
      pow_eq_zero_iff (Nat.ne_of_gt (Nat.pow_pos hn))]
    rw [ih]
    constructor
    · rintro (h1 | ⟨F, hFm, hF0⟩)
      · exact ⟨F₁, List.mem_cons_self .., h1⟩
      · exact ⟨F, List.mem_cons_of_mem F₁ hFm, hF0⟩
    · rintro ⟨F, hFm, hF0⟩
      rcases List.mem_cons.mp hFm with rfl | hFt
      · exact Or.inl hF0
      · exact Or.inr ⟨F, hFt, hF0⟩

private lemma combineList_spec (n : ℕ) (hn : 1 ≤ n) :
    ∀ (l : List FinGraph) (G H : FinGraph), G.n = n → H.n = n →
      (homCount (combineList n hn l).graph G.graph = homCount (combineList n hn l).graph H.graph ↔
        ((∃ F ∈ l, homCount F.graph G.graph = 0) ∧ (∃ F' ∈ l, homCount F'.graph H.graph = 0)) ∨
        (∀ F ∈ l, homCount F.graph G.graph = homCount F.graph H.graph))
  | [], G, H, hG, hH => by
    have h1 : homCount (FinGraph.complete 1 Nat.zero_lt_one).graph G.graph = G.n := by
      simpa [Nat.card_eq_fintype_card] using
        homCount_finGraph_complete_one_left G.graph Nat.zero_lt_one
    have h2 : homCount (FinGraph.complete 1 Nat.zero_lt_one).graph H.graph = H.n := by
      simpa [Nat.card_eq_fintype_card] using
        homCount_finGraph_complete_one_left H.graph Nat.zero_lt_one
    simp [combineList, h1, h2, hG, hH]
  | [F], G, H, _, _ => by
    simp only [combineList, List.mem_singleton, exists_eq_left, forall_eq]
    constructor
    · intro h; exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · rw [h1, h2]
      · exact h
  | F₁ :: F₂ :: rest, G, H, hG, hH => by
    have ih := combineList_spec n hn (F₂ :: rest) G H hG hH
    let B := combineList n hn (F₂ :: rest)
    have hzero_iff : ∀ K : FinGraph,
        (homCount B.graph K.graph = 0 ↔ ∃ F ∈ F₂ :: rest, homCount F.graph K.graph = 0) :=
      combineList_homCount_eq_zero_iff n hn (F₂ :: rest)
    change homCount (combineTwo n hn F₁ B).graph G.graph =
      homCount (combineTwo n hn F₁ B).graph H.graph ↔ _
    rw [combineTwo_homCount, combineTwo_homCount]
    constructor
    · intro heq
      by_cases hz : homCount F₁.graph G.graph * homCount B.graph G.graph ^ n ^ F₁.n = 0
      · have hzH : homCount F₁.graph H.graph * homCount B.graph H.graph ^ n ^ F₁.n = 0 :=
          heq.symm.trans hz
        rw [mul_eq_zero, pow_eq_zero_iff (Nat.ne_of_gt (Nat.pow_pos hn))] at hz hzH
        refine Or.inl ⟨?_, ?_⟩
        · rcases hz with h1 | h2
          · exact ⟨F₁, List.mem_cons_self .., h1⟩
          · obtain ⟨F, hFm, hF0⟩ := (hzero_iff G).mp h2
            exact ⟨F, List.mem_cons_of_mem F₁ hFm, hF0⟩
        · rcases hzH with h1 | h2
          · exact ⟨F₁, List.mem_cons_self .., h1⟩
          · obtain ⟨F, hFm, hF0⟩ := (hzero_iff H).mp h2
            exact ⟨F, List.mem_cons_of_mem F₁ hFm, hF0⟩
      · have hzH : homCount F₁.graph H.graph * homCount B.graph H.graph ^ n ^ F₁.n ≠ 0 :=
          heq ▸ hz
        have hF1G_pos : 1 ≤ homCount F₁.graph G.graph :=
          Nat.pos_of_ne_zero fun h ↦ hz (by rw [h, zero_mul])
        have hBG_pos : 1 ≤ homCount B.graph G.graph :=
          Nat.pos_of_ne_zero fun h ↦
            hz (by rw [h, zero_pow (Nat.ne_of_gt (Nat.pow_pos hn)), mul_zero])
        have hF1H_pos : 1 ≤ homCount F₁.graph H.graph :=
          Nat.pos_of_ne_zero fun h ↦ hzH (by rw [h, zero_mul])
        have hBH_pos : 1 ≤ homCount B.graph H.graph :=
          Nat.pos_of_ne_zero fun h ↦
            hzH (by rw [h, zero_pow (Nat.ne_of_gt (Nat.pow_pos hn)), mul_zero])
        have hleG : homCount F₁.graph G.graph ≤ n ^ F₁.n := by
          simpa [hG] using homCount_le_card_pow F₁.graph G.graph
        have hleH : homCount F₁.graph H.graph ≤ n ^ F₁.n := by
          simpa [hH] using homCount_le_card_pow F₁.graph H.graph
        obtain ⟨hF1eq, hBeq⟩ :=
          factor_eq_of_mul_pow_eq hF1G_pos hBG_pos hF1H_pos hBH_pos hleG hleH heq
        rcases ih.mp hBeq with ⟨⟨F, hFm, hF0⟩, _⟩ | hall
        · exact False.elim ((Nat.ne_of_gt hBG_pos) ((hzero_iff G).mpr ⟨F, hFm, hF0⟩))
        · refine Or.inr fun F hFm ↦ ?_
          rcases List.mem_cons.mp hFm with rfl | hFt
          · exact hF1eq
          · exact hall F hFt
    · rintro (⟨⟨F, hFG, hF0⟩, ⟨F', hFH, hF'0⟩⟩ | hall)
      · have hzeroG : homCount F₁.graph G.graph * homCount B.graph G.graph ^ n ^ F₁.n = 0 := by
          rcases List.mem_cons.mp hFG with rfl | hFt
          · rw [hF0, zero_mul]
          · rw [(hzero_iff G).mpr ⟨F, hFt, hF0⟩,
              zero_pow (Nat.ne_of_gt (Nat.pow_pos hn)), mul_zero]
        have hzeroH : homCount F₁.graph H.graph * homCount B.graph H.graph ^ n ^ F₁.n = 0 := by
          rcases List.mem_cons.mp hFH with rfl | hFt
          · rw [hF'0, zero_mul]
          · rw [(hzero_iff H).mpr ⟨F', hFt, hF'0⟩,
              zero_pow (Nat.ne_of_gt (Nat.pow_pos hn)), mul_zero]
        rw [hzeroG, hzeroH]
      · have hF1 := hall F₁ (List.mem_cons_self ..)
        have hB : homCount B.graph G.graph = homCount B.graph H.graph :=
          ih.mpr (Or.inr fun F hF ↦ hall F (List.mem_cons_of_mem F₁ hF))
        rw [hF1, hB]

private lemma combineList_isBipartite (n : ℕ) (hn : 1 ≤ n) :
    ∀ l : List FinGraph, (∀ F ∈ l, F.graph.IsBipartite) → (combineList n hn l).graph.IsBipartite
  | [], _ =>
    ⟨{ toFun := fun _ ↦ 0, map_rel' := fun h ↦ False.elim (h (Subsingleton.elim _ _)) }⟩
  | [F], h => h F (List.mem_singleton_self F)
  | F₁ :: F₂ :: rest, h =>
    combineTwo_isBipartite (h F₁ (List.mem_cons_self ..))
      (combineList_isBipartite n hn (F₂ :: rest) fun F hF ↦ h F (List.mem_cons_of_mem F₁ hF))

private lemma combineList_hasEdge (n : ℕ) (hn : 1 ≤ n) :
    ∀ l : List FinGraph, (∃ F ∈ l, 0 < F.edgeCount) → 0 < (combineList n hn l).edgeCount
  | [], ⟨_, h, _⟩ => nomatch h
  | [F], ⟨_, h, he⟩ => by rw [List.mem_singleton] at h; subst h; exact he
  | F₁ :: F₂ :: rest, ⟨F, hFm, he⟩ => by
    rcases List.mem_cons.mp hFm with rfl | hFt
    · exact combineTwo_hasEdge_of_left he
    · exact combineTwo_hasEdge_of_right (combineList_hasEdge n hn (F₂ :: rest) ⟨F, hFt, he⟩)

/-- **Lemma 7.7**: for `n ≥ 1` and any finite set `K` of graphs, there exists a graph `F_K`
(bipartite whenever every member of `K` is bipartite, and containing an edge whenever some member
of `K` does) such that for all `n`-vertex graphs `G` and `H`, `hom(F_K, G) = hom(F_K, H)` holds
iff either both `G` and `H` admit `0` homomorphisms from some member of `K`, or `G` and `H` agree
on `hom(F, ·)` for all `F ∈ K`. -/
theorem lemma_7_7 {n : ℕ} (hn : 1 ≤ n) (K : Finset FinGraph) :
    ∃ FK : FinGraph,
      ((∀ F ∈ K, F.graph.IsBipartite) → FK.graph.IsBipartite) ∧
      ((∃ F ∈ K, 0 < F.edgeCount) → 0 < FK.edgeCount) ∧
      ∀ G H : FinGraph, G.n = n → H.n = n →
        (homCount FK.graph G.graph = homCount FK.graph H.graph ↔
          ((∃ F ∈ K, homCount F.graph G.graph = 0) ∧ (∃ F' ∈ K, homCount F'.graph H.graph = 0)) ∨
          (∀ F ∈ K, homCount F.graph G.graph = homCount F.graph H.graph)) := by
  refine ⟨combineList n hn K.toList, ?_, ?_, fun G H hG hH ↦ ?_⟩
  · intro hbip
    exact combineList_isBipartite n hn K.toList fun F hF ↦ hbip F (Finset.mem_toList.mp hF)
  · rintro ⟨F, hFK, hE⟩
    exact combineList_hasEdge n hn K.toList ⟨F, Finset.mem_toList.mpr hFK, hE⟩
  · simpa only [Finset.mem_toList] using combineList_spec n hn K.toList G H hG hH

end Lemma77Combination

section Lemma710AndTheorems74_73_75

private lemma fin2_eq_of_ne_ne {a b c : Fin 2} (h1 : a ≠ b) (h2 : b ≠ c) : a = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- Every odd cycle `C_{2t+1}` (`t ≥ 1`) is non-bipartite. -/
private lemma not_isBipartite_oddCycle {t : ℕ} (ht : 1 ≤ t) :
    ¬ (SimpleGraph.cycleGraph (2 * t + 1)).IsBipartite := by
  rintro ⟨c⟩
  have hstep : ∀ i : ℕ, (hi : i < 2 * t + 1) →
      (c ⟨i, hi⟩ = c ⟨0, by omega⟩ ↔ Even i) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hadj : (SimpleGraph.cycleGraph (2 * t + 1)).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := by
        rw [SimpleGraph.cycleGraph_adj']
        right
        rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]
        dsimp only
        omega
      have hne : c ⟨k, by omega⟩ ≠ c ⟨k + 1, hk⟩ := c.valid hadj
      have hih := ih (by omega)
      rw [Nat.even_add_one]
      constructor
      · intro heq hevk
        exact hne ((hih.mpr hevk).trans heq.symm)
      · intro hnotk
        have hnek : c ⟨k, by omega⟩ ≠ c ⟨0, by omega⟩ := fun h ↦ hnotk (hih.mp h)
        exact fin2_eq_of_ne_ne hne.symm hnek
  have hlast_adj : (SimpleGraph.cycleGraph (2 * t + 1)).Adj ⟨2 * t, by omega⟩ ⟨0, by omega⟩ := by
    rw [SimpleGraph.cycleGraph_adj']
    right
    change (2 * t + 1 - 2 * t + 0) % (2 * t + 1) = 1
    rw [show 2 * t + 1 - 2 * t + 0 = 1 by omega]
    exact Nat.mod_eq_of_lt (by omega)
  have hlast_ne : c ⟨2 * t, by omega⟩ ≠ c ⟨0, by omega⟩ := c.valid hlast_adj
  have hlast_eq : c ⟨2 * t, by omega⟩ = c ⟨0, by omega⟩ :=
    (hstep (2 * t) (by omega)).mpr ⟨t, by omega⟩
  exact hlast_ne hlast_eq

/-- The finite set `K_t` of Eq. (7): all graphs `F` with `hom(F, C_{2t+1}) > 0` and
`|V(F)| ≤ (2t + 1)²`. -/
noncomputable def oddCyclePatternSet (t : ℕ) : Finset FinGraph := by
  classical
  exact (allFinGraphsLe ((2 * t + 1) ^ 2)).filter
    fun F ↦ 0 < homCount F.graph (SimpleGraph.cycleGraph (2 * t + 1))

/-- **Lemma 7.10**: for `2 ≤ n ≤ 2t` (`t ≥ 1`), two `n`-vertex graphs `G` and `H` agreeing on
`hom(F, ·)` for every `F ∈ K_t` are isomorphic. -/
theorem lemma_7_10 {n t : ℕ} (hn : 2 ≤ n) (hnt : n ≤ 2 * t)
    {G H : FinGraph} (hG : G.n = n) (hH : H.n = n)
    (heq : ∀ F ∈ oddCyclePatternSet t, homCount F.graph G.graph = homCount F.graph H.graph) :
    G.Iso H := by
  classical
  have ht1 : 1 ≤ t := by omega
  let C := FinGraph.cycle (2 * t + 1) (by omega)
  have hCnb : ¬ C.graph.IsBipartite := not_isBipartite_oddCycle ht1
  refine (lovasz_cancellation_law C).mp hCnb G H ?_
  rw [FinGraph.iso_iff]
  have : Nonempty (Fin (G.tensorProd C).n) := (G.tensorProd C).nonempty
  have : Nonempty (Fin (H.tensorProd C).n) := (H.tensorProd C).nonempty
  refine lovasz_isomorphism_theorem (G := (G.tensorProd C).graph)
    (H := (H.tensorProd C).graph) fun F hFn ↦ ?_
  have hFn_bound : F.n ≤ (2 * t + 1) ^ 2 := by
    rw [Fintype.card_fin, Fintype.card_fin] at hFn
    change F.n ≤ min (G.n * (2 * t + 1)) (H.n * (2 * t + 1)) at hFn
    rw [hG, hH, min_self] at hFn
    nlinarith
  rw [homCount_congr Iso.refl (FinGraph.isoTensorProd G C),
    homCount_congr Iso.refl (FinGraph.isoTensorProd H C),
    homCount_tensorProd_right, homCount_tensorProd_right]
  by_cases hpos : 0 < homCount F.graph C.graph
  · have hmem : F ∈ oddCyclePatternSet t :=
      Finset.mem_filter.mpr ⟨mem_allFinGraphsLe.mpr hFn_bound, hpos⟩
    rw [heq F hmem]
  · have hzero : homCount F.graph C.graph = 0 := by omega
    rw [hzero, mul_zero, mul_zero]

/-- If `G` contains a closed walk of odd length `ℓ` with `3 ≤ ℓ ≤ 2t + 1`, then
`hom(C_{2t+1}, G) > 0`. -/
private lemma homCount_oddCycle_pos_of_oddWalk {V : Type*} [Finite V] {G : SimpleGraph V}
    {u₀ : V} (c : G.Walk u₀ u₀) (hcOdd : Odd c.length) (h3 : 3 ≤ c.length)
    {t : ℕ} (hle : c.length ≤ 2 * t + 1) :
    0 < homCount (SimpleGraph.cycleGraph (2 * t + 1)) G := by
  rw [homCount_pos_iff]
  let f : Fin (2 * t + 1) → V := fun i ↦
    if i.val < c.length then c.getVert i.val
    else if Even (i.val - c.length) then c.getVert 0 else c.getVert 1
  have hstep_adj : ∀ k : ℕ, (hk : k < 2 * t + 1) →
      G.Adj (f ⟨k, hk⟩) (f ⟨(k + 1) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩) := by
    intro k hk
    by_cases hlast : k = 2 * t
    · subst hlast
      have hmod : (2 * t + 1) % (2 * t + 1) = 0 := Nat.mod_self _
      have hf0 : f ⟨0, by omega⟩ = c.getVert 0 := by simp [f, (by omega : 0 < c.length)]
      have hnext : f ⟨(2 * t + 1) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩ = c.getVert 0 := by
        simpa [hmod] using hf0
      rw [hnext]
      by_cases heq : c.length = 2 * t + 1
      · have hfk : f ⟨2 * t, hk⟩ = c.getVert (2 * t) := by simp [f, (by omega : 2 * t < c.length)]
        rw [hfk]
        have h1 := c.adj_getVert_succ (i := 2 * t) (by omega)
        have hlast : c.getVert (2 * t + 1) = c.getVert 0 := by
          rw [← heq, Walk.getVert_length, Walk.getVert_zero]
        rwa [hlast] at h1
      · have hlt : c.length ≤ 2 * t := by omega
        have hnotlt : ¬ 2 * t < c.length := by omega
        have hodd : ¬ Even (2 * t - c.length) := by
          rcases hcOdd with ⟨m, hm⟩
          intro ⟨q, hq⟩
          omega
        have hfk : f ⟨2 * t, hk⟩ = c.getVert 1 := by
          simp [f, hnotlt, hodd]
        rw [hfk]
        exact (c.adj_getVert_succ (i := 0) (by omega)).symm
    · have hk1 : k + 1 < 2 * t + 1 := by omega
      have hmod : (k + 1) % (2 * t + 1) = k + 1 := Nat.mod_eq_of_lt hk1
      have hidx : (⟨(k + 1) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * t + 1)) =
          ⟨k + 1, hk1⟩ := Fin.ext hmod
      rw [hidx]
      by_cases h1 : k + 1 < c.length
      · have h0 : k < c.length := by omega
        simp only [f, h0, h1, ↓reduceIte]
        exact c.adj_getVert_succ (i := k) h0
      · by_cases h0 : k < c.length
        · have heq : k + 1 = c.length := by omega
          simp only [f, h0, heq, lt_irrefl, ↓reduceIte, Nat.sub_self, Even.zero]
          have hstep := c.adj_getVert_succ (i := k) h0
          have hlast : c.getVert (k + 1) = c.getVert 0 := by
            rw [heq, Walk.getVert_length, Walk.getVert_zero]
          rwa [hlast] at hstep
        · have hsub : k + 1 - c.length = (k - c.length) + 1 := by omega
          simp only [f, h0, h1, ↓reduceIte, hsub, Nat.even_add_one]
          split_ifs
          · exact c.adj_getVert_succ (i := 0) (by omega)
          · exact (c.adj_getVert_succ (i := 0) (by omega)).symm
  refine ⟨{ toFun := f, map_rel' := ?_ }⟩
  intro a b hab
  rw [SimpleGraph.cycleGraph_adj'] at hab
  rcases hab with h | h
  · have hsub : a - b = ⟨1, by omega⟩ := Fin.ext h
    have ha : a = ⟨(b.val + 1) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩ :=
      (eq_add_of_sub_eq' hsub).trans (Fin.ext rfl)
    rw [ha]
    exact (hstep_adj b.val b.isLt).symm
  · have hsub : b - a = ⟨1, by omega⟩ := Fin.ext h
    have hb : b = ⟨(a.val + 1) % (2 * t + 1), Nat.mod_lt _ (by omega)⟩ :=
      (eq_add_of_sub_eq' hsub).trans (Fin.ext rfl)
    rw [hb]
    exact hstep_adj a.val a.isLt

/-- **Theorem 7.4**: for every `n ≥ 1`, there exist two graphs `F₁(n)` and `F₂(n)` such that any
two `n`-vertex graphs `G` and `H` agreeing on `hom(F₁(n), ·)` and `hom(F₂(n), ·)` are isomorphic. -/
theorem theorem_7_4 {n : ℕ} (hn : 1 ≤ n) :
    ∃ F₁ F₂ : FinGraph, ∀ G H : FinGraph, G.n = n → H.n = n →
      homCount F₁.graph G.graph = homCount F₁.graph H.graph →
      homCount F₂.graph G.graph = homCount F₂.graph H.graph →
      G.Iso H := by
  classical
  by_cases hn1 : n = 1
  · subst hn1
    refine ⟨FinGraph.complete 1 Nat.zero_lt_one, FinGraph.complete 1 Nat.zero_lt_one,
      fun G H hG hH _ _ ↦ ?_⟩
    rw [FinGraph.iso_iff]
    refine ⟨{ toEquiv := Fintype.equivFinOfCardEq (by simp [hG, hH] : Fintype.card (Fin G.n) = H.n)
              map_rel_iff' := fun {a b} ↦ ?_ }⟩
    have ha : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    subst ha
    simp
  · have hn2 : 2 ≤ n := by omega
    let t := (n + 1) / 2
    have hnt : n ≤ 2 * t := by omega
    have ht1 : 1 ≤ t := by omega
    let Kt := oddCyclePatternSet t
    let Kbip := Kt.filter fun F ↦ F.graph.IsBipartite
    let Knon := Kt.filter fun F ↦ ¬ F.graph.IsBipartite
    obtain ⟨F₁, hF₁bip, hF₁edge, hF₁spec⟩ := lemma_7_7 hn Kbip
    obtain ⟨F₂, _, _, hF₂spec⟩ := lemma_7_7 hn Knon
    have hK2_in_Kbip : FinGraph.complete 2 (by omega) ∈ Kbip := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_allFinGraphsLe.mpr ?_, ?_⟩, ?_⟩
      · change 2 ≤ (2 * t + 1) ^ 2; nlinarith
      · have hEdge : ∃ u v : Fin (2 * t + 1), (SimpleGraph.cycleGraph (2 * t + 1)).Adj u v :=
          ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by
            rw [SimpleGraph.cycleGraph_adj']
            right
            rw [Fin.sub_val_of_le (Fin.mk_le_mk.mpr (by omega))]
            rfl⟩
        exact Nat.pos_of_ne_zero (homCount_ne_zero_of_isBipartite_of_exists_adj
          ⟨{ toFun := id, map_rel' := fun h ↦ h }⟩ hEdge)
      · exact ⟨{ toFun := id, map_rel' := fun h ↦ h }⟩
    have hF₁_isBip : F₁.graph.IsBipartite :=
      hF₁bip fun F hF ↦ (Finset.mem_filter.mp hF).2
    have hF₁_hasEdge : 0 < F₁.edgeCount :=
      hF₁edge ⟨FinGraph.complete 2 (by omega), hK2_in_Kbip, by
        rw [FinGraph.complete_edgeCount]
        exact Nat.card_pos_iff.mpr ⟨⟨⟨s((0 : Fin 2), (1 : Fin 2)), by decide⟩⟩, inferInstance⟩⟩
    refine ⟨F₁, F₂, fun G H hG hH hhom1 hhom2 ↦ ?_⟩
    by_cases hGE : ∃ u v, G.graph.Adj u v
    · by_cases hHE : ∃ u v, H.graph.Adj u v
      · -- Both `G` and `H` have at least one edge.
        refine lemma_7_10 hn2 hnt hG hH fun F₀ hF₀ ↦ ?_
        by_cases hF₀bip : F₀.graph.IsBipartite
        · have hF₀mem : F₀ ∈ Kbip := Finset.mem_filter.mpr ⟨hF₀, hF₀bip⟩
          rcases (hF₁spec G H hG hH).mp hhom1 with ⟨⟨F, hFm, hF0⟩, _⟩ | hall
          · exfalso
            have hFbip : F.graph.IsBipartite := (Finset.mem_filter.mp hFm).2
            exact homCount_ne_zero_of_isBipartite_of_exists_adj hFbip hGE hF0
          · exact hall F₀ hF₀mem
        · have hF₀mem : F₀ ∈ Knon := Finset.mem_filter.mpr ⟨hF₀, hF₀bip⟩
          by_contra hne
          -- At least one of `G`, `H` must be non-bipartite since `hom(F₀, ·) = 0` on bipartites.
          have hnotboth : ¬ G.graph.IsBipartite ∨ ¬ H.graph.IsBipartite := by
            by_contra hboth
            push Not at hboth
            exact hne (by rw [lemma_7_8_e hboth.1 hF₀bip, lemma_7_8_e hboth.2 hF₀bip])
          rcases (hF₂spec G H hG hH).mp hhom2 with ⟨⟨FG, hFGm, hFG0⟩, ⟨FH, hFHm, hFH0⟩⟩ | hall
          · have hkill : ∀ (X : FinGraph) (FX : FinGraph), X.n = n → ¬ X.graph.IsBipartite →
                FX ∈ Knon → homCount FX.graph X.graph = 0 → False := by
              intro X FX hXn hXnb hFXm hFX0
              have hFX_pos : 0 < homCount FX.graph (SimpleGraph.cycleGraph (2 * t + 1)) :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hFXm).1).2
              obtain ⟨f1⟩ := homCount_pos_iff.mp hFX_pos
              obtain ⟨u₀, c, hcCyc, hcOdd⟩ := by
                have := (lemma_7_8_d X.graph).not.mp hXnb
                push Not at this; exact this
              have hclen : c.length ≤ n := by
                have h1 := List.Nodup.length_le_card hcCyc.support_nodup
                rw [List.length_tail, Walk.length_support, Fintype.card_fin] at h1
                omega
              have hCpos := homCount_oddCycle_pos_of_oddWalk c hcOdd hcCyc.three_le_length
                (t := t) (by omega)
              obtain ⟨f2⟩ := homCount_pos_iff.mp hCpos
              exact (Nat.ne_of_gt (homCount_pos_iff.mpr ⟨f2.comp f1⟩)) hFX0
            rcases hnotboth with hGnb | hHnb
            · exact hkill G FG hG hGnb hFGm hFG0
            · exact hkill H FH hH hHnb hFHm hFH0
          · exact hne (hall F₀ hF₀mem)
      · -- `G` has an edge while `H` is edgeless: `hom(F₁, G) > 0 = hom(F₁, H)`.
        exfalso
        have hposG : 0 < homCount F₁.graph G.graph :=
          Nat.pos_of_ne_zero (homCount_ne_zero_of_isBipartite_of_exists_adj hF₁_isBip hGE)
        have hzeroH : homCount F₁.graph H.graph = 0 := by
          rw [homCount_eq_zero_iff]
          refine ⟨fun f ↦ ?_⟩
          rw [FinGraph.edgeCount_eq_card_edgeSet] at hF₁_hasEdge
          obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hF₁_hasEdge).1
          induction e using Sym2.ind with
          | _ u v => exact hHE ⟨f u, f v, f.map_rel he⟩
        omega
    · by_cases hHE : ∃ u v, H.graph.Adj u v
      · -- `H` has an edge while `G` is edgeless.
        exfalso
        have hposH : 0 < homCount F₁.graph H.graph :=
          Nat.pos_of_ne_zero (homCount_ne_zero_of_isBipartite_of_exists_adj hF₁_isBip hHE)
        have hzeroG : homCount F₁.graph G.graph = 0 := by
          rw [homCount_eq_zero_iff]
          refine ⟨fun f ↦ ?_⟩
          rw [FinGraph.edgeCount_eq_card_edgeSet] at hF₁_hasEdge
          obtain ⟨⟨e, he⟩⟩ := (Nat.card_pos_iff.mp hF₁_hasEdge).1
          induction e using Sym2.ind with
          | _ u v => exact hGE ⟨f u, f v, f.map_rel he⟩
        omega
      · -- Both `G` and `H` are edgeless on `n` vertices, hence isomorphic.
        rw [FinGraph.iso_iff]
        refine ⟨{ toEquiv :=
                    Fintype.equivFinOfCardEq (by simp [hG, hH] : Fintype.card (Fin G.n) = H.n)
                  map_rel_iff' := fun {a b} ↦ ?_ }⟩
        exact iff_of_false (fun h ↦ hHE ⟨_, _, h⟩) (fun h ↦ hGE ⟨_, _, h⟩)

/-- **Corollary 7.5**: there exist functions `F₁, F₂ : ℕ → FinGraph` such that for any two graphs
`G` and `H`, agreeing on `n₀ := hom(K₁, ·)`, `hom(F₁(n₀), ·)`, and `hom(F₂(n₀), ·)` implies
`G ≅ H`. -/
theorem corollary_7_5 :
    ∃ F₁ F₂ : ℕ → FinGraph, ∀ G H : FinGraph,
      let n₀ := homCount (FinGraph.complete 1 Nat.zero_lt_one).graph G.graph
      n₀ = homCount (FinGraph.complete 1 Nat.zero_lt_one).graph H.graph →
      homCount (F₁ n₀).graph G.graph = homCount (F₁ n₀).graph H.graph →
      homCount (F₂ n₀).graph G.graph = homCount (F₂ n₀).graph H.graph →
      G.Iso H := by
  classical
  let pick (n : ℕ) : FinGraph × FinGraph :=
    if h : 1 ≤ n then ((theorem_7_4 h).choose, (theorem_7_4 h).choose_spec.choose)
    else (FinGraph.complete 1 Nat.zero_lt_one, FinGraph.complete 1 Nat.zero_lt_one)
  refine ⟨fun n ↦ (pick n).1, fun n ↦ (pick n).2, fun G H hn₀ h1 h2 ↦ ?_⟩
  have hGn : homCount (FinGraph.complete 1 Nat.zero_lt_one).graph G.graph = G.n := by
    simpa [Nat.card_eq_fintype_card] using
      homCount_finGraph_complete_one_left G.graph Nat.zero_lt_one
  have hHn : homCount (FinGraph.complete 1 Nat.zero_lt_one).graph H.graph = H.n := by
    simpa [Nat.card_eq_fintype_card] using
      homCount_finGraph_complete_one_left H.graph Nat.zero_lt_one
  have hGHn : G.n = H.n := hGn.symm.trans (hn₀.trans hHn)
  have hG1 : 1 ≤ G.n := G.hn
  have hspec := (theorem_7_4 hG1).choose_spec.choose_spec
  have hp1 : (pick G.n).1 = (theorem_7_4 hG1).choose := by simp [pick, hG1]
  have hp2 : (pick G.n).2 = (theorem_7_4 hG1).choose_spec.choose := by simp [pick, hG1]
  dsimp only at h1 h2
  rw [hGn, hp1] at h1
  rw [hGn, hp2] at h2
  exact hspec G H rfl hGHn.symm h1 h2

/-- **Theorem 7.3**: every isomorphism-closed graph class `C` can be decided by a 3-adaptive `hom`
algorithm. -/
theorem theorem_7_3 (E : GraphEnumeration) {C : FinGraph → Prop} (hC : IsIsoClosed C) :
    HasAdaptiveHomAlgorithm E 3 C := by
  classical
  obtain ⟨F₁, F₂, hcor⟩ := corollary_7_5
  let idxOf (F : FinGraph) : ℕ := (E.iso_unique F).exists.choose
  have hidxOf : ∀ F : FinGraph, (E.enum (idxOf F)).Iso F :=
    fun F ↦ (E.iso_unique F).exists.choose_spec
  let sK1 := idxOf (FinGraph.complete 1 Nat.zero_lt_one)
  let g : ∀ i : Fin 3, (Fin i.val → ℕ) → ℕ := fun i prev ↦
    match i with
    | ⟨0, _⟩ => sK1
    | ⟨1, _⟩ => idxOf (F₁ (prev ⟨0, Nat.zero_lt_one⟩))
    | ⟨2, _⟩ => idxOf (F₂ (prev ⟨0, Nat.zero_lt_two⟩))
  let X : Set (Fin 3 → ℕ) := { v | ∃ H : FinGraph, C H ∧ adaptiveHomTrace E g H = v }
  rw [hasAdaptiveHomAlgorithm_iff]
  refine ⟨by omega, g, X, fun G ↦ ?_⟩
  constructor
  · intro hCG; exact ⟨G, hCG, rfl⟩
  · rintro ⟨H, hCH, htrace⟩
    have htr0 : ∀ K : FinGraph,
        adaptiveHomTrace E g K 0 = homCount (FinGraph.complete 1 Nat.zero_lt_one).graph K.graph :=
      fun K ↦ by
        change adaptiveHomTrace E g K (0 : Fin 2).castSucc = _
        rw [adaptiveHomTrace_succ, Fin.snoc_castSucc]
        change adaptiveHomTrace E (fun i : Fin 2 ↦ g i.castSucc) K (0 : Fin 1).castSucc = _
        rw [adaptiveHomTrace_succ, Fin.snoc_castSucc]
        change adaptiveHomTrace E (fun i : Fin 1 ↦ g i.castSucc.castSucc) K (Fin.last 0) = _
        rw [adaptiveHomTrace_succ, Fin.snoc_last]
        change homCount (E.enum (idxOf (FinGraph.complete 1 Nat.zero_lt_one))).graph K.graph = _
        obtain ⟨e⟩ := FinGraph.iso_iff.mp (hidxOf (FinGraph.complete 1 Nat.zero_lt_one))
        exact homCount_congr e Iso.refl
    have htr1 : ∀ K : FinGraph,
        adaptiveHomTrace E g K 1 =
          homCount (F₁ (homCount (FinGraph.complete 1 Nat.zero_lt_one).graph K.graph)).graph
            K.graph :=
      fun K ↦ by
        change adaptiveHomTrace E g K (1 : Fin 2).castSucc = _
        rw [adaptiveHomTrace_succ, Fin.snoc_castSucc]
        change adaptiveHomTrace E (fun i : Fin 2 ↦ g i.castSucc) K (Fin.last 1) = _
        rw [adaptiveHomTrace_succ, Fin.snoc_last]
        have hp0 : (adaptiveHomTrace E (fun i : Fin 1 ↦ g i.castSucc.castSucc) K)
            ⟨0, Nat.zero_lt_one⟩ =
            homCount (FinGraph.complete 1 Nat.zero_lt_one).graph K.graph := by
          change adaptiveHomTrace E (fun i : Fin 1 ↦ g i.castSucc.castSucc) K (Fin.last 0) = _
          rw [adaptiveHomTrace_succ, Fin.snoc_last]
          change homCount (E.enum (idxOf (FinGraph.complete 1 Nat.zero_lt_one))).graph K.graph = _
          obtain ⟨e⟩ := FinGraph.iso_iff.mp (hidxOf (FinGraph.complete 1 Nat.zero_lt_one))
          exact homCount_congr e Iso.refl
        change homCount (E.enum (idxOf (F₁
          ((adaptiveHomTrace E (fun i : Fin 1 ↦ g i.castSucc.castSucc) K)
            ⟨0, Nat.zero_lt_one⟩)))).graph K.graph = _
        rw [hp0]
        obtain ⟨e⟩ := FinGraph.iso_iff.mp (hidxOf (F₁ _))
        exact homCount_congr e Iso.refl
    have htr2 : ∀ K : FinGraph,
        adaptiveHomTrace E g K 2 =
          homCount (F₂ (homCount (FinGraph.complete 1 Nat.zero_lt_one).graph K.graph)).graph
            K.graph :=
      fun K ↦ by
        change adaptiveHomTrace E g K (Fin.last 2) = _
        rw [adaptiveHomTrace_succ, Fin.snoc_last]
        have hp0 : (adaptiveHomTrace E (fun i : Fin 2 ↦ g i.castSucc) K) ⟨0, Nat.zero_lt_two⟩ =
            homCount (FinGraph.complete 1 Nat.zero_lt_one).graph K.graph := by
          change adaptiveHomTrace E (fun i : Fin 2 ↦ g i.castSucc) K (0 : Fin 1).castSucc = _
          rw [adaptiveHomTrace_succ, Fin.snoc_castSucc]
          change adaptiveHomTrace E (fun i : Fin 1 ↦ g i.castSucc.castSucc) K (Fin.last 0) = _
          rw [adaptiveHomTrace_succ, Fin.snoc_last]
          change homCount (E.enum (idxOf (FinGraph.complete 1 Nat.zero_lt_one))).graph K.graph = _
          obtain ⟨e⟩ := FinGraph.iso_iff.mp (hidxOf (FinGraph.complete 1 Nat.zero_lt_one))
          exact homCount_congr e Iso.refl
        change homCount (E.enum (idxOf (F₂
          ((adaptiveHomTrace E (fun i : Fin 2 ↦ g i.castSucc) K)
            ⟨0, Nat.zero_lt_two⟩)))).graph K.graph = _
        rw [hp0]
        obtain ⟨e⟩ := FinGraph.iso_iff.mp (hidxOf (F₂ _))
        exact homCount_congr e Iso.refl
    have h0 := congrFun htrace 0
    have h1 := congrFun htrace 1
    have h2 := congrFun htrace 2
    rw [htr0 H, htr0 G] at h0
    rw [htr1 H, htr1 G, h0] at h1
    rw [htr2 H, htr2 G, h0] at h2
    have hiso : G.Iso H := hcor G H h0.symm h1.symm h2.symm
    exact (hC.iff_of_iso hiso).mpr hCH

end Lemma710AndTheorems74_73_75

end Papers.lipics_mfcs_2022_32
