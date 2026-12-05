module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulrahman Alajmi, Sayok Chakravarty,
   Zachary Kaplan, Jenya Soprunova, "Lattice Size in Higher Dimension", arXiv:2209.00712 (v1),
   https://arxiv.org/abs/2209.00712, DOI: https://doi.org/10.2140/involve.2024.17.153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00712.Defs

/-!
# Barycentric, Extreme-Point, Width, Emptiness, and Edge Geometry of $T_{p_1 \dots p_d}$

Barycentric convex-combination membership, extreme-point classifications, full lattice width,
emptiness characterization, and edge lattice lengths for the $(d+1)$-dimensional family of lattice
simplices $T_{p_1 \dots p_d} = \mathrm{conv}\{e_1, \dots, e_{d+1}, (p_1, \dots, p_d, 1)\}
\subseteq \mathbb{R}^{d+1}$ parameterized by $p \in \mathbb{N}^d$.

## Main declarations

- `Papers.arxiv_2209_00712.mem_simplexT_iff`: barycentric convex-combination characterization of
  membership in `Papers.arxiv_2209_00712.simplexT`.
- `Papers.arxiv_2209_00712.extremePoints_simplexT_zero`,
  `Papers.arxiv_2209_00712.extremePoints_simplexT_of_ne_zero`: extreme points of
  $T_{p_1 \dots p_d}$ for $p = 0$ and $p \neq 0$.
- `Papers.arxiv_2209_00712.latticeWidth_simplexT_zero`,
  `Papers.arxiv_2209_00712.latticeWidth_simplexT_eq_one`: lattice width $0$ for $p = 0$ and
  lattice width $1$ for $p \neq 0$.
- `Papers.arxiv_2209_00712.isEmptyLatticePolytope_simplexT_zero`,
  `Papers.arxiv_2209_00712.isEmptyLatticePolytope_simplexT_iff`: emptiness characterization
  $\gcd(p_1, \dots, p_d) = 1$ for $p \neq 0$, together with the $p = 0$ case.
- `Papers.arxiv_2209_00712.latticeSegmentLength_pi_single_eq_one`,
  `Papers.arxiv_2209_00712.latticeSegmentLength_pi_single_castSucc_apex`,
  `Papers.arxiv_2209_00712.latticeSegmentLength_pi_single_last_apex`: lattice lengths of all edges
  of $T_{p_1 \dots p_d}$.

## Source correspondence

- `main.tex`:
  - Introduction matrix & prose (lines 239–248):
    `Papers.arxiv_2209_00712.latticeWidth_simplexT_eq_one`,
    `Papers.arxiv_2209_00712.isEmptyLatticePolytope_simplexT_iff`.

## Formalization Notes

Introductory prose (lines 247–248) states for nonnegative $p_i$ that $T_{p_1\dots p_d}$ always has
lattice width $1$ and is empty iff $\gcd(p_1,\dots,p_d) = 1$; at $p = 0$ (including $d = 0$),
$(0,\dots,0,1) = e_{d+1}$ so $T_0 = \mathrm{conv}\{e_1,\dots,e_{d+1}\}$ has lattice width $0$ and
is empty despite $\gcd(0,\dots,0) = 0 \neq 1$. Accordingly
`Papers.arxiv_2209_00712.latticeWidth_simplexT_eq_one` and
`Papers.arxiv_2209_00712.isEmptyLatticePolytope_simplexT_iff` require $p \neq 0$, with the
$p = 0$ cases proved in `Papers.arxiv_2209_00712.latticeWidth_simplexT_zero` and
`Papers.arxiv_2209_00712.isEmptyLatticePolytope_simplexT_zero`.
-/

public section

namespace Papers.arxiv_2209_00712

open LatticePolytope
open scoped Matrix Pointwise

section Membership

/-- Barycentric convex-combination characterization of membership in
`Papers.arxiv_2209_00712.simplexT`. -/
theorem mem_simplexT_iff {d : ℕ} (p : Fin d → ℕ) (x : Fin (d + 1) → ℝ) :
    x ∈ simplexT p ↔
      ∃ (c : Fin (d + 1) → ℝ) (t : ℝ),
        (∀ j, 0 ≤ c j) ∧ 0 ≤ t ∧ ∑ j, c j + t = 1 ∧
          (∀ i : Fin d, x i.castSucc = c i.castSucc + t * (p i : ℝ)) ∧
          x (Fin.last d) = c (Fin.last d) + t := by
  let S : Set (Fin (d + 1) → ℝ) :=
    {y | ∃ (c : Fin (d + 1) → ℝ) (t : ℝ),
      (∀ j, 0 ≤ c j) ∧ 0 ≤ t ∧ ∑ j, c j + t = 1 ∧
        (∀ i : Fin d, y i.castSucc = c i.castSucc + t * (p i : ℝ)) ∧
        y (Fin.last d) = c (Fin.last d) + t}
  have hS_conv : Convex ℝ S := by
    rintro y₁ ⟨c₁, t₁, hc₁, ht₁, hsum₁, hy₁i, hy₁l⟩
      y₂ ⟨c₂, t₂, hc₂, ht₂, hsum₂, hy₂i, hy₂l⟩ a b ha hb hab
    refine ⟨fun j ↦ a * c₁ j + b * c₂ j, a * t₁ + b * t₂,
      fun j ↦ add_nonneg (mul_nonneg ha (hc₁ j)) (mul_nonneg hb (hc₂ j)),
      add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂), ?_, fun i ↦ ?_, ?_⟩
    · calc ∑ j, (a * c₁ j + b * c₂ j) + (a * t₁ + b * t₂)
          = a * (∑ j, c₁ j + t₁) + b * (∑ j, c₂ j + t₂) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        _ = a * 1 + b * 1 := by rw [hsum₁, hsum₂]
        _ = 1 := by linarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy₁i i, hy₂i i]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy₁l, hy₂l]
      ring
  have hT_sub : insert (intCast (simplexTApexInt p))
      (Set.range fun j : Fin (d + 1) ↦ Pi.single j (1 : ℝ)) ⊆ S := by
    rintro y (rfl | ⟨j, rfl⟩)
    · refine ⟨0, 1, fun _ ↦ le_rfl, zero_le_one, by simp, fun i ↦ ?_, ?_⟩
      · simp [intCast_apply]
      · simp [intCast_apply]
    · refine ⟨Pi.single j (1 : ℝ), 0, fun k ↦ by by_cases h : k = j <;> simp [h], le_rfl,
        by simp, fun i ↦ ?_, ?_⟩
      · simp [Pi.single_apply]
      · simp [Pi.single_apply]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [simplexT_eq_convexHull_insert] at hx
    exact convexHull_min hT_sub hS_conv hx
  · rintro ⟨c, t, hc, ht, hsum, hxi, hxl⟩
    let w : Option (Fin (d + 1)) → ℝ := Option.elim' t c
    let v : Option (Fin (d + 1)) → (Fin (d + 1) → ℝ) :=
      Option.elim' (intCast (simplexTApexInt p)) (fun j ↦ Pi.single j (1 : ℝ))
    have hw₀ : ∀ o ∈ (Finset.univ : Finset (Option (Fin (d + 1)))), 0 ≤ w o := by
      rintro (_ | j) _
      · exact ht
      · exact hc j
    have hw₁ : ∑ o : Option (Fin (d + 1)), w o = 1 := by
      rw [Fintype.sum_option]
      simpa [w, add_comm] using hsum
    have hv_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin (d + 1)))), v o ∈ simplexT p := by
      rintro (_ | j) _
      · exact intCast_simplexTApexInt_mem_simplexT p
      · exact pi_single_one_mem_simplexT p j
    have hx_eq : ∑ o : Option (Fin (d + 1)), w o • v o = x := by
      rw [Fintype.sum_option]
      funext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, v,
          Option.elim'_none, Option.elim'_some, intCast_apply, simplexTApexInt_last,
          Int.cast_one, mul_one, hxl]
        have hsum_last :
            ∑ j : Fin (d + 1), c j * Pi.single (M := fun _ ↦ ℝ) j 1 (Fin.last d) =
              c (Fin.last d) := by
          rw [Finset.sum_eq_single (Fin.last d)]
          · simp
          · intro j _ hj
            simp [Pi.single_eq_of_ne (Ne.symm hj)]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        rw [hsum_last, add_comm]
      · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, v,
          Option.elim'_none, Option.elim'_some, intCast_apply, simplexTApexInt_castSucc,
          Int.cast_natCast, hxi i]
        have hsum_i : ∑ j : Fin (d + 1), c j * Pi.single (M := fun _ ↦ ℝ) j 1 i.castSucc =
            c i.castSucc := by
          rw [Finset.sum_eq_single i.castSucc]
          · simp
          · intro j _ hj
            simp [Pi.single_eq_of_ne (Ne.symm hj)]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
        rw [hsum_i, add_comm]
    rw [← hx_eq]
    exact (simplexT_convex p).sum_mem hw₀ hw₁ hv_mem

end Membership

section ExtremeAndWidth

private lemma exists_pos_of_ne_zero {d : ℕ} {p : Fin d → ℕ} (hp : p ≠ 0) :
    ∃ i₀ : Fin d, 0 < p i₀ := by
  by_contra h0
  push Not at h0
  exact hp (funext fun i ↦ Nat.eq_zero_of_le_zero (h0 i))

private lemma pi_single_castSucc_mem_extremePoints {d : ℕ} (p : Fin d → ℕ) (i : Fin d) :
    Pi.single i.castSucc (1 : ℝ) ∈ (simplexT p).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨pi_single_one_mem_simplexT p i.castSucc, fun a ha b hb hab ↦ ?_⟩
  rcases hab with ⟨u, v, hu, hv, huv, hconv⟩
  rcases (mem_simplexT_iff p a).mp ha with ⟨ca, ta, hca, hta, hsuma, hai, hal⟩
  rcases (mem_simplexT_iff p b).mp hb with ⟨cb, tb, hcb, htb, hsumb, hbi, hbl⟩
  have hcomb_i : u * a i.castSucc + v * b i.castSucc = 1 := by
    have := congrFun hconv i.castSucc
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] using this
  have hcomb_l : u * a (Fin.last d) + v * b (Fin.last d) = 0 := by
    have := congrFun hconv (Fin.last d)
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm] using this
  have hca_eq : a i.castSucc - (p i : ℝ) * a (Fin.last d) =
      ca i.castSucc - (p i : ℝ) * ca (Fin.last d) := by
    rw [hai i, hal]; ring
  have hcb_eq : b i.castSucc - (p i : ℝ) * b (Fin.last d) =
      cb i.castSucc - (p i : ℝ) * cb (Fin.last d) := by
    rw [hbi i, hbl]; ring
  have hca_le : ca i.castSucc ≤ 1 := by
    have h0 : 0 ≤ ta := hta
    have h1 := Finset.single_le_sum (fun j _ ↦ hca j) (Finset.mem_univ i.castSucc)
    linarith
  have hcb_le : cb i.castSucc ≤ 1 := by
    have h0 : 0 ≤ tb := htb
    have h1 := Finset.single_le_sum (fun j _ ↦ hcb j) (Finset.mem_univ i.castSucc)
    linarith
  have hcl_a : 0 ≤ (p i : ℝ) * ca (Fin.last d) := mul_nonneg (Nat.cast_nonneg _) (hca _)
  have hcl_b : 0 ≤ (p i : ℝ) * cb (Fin.last d) := mul_nonneg (Nat.cast_nonneg _) (hcb _)
  have hL_a : a i.castSucc - (p i : ℝ) * a (Fin.last d) ≤ 1 := by linarith
  have hL_b : b i.castSucc - (p i : ℝ) * b (Fin.last d) ≤ 1 := by linarith
  have hL_eq : u * (a i.castSucc - (p i : ℝ) * a (Fin.last d)) +
      v * (b i.castSucc - (p i : ℝ) * b (Fin.last d)) = 1 := by
    calc u * (a i.castSucc - (p i : ℝ) * a (Fin.last d)) +
          v * (b i.castSucc - (p i : ℝ) * b (Fin.last d))
        = (u * a i.castSucc + v * b i.castSucc) -
            (p i : ℝ) * (u * a (Fin.last d) + v * b (Fin.last d)) := by ring
      _ = 1 - (p i : ℝ) * 0 := by rw [hcomb_i, hcomb_l]
      _ = 1 := by ring
  have ha_eq : a i.castSucc - (p i : ℝ) * a (Fin.last d) = 1 := by nlinarith
  have hca_le1 : ca i.castSucc ≤ 1 - ta - ca (Fin.last d) := by
    have h2 : ca i.castSucc + ca (Fin.last d) ≤ ∑ j : Fin (d + 1), ca j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc)]
      exact add_le_add le_rfl (Finset.single_le_sum (fun j _ ↦ hca j)
        (Finset.mem_erase.mpr ⟨(Fin.castSucc_ne_last i).symm, Finset.mem_univ _⟩))
    linarith
  have hca_i : ca i.castSucc = 1 := by linarith [hca (Fin.last d), hta]
  have hta0 : ta = 0 := by linarith [hca (Fin.last d)]
  have hca_ne : ∀ j : Fin (d + 1), j ≠ i.castSucc → ca j = 0 := fun j hj ↦ by
    have hsum_j : ca i.castSucc + ca j ≤ ∑ k : Fin (d + 1), ca k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc)]
      exact add_le_add le_rfl (Finset.single_le_sum (fun k _ ↦ hca k)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
    linarith [hca j]
  funext k
  refine Fin.lastCases ?_ (fun i' ↦ ?_) k
  · have hne : Fin.last d ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simp [hal, hta0, hca_ne (Fin.last d) hne]
  · by_cases hii : i' = i
    · rw [hii]
      simp [hai i, hca_i, hta0]
    · have hne : i'.castSucc ≠ i.castSucc := fun h ↦ hii (Fin.castSucc_inj.mp h)
      simp [hai i', hta0, hca_ne i'.castSucc hne, Pi.single_eq_of_ne hne]

private lemma pi_single_last_mem_extremePoints {d : ℕ} (p : Fin d → ℕ) :
    Pi.single (Fin.last d) (1 : ℝ) ∈ (simplexT p).extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨pi_single_one_mem_simplexT p (Fin.last d), fun a ha b hb hab ↦ ?_⟩
  rcases hab with ⟨u, v, hu, hv, huv, hconv⟩
  rcases (mem_simplexT_iff p a).mp ha with ⟨ca, ta, hca, hta, hsuma, hai, hal⟩
  rcases (mem_simplexT_iff p b).mp hb with ⟨cb, tb, hcb, htb, hsumb, hbi, hbl⟩
  have hca_all : ∀ i : Fin d, 0 ≤ a i.castSucc := fun i ↦ by
    rw [hai i]; exact add_nonneg (hca i.castSucc) (mul_nonneg hta (Nat.cast_nonneg _))
  have hcb_all : ∀ i : Fin d, 0 ≤ b i.castSucc := fun i ↦ by
    rw [hbi i]; exact add_nonneg (hcb i.castSucc) (mul_nonneg htb (Nat.cast_nonneg _))
  have ha_i0 : ∀ i : Fin d, a i.castSucc = 0 := fun i ↦ by
    have hi := congrFun hconv i.castSucc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i)] at hi
    nlinarith [hca_all i, hcb_all i]
  have hsum_cast : ∑ i : Fin d, ca i.castSucc = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi := hai i
    have h0 := ha_i0 i
    have htp : 0 ≤ ta * (p i : ℝ) := mul_nonneg hta (Nat.cast_nonneg _)
    linarith [hca i.castSucc]
  have hsplit : ∑ j : Fin (d + 1), ca j = ∑ i : Fin d, ca i.castSucc + ca (Fin.last d) :=
    Fin.sum_univ_castSucc ca
  have ha_l : a (Fin.last d) = 1 := by linarith [hsuma, hsplit, hsum_cast, hal]
  funext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [ha_l]
  · simp [ha_i0 i]

private lemma intCast_simplexTApexInt_mem_extremePoints {d : ℕ} {p : Fin d → ℕ} (hp : p ≠ 0) :
    intCast (simplexTApexInt p) ∈ (simplexT p).extremePoints ℝ := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_ne_zero hp
  have hi₀R : (0 : ℝ) < p i₀ := Nat.cast_pos.mpr hi₀
  rw [mem_extremePoints_iff_left]
  refine ⟨intCast_simplexTApexInt_mem_simplexT p, fun a ha b hb hab ↦ ?_⟩
  rcases hab with ⟨u, v, hu, hv, huv, hconv⟩
  rcases (mem_simplexT_iff p a).mp ha with ⟨ca, ta, hca, hta, hsuma, hai, hal⟩
  rcases (mem_simplexT_iff p b).mp hb with ⟨cb, tb, hcb, htb, hsumb, hbi, hbl⟩
  have hle_sum : ∀ (c : Fin (d + 1) → ℝ) (t : ℝ),
      (∀ j, 0 ≤ c j) → 0 ≤ t → ∑ j, c j + t = 1 →
      c (Fin.last d) + c i₀.castSucc + t * (1 + (p i₀ : ℝ)) ≤ 1 + (p i₀ : ℝ) := by
    intro c t hc ht hsum
    have hci_le : c (Fin.last d) + c i₀.castSucc ≤ 1 - t := by
      have h2 : c (Fin.last d) + c i₀.castSucc ≤ ∑ j : Fin (d + 1), c j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d))]
        exact add_le_add le_rfl (Finset.single_le_sum (fun j _ ↦ hc j)
          (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i₀, Finset.mem_univ _⟩))
      linarith
    have htle : t ≤ 1 := by
      have h0 : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ ↦ hc j
      linarith
    nlinarith
  have hLa : a (Fin.last d) + a i₀.castSucc ≤ 1 + (p i₀ : ℝ) := by
    linarith [hle_sum ca ta hca hta hsuma, hai i₀, hal]
  have hLb : b (Fin.last d) + b i₀.castSucc ≤ 1 + (p i₀ : ℝ) := by
    linarith [hle_sum cb tb hcb htb hsumb, hbi i₀, hbl]
  have hLconv :
      u * (a (Fin.last d) + a i₀.castSucc) + v * (b (Fin.last d) + b i₀.castSucc) =
        1 + (p i₀ : ℝ) := by
    have hl := congrFun hconv (Fin.last d)
    have hi := congrFun hconv i₀.castSucc
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, intCast_apply, simplexTApexInt_last,
      Int.cast_one, simplexTApexInt_castSucc, Int.cast_natCast] at hl hi
    linarith
  have hLa_eq : a (Fin.last d) + a i₀.castSucc = 1 + (p i₀ : ℝ) := by nlinarith
  have hca_sum : ca (Fin.last d) + ca i₀.castSucc ≤ 1 - ta := by
    have h2 : ca (Fin.last d) + ca i₀.castSucc ≤ ∑ j : Fin (d + 1), ca j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last d))]
      exact add_le_add le_rfl (Finset.single_le_sum (fun j _ ↦ hca j)
        (Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i₀, Finset.mem_univ _⟩))
    linarith
  have hta1 : ta = 1 := by
    have h1 : 1 - ta + ta * (1 + (p i₀ : ℝ)) ≥ 1 + (p i₀ : ℝ) := by
      linarith [hai i₀, hal]
    have htle : ta ≤ 1 := by
      have h0 : 0 ≤ ∑ j, ca j := Finset.sum_nonneg fun j _ ↦ hca j
      linarith
    nlinarith
  have hca0 : ∀ j : Fin (d + 1), ca j = 0 := fun j ↦ by
    have := Finset.single_le_sum (fun k _ ↦ hca k) (Finset.mem_univ j)
    linarith [hca j]
  funext k
  refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · simp [hal, hta1, hca0, intCast_apply]
  · simp [hai i, hta1, hca0, intCast_apply]

/-- Extreme points of `Papers.arxiv_2209_00712.simplexT` when $p = 0$. -/
theorem extremePoints_simplexT_zero {d : ℕ} :
    (simplexT (0 : Fin d → ℕ)).extremePoints ℝ =
      Set.range fun j : Fin (d + 1) ↦ Pi.single j (1 : ℝ) := by
  have hset : simplexT (0 : Fin d → ℕ) =
      convexHull ℝ (Set.range fun j : Fin (d + 1) ↦ Pi.single j (1 : ℝ)) := by
    rw [simplexT_eq_convexHull_insert]
    congr 1
    refine Set.insert_eq_of_mem ⟨Fin.last d, ?_⟩
    funext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [intCast_apply]
    · simp [intCast_apply]
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rw [hset] at hx
    exact extremePoints_convexHull_subset hx
  · rintro _ ⟨j, rfl⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · exact pi_single_last_mem_extremePoints 0
    · exact pi_single_castSucc_mem_extremePoints 0 i

/-- Extreme points of `Papers.arxiv_2209_00712.simplexT` when $p \neq 0$: every generating vertex
is extreme. -/
theorem extremePoints_simplexT_of_ne_zero {d : ℕ} {p : Fin d → ℕ} (hp : p ≠ 0) :
    (simplexT p).extremePoints ℝ =
      intCast '' (simplexTVertexInt p : Set (Fin (d + 1) → ℤ)) := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
  · rw [simplexT_def] at hx
    exact extremePoints_convexHull_subset hx
  rintro x ⟨v, hv, rfl⟩
  rw [Finset.mem_coe, mem_simplexTVertexInt_iff] at hv
  rcases hv with rfl | ⟨j, rfl⟩
  · exact intCast_simplexTApexInt_mem_extremePoints hp
  · have hcast : intCast (Pi.single j (1 : ℤ)) = Pi.single j (1 : ℝ) := by
      funext k; by_cases h : k = j <;> simp [intCast_apply, h]
    rw [hcast]
    exact Fin.lastCases (pi_single_last_mem_extremePoints p)
      (fun i ↦ pi_single_castSucc_mem_extremePoints p i) j

end ExtremeAndWidth

section WidthEmptinessAndEdges

/-- Lattice width of `Papers.arxiv_2209_00712.simplexT 0` is $0$. -/
theorem latticeWidth_simplexT_zero {d : ℕ} : latticeWidth (simplexT (0 : Fin d → ℕ)) = 0 := by
  refine le_antisymm ?_ (latticeWidth_nonneg (simplexT_isBounded 0))
  have hne : (fun _ : Fin (d + 1) ↦ (1 : ℤ)) ≠ 0 := fun h0 ↦ by
    have := congrFun h0 0; simp at this
  refine (latticeWidth_le (simplexT_isBounded 0) hne).trans ?_
  have hle : dirLatticeWidth (fun _ : Fin (d + 1) ↦ (1 : ℤ)) (simplexT (0 : Fin d → ℕ)) ≤
      ((0 : ℤ) : ℝ) := by
    rw [dirLatticeWidth_simplexT_le_iff]
    refine ⟨fun j k ↦ by simp, fun j ↦ ?_, fun k ↦ ?_⟩ <;> simp [simplexTApexDot_def]
  simpa using hle

/-- Every simplex $T_{p_1 \dots p_d}$ with $p \neq 0$ has lattice width $1$. -/
theorem latticeWidth_simplexT_eq_one {d : ℕ} {p : Fin d → ℕ} (hp : p ≠ 0) :
    latticeWidth (simplexT p) = 1 := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_ne_zero hp
  refine le_antisymm ?_ ?_
  · let e : Fin (d + 1) → ℤ := Pi.single (Fin.last d) 1
    have he : e ≠ 0 := fun h0 ↦ by
      have := congrFun h0 (Fin.last d); simp [e] at this
    refine (latticeWidth_le (simplexT_isBounded p) he).trans ?_
    have hle : dirLatticeWidth e (simplexT p) ≤ ((1 : ℤ) : ℝ) := by
      rw [dirLatticeWidth_simplexT_le_iff]
      have hadot : simplexTApexDot p e = 1 := by
        simp [simplexTApexDot_def, e]
      refine ⟨fun j k ↦ ?_, fun j ↦ ?_, fun k ↦ ?_⟩
      · by_cases hj : j = Fin.last d <;> by_cases hk : k = Fin.last d <;> simp [e, hj, hk]
      · rw [hadot]; by_cases hj : j = Fin.last d <;> simp [e, hj]
      · rw [hadot]; by_cases hk : k = Fin.last d <;> simp [e, hk]
    simpa using hle
  · rw [le_latticeWidth_iff (simplexT_isBounded p)]
    intro h hh
    obtain ⟨n, hn⟩ := dirLatticeWidth_eq_natCast_of_isLatticePolytope h
      (simplexT_isLatticePolytope p) (simplexT_nonempty p)
    rw [hn]
    have hn_ne : n ≠ 0 := by
      intro hn0
      rw [hn0, Nat.cast_zero] at hn
      have hle0 : dirLatticeWidth h (simplexT p) ≤ ((0 : ℤ) : ℝ) := by rw [hn]; norm_num
      rw [dirLatticeWidth_simplexT_le_iff] at hle0
      have hconst : ∀ j : Fin (d + 1), h j = h (Fin.last d) := fun j ↦ by
        have h1 := hle0.1 j (Fin.last d)
        have h2 := hle0.1 (Fin.last d) j
        omega
      have ha_eq : simplexTApexDot p h = h (Fin.last d) := by
        have h1 := hle0.2.1 (Fin.last d)
        have h2 := hle0.2.2 (Fin.last d)
        omega
      have hmul0 : h (Fin.last d) * ∑ i : Fin d, (p i : ℤ) = 0 := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin d, h (Fin.last d) * (p i : ℤ)
            = ∑ i : Fin d, h i.castSucc * (p i : ℤ) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hconst i.castSucc]
          _ = simplexTApexDot p h - h (Fin.last d) := by rw [simplexTApexDot_def]; ring
          _ = 0 := by rw [ha_eq, sub_self]
      have hsum_pos : (0 : ℤ) < ∑ i : Fin d, (p i : ℤ) := by
        have h1 : (p i₀ : ℤ) ≤ ∑ i : Fin d, (p i : ℤ) :=
          Finset.single_le_sum (fun i _ ↦ Int.natCast_nonneg _) (Finset.mem_univ i₀)
        omega
      rcases mul_eq_zero.mp hmul0 with h0 | hsum0
      · exact hh (funext fun j ↦ (hconst j).trans h0)
      · omega
    exact_mod_cast Nat.pos_of_ne_zero hn_ne

/-- `Papers.arxiv_2209_00712.simplexT 0` is an empty lattice polytope even though
`Finset.univ.gcd 0 = 0 ≠ 1`. -/
theorem isEmptyLatticePolytope_simplexT_zero {d : ℕ} :
    IsEmptyLatticePolytope (simplexT (0 : Fin d → ℕ)) := by
  rw [isEmptyLatticePolytope_iff]
  refine ⟨simplexT_isLatticePolytope 0, fun z hz ↦ ?_⟩
  rcases (mem_simplexT_iff 0 (intCast z)).mp hz with ⟨c, t, hc, ht, hsum, hxi, hxl⟩
  have hsum_z : ∑ k : Fin (d + 1), z k = 1 := by
    have hsumR : ∑ k : Fin (d + 1), (z k : ℝ) = 1 := by
      rw [Fin.sum_univ_castSucc]
      simp only [intCast_apply] at hxi hxl
      have hi : ∀ i : Fin d, (z i.castSucc : ℝ) = c i.castSucc := fun i ↦ by simpa using hxi i
      simp_rw [hi, hxl]
      rw [Fin.sum_univ_castSucc] at hsum
      linarith
    exact_mod_cast hsumR
  have hz0 : ∀ k : Fin (d + 1), 0 ≤ z k := fun k ↦ by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · have : (z (Fin.last d) : ℝ) = c (Fin.last d) + t := by simpa [intCast_apply] using hxl
      exact_mod_cast (show (0 : ℝ) ≤ z (Fin.last d) by linarith [hc (Fin.last d)])
    · have : (z i.castSucc : ℝ) = c i.castSucc := by simpa [intCast_apply] using hxi i
      exact_mod_cast (show (0 : ℝ) ≤ z i.castSucc by linarith [hc i.castSucc])
  have hex : ∃ j : Fin (d + 1), z j = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ j : Fin (d + 1), z j = 0 := fun j ↦ by
      have := Finset.single_le_sum (fun k _ ↦ hz0 k) (Finset.mem_univ j)
      have := hz0 j
      have := hnone j
      omega
    simp [hall0] at hsum_z
  rcases hex with ⟨j, hj⟩
  have hj_single : intCast z = Pi.single j (1 : ℝ) := by
    funext k
    by_cases hkj : k = j
    · subst hkj; simp [intCast_apply, hj]
    · simp only [Pi.single_eq_of_ne hkj, intCast_apply, Int.cast_eq_zero]
      have := Finset.add_sum_erase (s := Finset.univ) (f := z) (a := j) (Finset.mem_univ j)
      have := Finset.single_le_sum (fun m _ ↦ hz0 m)
        (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩)
      have := hz0 k
      omega
  rw [hj_single, extremePoints_simplexT_zero]
  exact ⟨j, rfl⟩

/-- When $p \neq 0$, `Papers.arxiv_2209_00712.simplexT p` is an empty lattice polytope if and
only if $\gcd(p_1, \dots, p_d) = 1$. -/
theorem isEmptyLatticePolytope_simplexT_iff {d : ℕ} {p : Fin d → ℕ} (hp : p ≠ 0) :
    IsEmptyLatticePolytope (simplexT p) ↔ Finset.univ.gcd p = 1 := by
  obtain ⟨i₀, hi₀⟩ := exists_pos_of_ne_zero hp
  rw [isEmptyLatticePolytope_iff]
  constructor
  · rintro ⟨_, hemp⟩
    by_contra hgcd_ne
    let g : ℕ := Finset.univ.gcd p
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun hg0 ↦ by
      have hd := Finset.gcd_dvd (f := p) (Finset.mem_univ i₀)
      change g ∣ p i₀ at hd
      rw [hg0, zero_dvd_iff] at hd
      omega
    have hg2 : 2 ≤ g := by omega
    let z : Fin (d + 1) → ℤ := Fin.snoc (fun i : Fin d ↦ ((p i / g : ℕ) : ℤ)) 1
    have hz_mem : intCast z ∈ simplexT p := by
      rw [mem_simplexT_iff]
      refine ⟨Pi.single (Fin.last d) (1 - (1 : ℝ) / g), (1 : ℝ) / g, fun j ↦ ?_,
        by positivity, ?_, fun i ↦ ?_, ?_⟩
      · by_cases h : j = Fin.last d
        · subst h; simp only [Pi.single_eq_same, sub_nonneg]
          exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ g)) (Nat.cast_nonneg g)
        · simp [Pi.single_eq_of_ne h]
      · simp
      · have hdvd : g ∣ p i := Finset.gcd_dvd (Finset.mem_univ i)
        have hmul : ((p i / g : ℕ) : ℝ) * g = (p i : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
        simp only [intCast_apply, z, Fin.snoc_castSucc, Int.cast_natCast,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last i), zero_add]
        rw [← hmul]
        field_simp
      · simp [intCast_apply, z]
    have hz_ext := hemp z hz_mem
    rw [extremePoints_simplexT_of_ne_zero hp] at hz_ext
    rcases hz_ext with ⟨w, hw, hzw⟩
    have hzw' : w = z := intCast_injective hzw
    subst hzw'
    rw [Finset.mem_coe, mem_simplexTVertexInt_iff] at hw
    rcases hw with hza | ⟨j, hzj⟩
    · have hi := congrFun hza i₀.castSucc
      simp only [z, Fin.snoc_castSucc, simplexTApexInt_castSucc] at hi
      have hdiv_lt : p i₀ / g < p i₀ := Nat.div_lt_self hi₀ hg2
      omega
    · have hl := congrFun hzj (Fin.last d)
      have hj_eq : j = Fin.last d := by
        by_contra hne
        simp [z, Pi.single_eq_of_ne (Ne.symm hne)] at hl
      subst hj_eq
      have hi := congrFun hzj i₀.castSucc
      simp only [z, Fin.snoc_castSucc, Pi.single_eq_of_ne (Fin.castSucc_ne_last i₀)] at hi
      have hdiv_pos : 1 ≤ p i₀ / g :=
        Nat.div_pos (Nat.le_of_dvd hi₀ (Finset.gcd_dvd (Finset.mem_univ i₀))) hg_pos
      omega
  · intro hgcd
    refine ⟨simplexT_isLatticePolytope p, fun z hz ↦ ?_⟩
    rcases (mem_simplexT_iff p (intCast z)).mp hz with ⟨c, t, hc, ht, hsum, hxi, hxl⟩
    have hxl' : (z (Fin.last d) : ℝ) = c (Fin.last d) + t := by simpa [intCast_apply] using hxl
    have hxi' : ∀ i : Fin d, (z i.castSucc : ℝ) = c i.castSucc + t * (p i : ℝ) := fun i ↦ by
      simpa [intCast_apply] using hxi i
    have hzl0 : 0 ≤ z (Fin.last d) := by
      exact_mod_cast
        (show (0 : ℝ) ≤ (z (Fin.last d) : ℝ) by rw [hxl']; linarith [hc (Fin.last d)])
    have hzl1 : z (Fin.last d) ≤ 1 := by
      have h0 : 0 ≤ ∑ j : Fin (d + 1), c j := Finset.sum_nonneg fun j _ ↦ hc j
      have hcl : c (Fin.last d) ≤ ∑ j : Fin (d + 1), c j :=
        Finset.single_le_sum (fun j _ ↦ hc j) (Finset.mem_univ _)
      have : (z (Fin.last d) : ℝ) ≤ 1 := by rw [hxl']; linarith
      exact_mod_cast this
    rcases (by omega : z (Fin.last d) = 0 ∨ z (Fin.last d) = 1) with h0 | h1
    · have hzlR : (z (Fin.last d) : ℝ) = 0 := by exact_mod_cast h0
      have hcl0 : c (Fin.last d) = 0 := by linarith [hc (Fin.last d)]
      have ht0 : t = 0 := by linarith [hc (Fin.last d)]
      have hsum_cast : ∑ i : Fin d, (z i.castSucc : ℝ) = 1 := by
        have hs : ∑ i : Fin d, c i.castSucc = 1 := by
          rw [Fin.sum_univ_castSucc] at hsum; linarith
        simpa [ht0] using hs.symm ▸
          (Finset.sum_congr rfl fun i _ ↦ by simpa [ht0] using hxi' i)
      have hz_i0 : ∀ i : Fin d, 0 ≤ z i.castSucc := fun i ↦ by
        have hi_eq : (z i.castSucc : ℝ) = c i.castSucc := by simpa [ht0] using hxi' i
        exact_mod_cast (hi_eq ▸ hc i.castSucc)
      have hsumZ : ∑ i : Fin d, z i.castSucc = 1 := by exact_mod_cast hsum_cast
      have hex_i : ∃ i : Fin d, z i.castSucc = 1 := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ i : Fin d, z i.castSucc = 0 := fun i ↦ by
          have := Finset.single_le_sum (fun k _ ↦ hz_i0 k) (Finset.mem_univ i)
          have := hz_i0 i; have := hnone i; omega
        simp [hall0] at hsumZ
      rcases hex_i with ⟨i, hi⟩
      have hze : intCast z = Pi.single i.castSucc (1 : ℝ) := by
        funext k
        refine Fin.lastCases ?_ (fun i' ↦ ?_) k
        · simp [intCast_apply, h0]
        · by_cases hii : i' = i
          · subst hii; simp [intCast_apply, hi]
          · simp only [Pi.single_eq_of_ne (fun h ↦ hii (Fin.castSucc_inj.mp h)), intCast_apply,
              Int.cast_eq_zero]
            have := Finset.add_sum_erase (s := Finset.univ) (f := fun j : Fin d ↦ z j.castSucc)
              (a := i) (Finset.mem_univ i)
            have := Finset.single_le_sum (fun k _ ↦ hz_i0 k)
              (Finset.mem_erase.mpr ⟨hii, Finset.mem_univ i'⟩)
            have := hz_i0 i'
            omega
      rw [hze, extremePoints_simplexT_of_ne_zero hp]
      exact ⟨Pi.single i.castSucc 1, pi_single_one_mem_simplexTVertexInt p i.castSucc, by
        funext k; by_cases h : k = i.castSucc <;> simp [intCast_apply, h]⟩
    · have hzlR : (z (Fin.last d) : ℝ) = 1 := by exact_mod_cast h1
      have hlt1 : c (Fin.last d) + t = 1 := by linarith
      have hci0 : ∀ i : Fin d, c i.castSucc = 0 := fun i ↦ by
        rw [Fin.sum_univ_castSucc] at hsum
        have hle := Finset.single_le_sum (fun j _ ↦ hc j.castSucc) (Finset.mem_univ i)
        linarith [hc i.castSucc]
      have hzi_eq : ∀ i : Fin d, (z i.castSucc : ℝ) = t * (p i : ℝ) := fun i ↦ by
        have := hxi' i
        simp only [hci0 i, zero_add] at this
        exact this
      have ht1 : t ≤ 1 := by linarith [hc (Fin.last d)]
      rcases ht.eq_or_lt with rfl | ht_pos
      · have hze : intCast z = Pi.single (Fin.last d) (1 : ℝ) := by
          funext k
          refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · simp [intCast_apply, h1]
          · have := hzi_eq i
            simp only [zero_mul, Int.cast_eq_zero] at this
            simp [intCast_apply, this]
        rw [hze, extremePoints_simplexT_of_ne_zero hp]
        exact ⟨Pi.single (Fin.last d) 1, pi_single_one_mem_simplexTVertexInt p (Fin.last d), by
          funext k; by_cases h : k = Fin.last d <;> simp [intCast_apply, h]⟩
      · rcases ht1.eq_or_lt with rfl | ht_lt1
        · have hza : intCast z = intCast (simplexTApexInt p) := by
            funext k
            refine Fin.lastCases ?_ (fun i ↦ ?_) k
            · simp [intCast_apply, h1]
            · have := hzi_eq i
              simp only [one_mul] at this
              have hz_int : z i.castSucc = (p i : ℤ) := by exact_mod_cast this
              simp [intCast_apply, hz_int]
          rw [hza, extremePoints_simplexT_of_ne_zero hp]
          exact ⟨simplexTApexInt p, simplexTApexInt_mem_simplexTVertexInt p, rfl⟩
        · exfalso
          let q : ℚ := (z i₀.castSucc : ℚ) / (p i₀ : ℚ)
          have hqR : (q : ℝ) = t := by
            push_cast [q]
            have hp0 : (p i₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi₀.ne'
            exact (div_eq_iff hp0).mpr (hzi_eq i₀)
          have hq0 : 0 < q := by exact_mod_cast (hqR ▸ ht_pos)
          have hq1 : q < 1 := by exact_mod_cast (hqR ▸ ht_lt1)
          have hden2 : 2 ≤ q.den := by
            by_contra hlt2
            have hd1 : q.den = 1 := by have := q.den_nz; omega
            have hq_int : q = (q.num : ℚ) := by rw [← Rat.num_div_den q, hd1]; simp
            have : (0 : ℤ) < q.num ∧ q.num < 1 := by
              constructor
              · exact_mod_cast (hq_int ▸ hq0)
              · exact_mod_cast (hq_int ▸ hq1)
            omega
          have hdvd : ∀ i : Fin d, q.den ∣ p i := fun i ↦ by
            have hq_eqR : ((z i.castSucc : ℚ) : ℝ) = ((q * (p i : ℚ) : ℚ) : ℝ) := by
              push_cast [hqR]
              exact hzi_eq i
            have hq_eq : (z i.castSucc : ℚ) = q * (p i : ℚ) := Rat.cast_injective hq_eqR
            have hcross : z i.castSucc * (q.den : ℤ) = q.num * (p i : ℤ) := by
              have := congrArg (· * (q.den : ℚ)) hq_eq
              rw [mul_assoc, mul_comm (p i : ℚ) (q.den : ℚ), ← mul_assoc,
                Rat.mul_den_eq_num] at this
              exact_mod_cast this
            have hdvdZ : (q.den : ℤ) ∣ q.num * (p i : ℤ) :=
              ⟨z i.castSucc, by rw [← hcross, mul_comm]⟩
            have hdvdN : q.den ∣ q.num.natAbs * p i := by
              have h1 := Int.natAbs_dvd_natAbs.mpr hdvdZ
              rwa [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at h1
            exact q.reduced.symm.dvd_of_dvd_mul_left hdvdN
          have hdvd1 : q.den ∣ 1 := hgcd ▸ Finset.dvd_gcd fun i _ ↦ hdvd i
          have : q.den = 1 := Nat.eq_one_of_dvd_one hdvd1
          omega

/-- Lattice length of any edge connecting two distinct standard basis vertices $e_j, e_k$ is $1$.
-/
theorem latticeSegmentLength_pi_single_eq_one {d : ℕ} {j k : Fin (d + 1)} (hjk : j ≠ k) :
    latticeSegmentLength (Pi.single j (1 : ℤ)) (Pi.single k (1 : ℤ)) = 1 := by
  rw [← isPrimitiveSegment_iff_latticeSegmentLength_eq_one,
    isPrimitiveSegment_iff_isPrimitiveVec_sub]
  exact IsPrimitiveVec.of_natAbs_apply_eq_one (i := k) (by simp [Pi.single_eq_of_ne hjk.symm])

/-- Lattice length of any edge $[e_i, (p_1, \dots, p_d, 1)]$ for $i < d$ is $1$. -/
theorem latticeSegmentLength_pi_single_castSucc_apex {d : ℕ} (p : Fin d → ℕ) (i : Fin d) :
    latticeSegmentLength (Pi.single i.castSucc (1 : ℤ)) (simplexTApexInt p) = 1 := by
  rw [← isPrimitiveSegment_iff_latticeSegmentLength_eq_one,
    isPrimitiveSegment_iff_isPrimitiveVec_sub]
  exact IsPrimitiveVec.of_apply_eq_one (i := Fin.last d) (by simp)

/-- Lattice length of the edge $[e_{d+1}, (p_1, \dots, p_d, 1)]$ equals $\gcd(p_1, \dots, p_d)$.
-/
theorem latticeSegmentLength_pi_single_last_apex {d : ℕ} (p : Fin d → ℕ) :
    latticeSegmentLength (Pi.single (Fin.last d) (1 : ℤ)) (simplexTApexInt p) =
      Finset.univ.gcd p := by
  rw [latticeSegmentLength_eq_gcd]
  have hfn : (fun j : Fin (d + 1) ↦
      (simplexTApexInt p j - Pi.single (M := fun _ ↦ ℤ) (Fin.last d) 1 j).natAbs) =
      Fin.snoc p 0 := by
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp
    · simp
  rw [hfn]
  have heq : (Finset.univ : Finset (Fin (d + 1))).gcd (Fin.snoc p 0) =
      (insert (Fin.last d) (Finset.univ.image Fin.castSucc)).gcd (Fin.snoc p 0) := by
    congr 1
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    exact Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) j
  rw [heq, Finset.gcd_insert, Fin.snoc_last, gcd_zero_left, Finset.gcd_image, normalize_eq]
  exact Finset.gcd_congr rfl fun i _ ↦ by simp

end WidthEmptinessAndEdges

end Papers.arxiv_2209_00712
