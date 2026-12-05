module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11545.HorizTrapCarrier
import Mathlib.Tactic

/-!
# Equilateral Triangle Tilings: Boundary Slopes and Horizontal Level Counting

Proves boundary slope constraints and the levelwise vertex-vs-side alternation cardinality identity
`oblique_tiling_card_y_eq_card_y_add_side` used in the proof of Lemma `e:trcondition` from
`arXiv:2201.11545` under standard Lean axioms.

## Source correspondence

- Vertex and horizontal-side alternation on interior horizontal segments (`main.tex:1402-1407`).
-/

namespace Papers.arxiv_2201_11545

public section

private def IsAffineFn (f : ℝ → ℝ) : Prop := ∃ a m : ℝ, ∀ y, f y = a + m * y

private lemma isAffineFn_leftA (TΩ : HorizTrapOrTri) : IsAffineFn TΩ.leftA :=
  ⟨TΩ.xBotL - TΩ.yBot * ((TΩ.xTopL - TΩ.xBotL) / (TΩ.yTop - TΩ.yBot)),
    ((TΩ.xTopL - TΩ.xBotL) / (TΩ.yTop - TΩ.yBot)) * (Real.sqrt 3 / 2) - 1 / 2, fun _ ↦ by
      simp only [HorizTrapOrTri.leftA_def, HorizTrapOrTri.leftX_def]; ring⟩

private lemma isAffineFn_rightA (TΩ : HorizTrapOrTri) : IsAffineFn TΩ.rightA :=
  ⟨TΩ.xBotR - TΩ.yBot * ((TΩ.xTopR - TΩ.xBotR) / (TΩ.yTop - TΩ.yBot)),
    ((TΩ.xTopR - TΩ.xBotR) / (TΩ.yTop - TΩ.yBot)) * (Real.sqrt 3 / 2) - 1 / 2, fun _ ↦ by
      simp only [HorizTrapOrTri.rightA_def, HorizTrapOrTri.rightX_def]; ring⟩

private lemma affine_eq_of_two {f g : ℝ → ℝ} (hf : IsAffineFn f) (hg : IsAffineFn g)
    {y₁ y₂ : ℝ} (hne : y₁ ≠ y₂) (h1 : f y₁ = g y₁) (h2 : f y₂ = g y₂) : f = g := by
  rcases hf with ⟨a₁, m₁, hf⟩; rcases hg with ⟨a₂, m₂, hg⟩
  have e1 : a₁ + m₁ * y₁ = a₂ + m₂ * y₁ := by rw [← hf, ← hg, h1]
  have e2 : a₁ + m₁ * y₂ = a₂ + m₂ * y₂ := by rw [← hf, ← hg, h2]
  have hm : m₁ = m₂ := sub_eq_zero.mp ((mul_eq_zero.mp (show (m₁ - m₂) * (y₁ - y₂) = 0 by
    linear_combination e1 - e2)).resolve_right (sub_ne_zero.mpr hne))
  exact funext fun y ↦ by
    rw [hf, hg, hm, show a₁ = a₂ by rw [hm] at e1; linarith]

private lemma exists_inf_of_forall_mem {α : Type*} {s : Finset α} {R : α → ℕ → Prop}
    (h : ∀ k, ∃ a ∈ s, R a k) : ∃ a ∈ s, {k : ℕ | R a k}.Infinite := by
  classical choose a ha hR using h
  obtain ⟨a₀, hinf⟩ := Finite.exists_infinite_fiber (fun k ↦ (⟨a k, ha k⟩ : s))
  exact ⟨a₀.1, a₀.2, (Set.infinite_coe_iff.mp hinf).mono fun k hk ↦ by
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff] at hk; exact hk ▸ hR k⟩

private lemma div_nat_pos_lt {c : ℝ} (hc : 0 < c) (k : ℕ) :
    0 < c / (k + 2 : ℝ) ∧ c / (k + 2 : ℝ) < c := ⟨by positivity, div_lt_self hc (by linarith)⟩

private lemma bdry_slope_of_ext {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling Ω tiles)
    {bMin bMax : ℝ} (hB : bMin < bMax) {xFn : ℝ → ℝ} (hx_aff : IsAffineFn xFn)
    (hx_in : ∀ b, bMin < b → b < bMax → obliqueEquiv (xFn b, b) ∈ Ω) {s : ℝ}
    (hs : s = 1 ∨ s = -1)
    (hx_ext : ∀ T ∈ tiles, ∀ a b, (a, b) ∈ T.coordsSet → s * xFn b ≤ s * a) :
    (∃ c, ∀ b, xFn b = c) ∨ (∃ c, ∀ b, xFn b = c - b) := by
  classical obtain ⟨hcov, _⟩ := (isEquilateralTiling_def Ω tiles).mp htil
  let bk : ℕ → ℝ := fun k ↦ bMin + (bMax - bMin) / (k + 2 : ℝ)
  have hbk_ne {k₁ k₂ : ℕ} (hlt : k₁ < k₂) (heq : bk k₁ = bk k₂) : False := by
    have hlt' : (k₁ + 2 : ℝ) < k₂ + 2 := by exact_mod_cast Nat.add_lt_add_right hlt 2
    have hdiv := div_lt_div_of_pos_left (sub_pos.mpr hB) (by positivity) hlt'
    dsimp [bk] at heq; linarith
  obtain ⟨T₀, hT₀, hinf⟩ := exists_inf_of_forall_mem fun k ↦ by
    have hpos := div_nat_pos_lt (sub_pos.mpr hB) k
    obtain ⟨T, hT, hpT⟩ := Set.mem_iUnion₂.mp (hcov.symm ▸ hx_in (bk k)
      (by dsimp [bk]; linarith) (by dsimp [bk]; linarith))
    exact ⟨T, hT, ObliqueTriangle.mem_toSet_oblique.mp hpT⟩
  obtain ⟨k₁, hk₁⟩ := hinf.nonempty; obtain ⟨k₂, hk₂, hlt⟩ := hinf.exists_gt k₁
  have hanti (heq : ∀ {b}, (xFn b, b) ∈ T₀.coordsSet → xFn b = T₀.x + T₀.y + T₀.side - b) :
      ∃ c, ∀ b, xFn b = c - b := ⟨T₀.x + T₀.y + T₀.side, congr_fun (affine_eq_of_two hx_aff
    ⟨T₀.x + T₀.y + T₀.side, -1, fun _ ↦ by ring⟩ (fun e ↦ hbk_ne hlt e) (heq hk₁) (heq hk₂))⟩
  have hconst (heq : ∀ {b}, (xFn b, b) ∈ T₀.coordsSet → xFn b = T₀.x) : ∃ c, ∀ b, xFn b = c :=
    ⟨T₀.x, congr_fun (affine_eq_of_two hx_aff ⟨T₀.x, 0, fun _ ↦ by ring⟩
      (fun e ↦ hbk_ne hlt e) (heq hk₁) (heq hk₂))⟩
  rcases hs with rfl | rfl <;> rcases lt_or_gt_of_ne T₀.side_ne_zero with hn | hp
  · refine Or.inr (hanti fun {b} hb ↦ ?_)
    rw [T₀.coordsSet_neg hn] at hb; dsimp only [Set.mem_ofPred_eq] at hb
    have hx := hx_ext T₀ hT₀ (T₀.x + T₀.y + T₀.side - b) b (by
      rw [T₀.coordsSet_neg hn]; dsimp only [Set.mem_ofPred_eq]
      exact ⟨by linarith [hb.2.2], hb.2.1, by linarith⟩)
    linarith
  · refine Or.inl (hconst fun {b} hb ↦ ?_)
    rw [T₀.coordsSet_pos hp] at hb; dsimp only [Set.mem_ofPred_eq] at hb
    have hx := hx_ext T₀ hT₀ T₀.x b (by
      rw [T₀.coordsSet_pos hp]; dsimp only [Set.mem_ofPred_eq]
      exact ⟨le_rfl, hb.2.1, by linarith [hb.2.2]⟩)
    linarith
  · refine Or.inl (hconst fun {b} hb ↦ ?_)
    rw [T₀.coordsSet_neg hn] at hb; dsimp only [Set.mem_ofPred_eq] at hb
    have hx := hx_ext T₀ hT₀ T₀.x b (by
      rw [T₀.coordsSet_neg hn]; dsimp only [Set.mem_ofPred_eq]
      exact ⟨le_rfl, hb.2.1, by linarith [hb.2.2]⟩)
    linarith
  · refine Or.inr (hanti fun {b} hb ↦ ?_)
    rw [T₀.coordsSet_pos hp] at hb; dsimp only [Set.mem_ofPred_eq] at hb
    have hx := hx_ext T₀ hT₀ (T₀.x + T₀.y + T₀.side - b) b (by
      rw [T₀.coordsSet_pos hp]; dsimp only [Set.mem_ofPred_eq]
      exact ⟨by linarith [hb.2.2], hb.2.1, by linarith⟩)
    linarith

private lemma trap_bdry_slopes {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling Ω tiles)
    {TΩ : HorizTrapOrTri} (hTΩ : TΩ.toSet = Ω) {bMin bMax : ℝ}
    (hBot : TΩ.yBot = Real.sqrt 3 * bMin / 2) (hTop : TΩ.yTop = Real.sqrt 3 * bMax / 2)
    (hB : bMin < bMax) :
    ((∃ cL, ∀ b, TΩ.leftA b = cL) ∨ (∃ cL, ∀ b, TΩ.leftA b = cL - b)) ∧
    ((∃ cR, ∀ b, TΩ.rightA b = cR) ∨ (∃ cR, ∀ b, TΩ.rightA b = cR - b)) := by
  refine ⟨bdry_slope_of_ext htil hB (isAffineFn_leftA TΩ) (fun b h1 h2 ↦ ?_) (Or.inl rfl)
    (fun T hT a b hab ↦ by
      simpa using (ObliqueTriangle.coords_mem_trap_bounds htil hTΩ hBot hTop hT hab).2.2.1),
    bdry_slope_of_ext htil hB (isAffineFn_rightA TΩ) (fun b h1 h2 ↦ ?_) (Or.inr rfl)
    (fun T hT a b hab ↦ by
      linarith [(ObliqueTriangle.coords_mem_trap_bounds htil hTΩ hBot hTop hT hab).2.2.2])⟩ <;>
    rw [← hTΩ, TΩ.mem_oblique_toSet_iff hBot hTop]
  · exact ⟨h1.le, h2.le, le_rfl, (TΩ.leftA_lt_rightA hBot hTop h1 h2).le⟩
  · exact ⟨h1.le, h2.le, (TΩ.leftA_lt_rightA hBot hTop h1 h2).le, le_rfl⟩

private lemma exists_pos_forall_finset {α : Type*} (s : Finset α) (P : α → ℝ → Prop)
    (hm : ∀ a ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → P a ε₂ → P a ε₁)
    (hex : ∀ a ∈ s, ∃ ε > 0, P a ε) : ∃ ε > 0, ∀ a ∈ s, P a ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h ↦ by simp at h⟩
  | insert a s _ ih =>
    obtain ⟨ε₁, h₁, ha⟩ := hex a (Finset.mem_insert_self a s)
    obtain ⟨ε₂, h₂, hs⟩ := ih fun b hb ↦ hex b (Finset.mem_insert_of_mem hb)
    exact ⟨min ε₁ ε₂, lt_min h₁ h₂, fun b hb ↦ (Finset.mem_insert.mp hb).elim
      (· ▸ hm a _ _ (lt_min h₁ h₂) (min_le_left _ _) ha)
      (fun h ↦ hm b _ _ (lt_min h₁ h₂) (min_le_right _ _) (hs b h))⟩

private noncomputable def indZ (P : Prop) : ℤ := by classical exact if P then 1 else 0
private lemma indZ_congr {P Q : Prop} (h : P ↔ Q) : indZ P = indZ Q := by classical simp [indZ, h]
private lemma indZ_eq_one {P : Prop} (h : P) : indZ P = 1 := by classical simp [indZ, h]
private lemma indZ_eq_zero {P : Prop} (h : ¬ P) : indZ P = 0 := by classical simp [indZ, h]
private lemma indZ_decide (b : Bool) : indZ (b = true) = if b then 1 else 0 := by
  cases b <;> simp [indZ]
private lemma indZ_decide_prop (P : Prop) [Decidable P] : indZ P = if decide P then 1 else 0 := by
  by_cases h : P <;> simp [indZ_eq_one, indZ_eq_zero, h]
private lemma sum_indZ_eq (s : Finset ℝ) (P : Prop) (v : ℝ) :
    (∑ x ∈ s, indZ (P ∧ x = v)) = indZ (P ∧ v ∈ s) := by
  classical
  by_cases hP : P <;> by_cases hv : v ∈ s <;> simp [indZ, hP, hv, Finset.sum_ite_eq']
private lemma sum_indZ_filter {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (∑ a ∈ s, indZ (P a)) = ((s.filter P).card : ℤ) := by
  rw [Finset.sum_congr rfl fun a _ ↦ indZ_decide_prop (P a)]; simp [Finset.sum_boole]

private noncomputable def nzGap (u v : ℝ) : ℝ := by
  classical exact if u = v then 1 else |u - v| / 4
private lemma nzGap_pos (u v : ℝ) : 0 < nzGap u v := by
  classical
  dsimp [nzGap]; split_ifs with h <;>
    [exact zero_lt_one; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)]
private lemma nzGap_bound {u v ε : ℝ} (hε : ε ≤ nzGap u v) (hne : u ≠ v) : 2 * ε < |u - v| := by
  classical
  have h : nzGap u v = |u - v| / 4 := ite_eq_right_iff.mpr (absurd · hne)
  linarith [abs_pos.mpr (sub_ne_zero.mpr hne)]

private def wedgeDirZ : Fin 6 → ℤ × ℤ := ![(1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1)]
private def wedgeWt : Fin 6 → ℤ := ![1, -2, 1, 1, -2, 1]
private lemma wedgeDirZ_bounds : ∀ j : Fin 6, (wedgeDirZ j).1 ≠ 0 ∧ |(wedgeDirZ j).1| ≤ 2 ∧
    (wedgeDirZ j).2 ≠ 0 ∧ |(wedgeDirZ j).2| ≤ 2 ∧ (wedgeDirZ j).1 + (wedgeDirZ j).2 ≠ 0 ∧
    |(wedgeDirZ j).1 + (wedgeDirZ j).2| ≤ 2 := by decide
private lemma wedge_omega_cases : ∀ k : Fin 5, (∑ j : Fin 6, wedgeWt j * (if match k with
    | 0 => true | 1 => decide (0 ≤ (wedgeDirZ j).1)
    | 2 => decide (0 ≤ (wedgeDirZ j).1 + (wedgeDirZ j).2) | 3 => decide ((wedgeDirZ j).1 ≤ 0)
    | 4 => decide ((wedgeDirZ j).1 + (wedgeDirZ j).2 ≤ 0) then 1 else 0)) = 0 := by decide
private lemma wedge_bool (pos a₁ e₁ a₂ e₂ a₃ e₃ : Bool)
    (h1 : !(a₁ && e₁)) (h2 : !(a₂ && e₂)) (h3 : !(a₃ && e₃)) (h123 : !(e₁ && e₂ && e₃)) :
    (∑ j : Fin 6, wedgeWt j * (if (a₁ || (e₁ && decide (if pos then 0 < (wedgeDirZ j).1
        else (wedgeDirZ j).1 < 0))) && (a₂ || (e₂ && decide (if pos then 0 < (wedgeDirZ j).2
        else (wedgeDirZ j).2 < 0))) && (a₃ || (e₃ && decide (if pos then
        (wedgeDirZ j).1 + (wedgeDirZ j).2 < 0 else 0 < (wedgeDirZ j).1 + (wedgeDirZ j).2)))
      then 1 else 0)) = (if e₂ && e₃ && a₁ then 1 else 0) +
      (if e₁ && e₂ && a₃ then 1 else 0) - 2 * (if e₁ && e₃ && a₂ then 1 else 0) := by
  revert pos a₁ e₁ a₂ e₂ a₃ e₃ h1 h2 h3 h123; decide

private lemma eps_bound_of_abs {ε : ℝ} {z : ℤ} (hε : 0 < ε) (hz2 : |z| ≤ 2) :
    -2 * ε ≤ ε * (z : ℝ) ∧ ε * (z : ℝ) ≤ 2 * ε := by
  have : (-2 : ℝ) ≤ z ∧ (z : ℝ) ≤ 2 := by exact_mod_cast abs_le.mp hz2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma ne_add_eps {u v ε : ℝ} {z : ℤ} (hε : 0 < ε) (hz0 : z ≠ 0) (hz2 : |z| ≤ 2)
    (hgap : u ≠ v → 2 * ε < |u - v|) : v + ε * (z : ℝ) ≠ u := fun heq ↦ by
  have huv : u ≠ v := fun h ↦ hz0 (by
    rw [h] at heq; exact_mod_cast (mul_eq_zero.mp (by linarith : ε * z = 0)).resolve_left hε.ne')
  have hg := hgap huv; have hb := eps_bound_of_abs hε hz2
  rcases lt_or_gt_of_ne huv with h | h <;>
    [rw [abs_of_neg (sub_neg.mpr h)] at hg; rw [abs_of_pos (sub_pos.mpr h)] at hg] <;> linarith

private lemma lt_add_eps_iff {u v ε : ℝ} {z : ℤ} (hε : 0 < ε) (hz2 : |z| ≤ 2)
    (hgap : u ≠ v → 2 * ε < |u - v|) :
    u < v + ε * (z : ℝ) ↔ (decide (u < v) || (decide (u = v) && decide (0 < z))) = true := by
  have hb := eps_bound_of_abs hε hz2; rcases lt_trichotomy u v with h | rfl | h <;>
    [simp [h, show u < v + ε * z by linarith [abs_of_neg (sub_neg.mpr h) ▸ hgap h.ne]]; simp [hε];
     simp [not_lt.mpr h.le, h.ne',
       show ¬ u < v + ε * z by linarith [abs_of_pos (sub_pos.mpr h) ▸ hgap h.ne']]]

private lemma add_eps_lt_iff {u v ε : ℝ} {z : ℤ} (hε : 0 < ε) (hz2 : |z| ≤ 2)
    (hgap : v ≠ u → 2 * ε < |v - u|) :
    u + ε * (z : ℝ) < v ↔ (decide (u < v) || (decide (u = v) && decide (z < 0))) = true := by
  have hb := eps_bound_of_abs hε hz2; rcases lt_trichotomy u v with h | rfl | h <;>
    [simp [h, show u + ε * z < v by linarith [abs_of_pos (sub_pos.mpr h) ▸ hgap h.ne']];
     simp [show ε * (z : ℝ) < 0 ↔ z < 0 by rw [mul_neg_iff]; simp [hε, hε.not_gt]];
     simp [not_lt.mpr h.le, h.ne',
       show ¬ u + ε * z < v by linarith [abs_of_neg (sub_neg.mpr h) ▸ hgap h.ne]]]

private lemma trap_wedge_omega_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))} {TΩ : HorizTrapOrTri}
    (hTΩ : TΩ.toSet = Ω) {bMin bMax h x₀ ε : ℝ}
    (hBot : TΩ.yBot = Real.sqrt 3 * bMin / 2) (hTop : TΩ.yTop = Real.sqrt 3 * bMax / 2)
    (hL_sl : (∃ cL, ∀ b, TΩ.leftA b = cL) ∨ (∃ cL, ∀ b, TΩ.leftA b = cL - b))
    (hR_sl : (∃ cR, ∀ b, TΩ.rightA b = cR) ∨ (∃ cR, ∀ b, TΩ.rightA b = cR - b))
    (hx₀_trap : bMin ≤ h ∧ h ≤ bMax ∧ TΩ.leftA h ≤ x₀ ∧ x₀ ≤ TΩ.rightA h)
    (hLR_lt : TΩ.leftA h < TΩ.rightA h) (hε : 0 < ε) (hε_y₁ : 2 * ε < h - bMin)
    (hε_y₂ : 2 * ε < bMax - h) (hε_L : TΩ.leftA h < x₀ → 2 * ε < x₀ - TΩ.leftA h)
    (hε_R : x₀ < TΩ.rightA h → 2 * ε < TΩ.rightA h - x₀) :
    ∑ j : Fin 6, wedgeWt j * indZ (obliqueEquiv
      (x₀ + ε * ((wedgeDirZ j).1 : ℝ), h + ε * ((wedgeDirZ j).2 : ℝ)) ∈ Ω) = 0 := by
  let pj : Fin 6 → ℝ × ℝ := fun j ↦ (x₀ + ε * (wedgeDirZ j).1, h + ε * (wedgeDirZ j).2)
  have hp_y (j) : bMin ≤ (pj j).2 ∧ (pj j).2 ≤ bMax := by
    have := eps_bound_of_abs hε (wedgeDirZ_bounds j).2.2.2.1; exact ⟨by linarith, by linarith⟩
  have hsum_eq (j : Fin 6) : (pj j).1 + (pj j).2 =
      x₀ + h + ε * (((wedgeDirZ j).1 + (wedgeDirZ j).2 : ℤ) : ℝ) := by
    dsimp [pj]; push_cast; ring
  have hL_ok (hL : TΩ.leftA h < x₀) (j) : TΩ.leftA (pj j).2 ≤ (pj j).1 := by
    have := eps_bound_of_abs hε (wedgeDirZ_bounds j).2.1; have := hε_L hL; have := hsum_eq j
    have := eps_bound_of_abs hε (wedgeDirZ_bounds j).2.2.2.2.2
    rcases hL_sl with ⟨_, hc⟩ | ⟨_, hc⟩ <;>
      [have := hc h; have := hc h] <;> rw [hc] <;> dsimp [pj] at * <;> linarith
  have hR_ok (hR : x₀ < TΩ.rightA h) (j) : (pj j).1 ≤ TΩ.rightA (pj j).2 := by
    have := eps_bound_of_abs hε (wedgeDirZ_bounds j).2.1; have := hε_R hR; have := hsum_eq j
    have := eps_bound_of_abs hε (wedgeDirZ_bounds j).2.2.2.2.2
    rcases hR_sl with ⟨_, hc⟩ | ⟨_, hc⟩ <;>
      [have := hc h; have := hc h] <;> rw [hc] <;> dsimp [pj] at * <;> linarith
  have hnn (z : ℤ) : 0 ≤ ε * (z : ℝ) ↔ 0 ≤ z := by
    rw [mul_nonneg_iff_of_pos_left hε]; exact_mod_cast Iff.rfl
  have hnp (z : ℤ) : ε * (z : ℝ) ≤ 0 ↔ z ≤ 0 := by simpa using hnn (-z)
  have hcase (Q : Fin 6 → Prop) [∀ j, Decidable (Q j)] (hm : ∀ j, obliqueEquiv (pj j) ∈ Ω ↔ Q j)
      (hs : (∑ j : Fin 6, wedgeWt j * (if decide (Q j) then 1 else 0)) = 0) :
      ∑ j : Fin 6, wedgeWt j * indZ (obliqueEquiv (pj j) ∈ Ω) = 0 := by
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [indZ_congr (hm j), indZ_decide_prop]]; exact hs
  rcases eq_or_lt_of_le hx₀_trap.2.2.1 with hL_eq | hL_lt
  · rcases hL_sl with ⟨cL, hcL⟩ | ⟨cL, hcL⟩ <;>
      [refine hcase _ (fun j ↦ ?_) (wedge_omega_cases 1);
       refine hcase _ (fun j ↦ ?_) (wedge_omega_cases 2)] <;>
      rw [← hTΩ, TΩ.mem_oblique_toSet_iff hBot hTop, hcL] <;>
      [rw [show cL = x₀ by linarith [hcL h]]; rw [show cL = x₀ + h by linarith [hcL h]]] <;>
      exact ⟨fun h' ↦ (hnn _).mp (by linarith [h'.2.2.1, hsum_eq j]), fun h0 ↦
        ⟨(hp_y j).1, (hp_y j).2, by linarith [(hnn _).mpr h0, hsum_eq j], hR_ok (by linarith) j⟩⟩
  · rcases eq_or_lt_of_le hx₀_trap.2.2.2 with hR_eq | hR_lt
    · rcases hR_sl with ⟨cR, hcR⟩ | ⟨cR, hcR⟩ <;>
        [refine hcase _ (fun j ↦ ?_) (wedge_omega_cases 3);
         refine hcase _ (fun j ↦ ?_) (wedge_omega_cases 4)] <;>
        rw [← hTΩ, TΩ.mem_oblique_toSet_iff hBot hTop, hcR] <;>
        [rw [show cR = x₀ by linarith [hcR h]]; rw [show cR = x₀ + h by linarith [hcR h]]] <;>
        exact ⟨fun h' ↦ (hnp _).mp (by linarith [h'.2.2.2, hsum_eq j]), fun h0 ↦
          ⟨(hp_y j).1, (hp_y j).2, hL_ok hL_lt j, by linarith [(hnp _).mpr h0, hsum_eq j]⟩⟩
    · refine hcase (fun _ ↦ True) (fun j ↦ ?_) (by simpa using wedge_omega_cases 0)
      rw [← hTΩ, TΩ.mem_oblique_toSet_iff hBot hTop]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(hp_y j).1, (hp_y j).2, hL_ok hL_lt j, hR_ok hR_lt j⟩⟩

private lemma bool_and3_indZ {P₁ P₂ P₃ : Prop} (Q : Prop) [Decidable P₁] [Decidable P₂]
    [Decidable P₃] (h : (P₁ ∧ P₂ ∧ P₃) ↔ Q) :
    (if decide P₁ && decide P₂ && decide P₃ then (1 : ℤ) else 0) = indZ Q := by
  rw [← indZ_decide]
  exact indZ_congr (by simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using h)

private lemma tile_wedge_sum_eq (T : ObliqueTriangle) {x₀ h ε : ℝ} (hε : 0 < ε)
    (hg1 : T.x ≠ x₀ → 2 * ε < |T.x - x₀|) (hg2 : T.y ≠ h → 2 * ε < |T.y - h|)
    (hg3 : T.x + T.y + T.side ≠ x₀ + h → 2 * ε < |T.x + T.y + T.side - (x₀ + h)|) :
    (∑ j : Fin 6, wedgeWt j * indZ ((x₀ + ε * ((wedgeDirZ j).1 : ℝ),
        h + ε * ((wedgeDirZ j).2 : ℝ)) ∈ T.interiorCoordsSet)) =
      indZ (T.y = h ∧ x₀ = T.x) + indZ (T.y = h ∧ x₀ = T.x + T.side) -
        2 * indZ (T.y + T.side = h ∧ x₀ = T.x) := by
  let pj : Fin 6 → ℝ × ℝ := fun j ↦ (x₀ + ε * (wedgeDirZ j).1, h + ε * (wedgeDirZ j).2)
  have hsum (j : Fin 6) : (pj j).1 + (pj j).2 =
      x₀ + h + ε * (((wedgeDirZ j).1 + (wedgeDirZ j).2 : ℤ) : ℝ) := by
    dsimp [pj]; push_cast; ring
  let bc (p q : ℝ) (d : Bool) : Bool := decide (p < q) || (decide (p = q) && d)
  have hna (p q : ℝ) : (!(decide (p < q) && decide (p = q))) = true := by
    by_cases h : p = q <;> simp [h]
  have hfin (p₁ q₁ p₂ q₂ p₃ q₃ : ℝ) (pos : Bool) (h123 : p₁ = q₁ → p₂ = q₂ → p₃ = q₃ → False)
      (hm : ∀ j, pj j ∈ T.interiorCoordsSet ↔
        (bc p₁ q₁ (decide (if pos then 0 < (wedgeDirZ j).1 else (wedgeDirZ j).1 < 0)) &&
         bc p₂ q₂ (decide (if pos then 0 < (wedgeDirZ j).2 else (wedgeDirZ j).2 < 0)) &&
         bc p₃ q₃ (decide (if pos then (wedgeDirZ j).1 + (wedgeDirZ j).2 < 0
           else 0 < (wedgeDirZ j).1 + (wedgeDirZ j).2))) = true)
      (he1 : p₂ = q₂ ∧ p₃ = q₃ ∧ p₁ < q₁ ↔ T.y = h ∧ x₀ = T.x + T.side)
      (he2 : p₁ = q₁ ∧ p₂ = q₂ ∧ p₃ < q₃ ↔ T.y = h ∧ x₀ = T.x)
      (he3 : p₁ = q₁ ∧ p₃ = q₃ ∧ p₂ < q₂ ↔ T.y + T.side = h ∧ x₀ = T.x) :
      (∑ j : Fin 6, wedgeWt j * indZ (pj j ∈ T.interiorCoordsSet)) = indZ (T.y = h ∧ x₀ = T.x) +
        indZ (T.y = h ∧ x₀ = T.x + T.side) - 2 * indZ (T.y + T.side = h ∧ x₀ = T.x) := by
    have hn123 : (!(decide (p₁ = q₁) && decide (p₂ = q₂) && decide (p₃ = q₃))) = true := by
      by_cases hp : p₁ = q₁ <;> [by_cases hq : p₂ = q₂ <;> [by_cases hr : p₃ = q₃ <;>
        [exact (h123 hp hq hr).elim; simp [hr]]; simp [hq]]; simp [hp]]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [indZ_congr (hm j), indZ_decide],
      wedge_bool pos _ _ _ _ _ _ (hna p₁ q₁) (hna p₂ q₂) (hna p₃ q₃) hn123,
      bool_and3_indZ _ he1, bool_and3_indZ _ he2, bool_and3_indZ _ he3]; ring
  rcases lt_or_gt_of_ne T.side_ne_zero with hneg | hpos
  · refine hfin x₀ T.x h T.y (T.x + T.y + T.side) (x₀ + h) false
      (fun _ _ _ ↦ T.side_ne_zero (by linarith)) (fun j ↦ ?_)
      ⟨fun ⟨a, b, _⟩ ↦ ⟨a.symm, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨a.symm, by linarith, by linarith⟩⟩
      ⟨fun ⟨a, b, _⟩ ↦ ⟨b.symm, a⟩, fun ⟨a, b⟩ ↦ ⟨b, a.symm, by linarith⟩⟩
      ⟨fun ⟨a, b, _⟩ ↦ ⟨by linarith, a⟩, fun ⟨a, b⟩ ↦ ⟨b, by linarith, by linarith⟩⟩
    have hb := wedgeDirZ_bounds j; rw [T.interiorCoordsSet_neg hneg]
    change ((pj j).1 < T.x ∧ (pj j).2 < T.y ∧ _) ↔ _; rw [hsum j]; dsimp [pj, bc]
    rw [add_eps_lt_iff hε hb.2.1 hg1, add_eps_lt_iff hε hb.2.2.2.1 hg2,
      lt_add_eps_iff (u := T.x + T.y + T.side) (v := x₀ + h) hε hb.2.2.2.2.2 hg3]
    simp only [Bool.and_eq_true, and_assoc]
  · refine hfin T.x x₀ T.y h (x₀ + h) (T.x + T.y + T.side) true
      (fun _ _ _ ↦ T.side_ne_zero (by linarith)) (fun j ↦ ?_)
      ⟨fun ⟨a, b, _⟩ ↦ ⟨a, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨a, by linarith, by linarith⟩⟩
      ⟨fun ⟨a, b, _⟩ ↦ ⟨b, a.symm⟩, fun ⟨a, b⟩ ↦ ⟨b.symm, a, by linarith⟩⟩
      ⟨fun ⟨a, b, _⟩ ↦ ⟨by linarith, a.symm⟩, fun ⟨a, b⟩ ↦ ⟨b.symm, by linarith, by linarith⟩⟩
    have hb := wedgeDirZ_bounds j; rw [T.interiorCoordsSet_pos hpos]
    change (T.x < (pj j).1 ∧ T.y < (pj j).2 ∧ _) ↔ _; rw [hsum j]; dsimp [pj, bc]
    rw [lt_add_eps_iff hε hb.2.1 hg1, lt_add_eps_iff hε hb.2.2.2.1 hg2,
      add_eps_lt_iff (u := x₀ + h) (v := T.x + T.y + T.side) hε hb.2.2.2.2.2 hg3]
    simp only [Bool.and_eq_true, and_assoc]

/-- At any interior second `Ψ`-coordinate level `h ∈ (bMin, bMax)` of an equilateral-triangle
tiling of a horizontal trapezoid/triangle `TΩ`, the number of tiles with horizontal side at `y = h`
equals the number of tiles with opposite vertex at `y + side = h`. -/
theorem oblique_tiling_card_y_eq_card_y_add_side {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {tiles : Finset ObliqueTriangle} (htil : IsEquilateralTiling Ω tiles) {TΩ : HorizTrapOrTri}
    (hTΩ : TΩ.toSet = Ω) {bMin bMax : ℝ} (hBot : TΩ.yBot = Real.sqrt 3 * bMin / 2)
    (hTop : TΩ.yTop = Real.sqrt 3 * bMax / 2) {h : ℝ} (hh1 : bMin < h) (hh2 : h < bMax) :
    (tiles.filter (fun T ↦ T.y = h)).card = (tiles.filter (fun T ↦ T.y + T.side = h)).card := by
  classical
  obtain ⟨htil_cov, htil_disj⟩ := (isEquilateralTiling_def Ω tiles).mp htil
  obtain ⟨hL_sl, hR_sl⟩ := trap_bdry_slopes htil hTΩ hBot hTop (lt_trans hh1 hh2)
  let Vh : Finset ℝ := (tiles.filter (·.y = h)).biUnion (fun T ↦ {T.x, T.x + T.side}) ∪
    (tiles.filter (fun T ↦ T.y + T.side = h)).image (·.x)
  have hpoint_sum : ∀ x₀ ∈ Vh, (∑ T ∈ tiles, (indZ (T.y = h ∧ x₀ = T.x) +
      indZ (T.y = h ∧ x₀ = T.x + T.side) - 2 * indZ (T.y + T.side = h ∧ x₀ = T.x))) = 0 := by
    intro x₀ hx₀
    have hx₀_in : obliqueEquiv (x₀, h) ∈ Ω := by
      rw [← htil_cov]; rcases Finset.mem_union.mp hx₀ with hx1 | hx2
      · obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hx1; have hf := Finset.mem_filter.mp hT
        exact Set.mem_iUnion₂.mpr ⟨T, hf.1, ObliqueTriangle.mem_toSet_oblique.mpr
          (hf.2 ▸ (Finset.mem_insert.mp hxT).elim (· ▸ T.corners_mem_coordsSet.1)
            (Finset.mem_singleton.mp · ▸ T.corners_mem_coordsSet.2.1))⟩
      · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hx2; have hf := Finset.mem_filter.mp hT
        exact Set.mem_iUnion₂.mpr ⟨T, hf.1, ObliqueTriangle.mem_toSet_oblique.mpr
          (by simpa [hf.2] using T.corners_mem_coordsSet.2.2)⟩
    obtain ⟨ε₁, hε₁, hT_gaps⟩ := exists_pos_forall_finset tiles
      (fun T ε ↦ (T.x ≠ x₀ → 2 * ε < |T.x - x₀|) ∧ (T.y ≠ h → 2 * ε < |T.y - h|) ∧
        (T.x + T.y + T.side ≠ x₀ + h → 2 * ε < |T.x + T.y + T.side - (x₀ + h)|))
      (fun _ _ _ _ _ ⟨h1, h2, h3⟩ ↦
        ⟨fun c ↦ by linarith [h1 c], fun c ↦ by linarith [h2 c], fun c ↦ by linarith [h3 c]⟩)
      (fun T _ ↦ ⟨min (nzGap T.x x₀) (min (nzGap T.y h) (nzGap (T.x + T.y + T.side) (x₀ + h))),
        lt_min (nzGap_pos _ _) (lt_min (nzGap_pos _ _) (nzGap_pos _ _)),
        nzGap_bound (min_le_left _ _), nzGap_bound ((min_le_right _ _).trans (min_le_left _ _)),
        nzGap_bound ((min_le_right _ _).trans (min_le_right _ _))⟩)
    let ε := min ε₁ (min (min ((h - bMin) / 4) ((bMax - h) / 4))
      (min (nzGap (TΩ.leftA h) x₀) (nzGap x₀ (TΩ.rightA h))))
    have hε : 0 < ε := lt_min hε₁ (lt_min (lt_min (by linarith) (by linarith))
      (lt_min (nzGap_pos _ _) (nzGap_pos _ _)))
    have hε₁_le : ε ≤ ε₁ := min_le_left _ _
    have hε_y1 : ε ≤ (h - bMin) / 4 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hε_y2 : ε ≤ (bMax - h) / 4 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hgap_lt {u v : ℝ} (huv : u < v) (hle : ε ≤ nzGap u v) : 2 * ε < v - u := by
      simpa [abs_of_neg (sub_neg.mpr huv)] using nzGap_bound hle huv.ne
    let pj : Fin 6 → ℝ × ℝ := fun j ↦ (x₀ + ε * (wedgeDirZ j).1, h + ε * (wedgeDirZ j).2)
    have hp_bdry (j T) (hT : T ∈ tiles) : pj j ∈ T.coordsSet ↔ pj j ∈ T.interiorCoordsSet := by
      have hg := hT_gaps T hT; have hb := wedgeDirZ_bounds j
      have h1 := ne_add_eps hε hb.1 hb.2.1 (fun h' ↦ by linarith [hg.1 h', hε₁_le])
      have h2 := ne_add_eps hε hb.2.2.1 hb.2.2.2.1 (fun h' ↦ by linarith [hg.2.1 h', hε₁_le])
      have h3 : (pj j).1 + (pj j).2 ≠ T.x + T.y + T.side := by
        rw [show (pj j).1 + (pj j).2 = x₀ + h + ε * (((wedgeDirZ j).1 +
          (wedgeDirZ j).2 : ℤ) : ℝ) by dsimp [pj]; push_cast; ring]
        exact ne_add_eps hε hb.2.2.2.2.1 hb.2.2.2.2.2 (fun h' ↦ by linarith [hg.2.2 h', hε₁_le])
      rcases lt_or_gt_of_ne T.side_ne_zero with hn | hp <;>
        [rw [T.coordsSet_neg hn, T.interiorCoordsSet_neg hn];
         rw [T.coordsSet_pos hp, T.interiorCoordsSet_pos hp]] <;>
        [exact ⟨fun ⟨a, b, c⟩ ↦ ⟨lt_of_le_of_ne a h1, lt_of_le_of_ne b h2,
          lt_of_le_of_ne c h3.symm⟩, fun ⟨a, b, c⟩ ↦ ⟨a.le, b.le, c.le⟩⟩;
         exact ⟨fun ⟨a, b, c⟩ ↦ ⟨lt_of_le_of_ne a h1.symm, lt_of_le_of_ne b h2.symm,
          lt_of_le_of_ne c h3⟩, fun ⟨a, b, c⟩ ↦ ⟨a.le, b.le, c.le⟩⟩]
    have hΩ_ind (j) : indZ (obliqueEquiv (pj j) ∈ Ω) =
        ∑ T ∈ tiles, indZ (pj j ∈ T.interiorCoordsSet) := by
      by_cases hj : obliqueEquiv (pj j) ∈ Ω
      · rw [indZ_eq_one hj]; obtain ⟨T₀, hT₀, hpT⟩ := Set.mem_iUnion₂.mp (htil_cov.symm ▸ hj)
        have hj₀ := (hp_bdry j T₀ hT₀).mp (ObliqueTriangle.mem_toSet_oblique.mp hpT); symm
        rw [Finset.sum_eq_single T₀ (fun T _ hne ↦ indZ_eq_zero fun hjT ↦
          Set.disjoint_left.mp (htil_disj ‹_› hT₀ hne)
            (ObliqueTriangle.mem_interiorSet_oblique.mpr hjT)
            (ObliqueTriangle.mem_interiorSet_oblique.mpr hj₀)) (fun h' ↦ absurd hT₀ h'),
          indZ_eq_one hj₀]
      · rw [indZ_eq_zero hj]; symm; exact Finset.sum_eq_zero fun T hT ↦ indZ_eq_zero fun hjT ↦
          hj (htil_cov ▸ Set.mem_iUnion₂.mpr
            ⟨T, hT, T.interiorSet_subset_toSet (ObliqueTriangle.mem_interiorSet_oblique.mpr hjT)⟩)
    calc ∑ T ∈ tiles, _ = ∑ T ∈ tiles, ∑ j : Fin 6, wedgeWt j *
            indZ (pj j ∈ T.interiorCoordsSet) := Finset.sum_congr rfl fun T hT ↦
          (tile_wedge_sum_eq T hε (fun h' ↦ by linarith [(hT_gaps T hT).1 h', hε₁_le])
            (fun h' ↦ by linarith [(hT_gaps T hT).2.1 h', hε₁_le])
            (fun h' ↦ by linarith [(hT_gaps T hT).2.2 h', hε₁_le])).symm
      _ = ∑ j : Fin 6, wedgeWt j * indZ (obliqueEquiv (pj j) ∈ Ω) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.mul_sum, ← hΩ_ind j]
      _ = 0 := trap_wedge_omega_zero hTΩ hBot hTop hL_sl hR_sl
          ((TΩ.mem_oblique_toSet_iff hBot hTop x₀ h).mp (by rwa [hTΩ]))
          (TΩ.leftA_lt_rightA hBot hTop hh1 hh2) hε (by linarith) (by linarith)
          (fun hlt ↦ hgap_lt hlt ((min_le_right _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _)))) (fun hlt ↦ hgap_lt hlt
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h0 := Finset.sum_eq_zero hpoint_sum; rw [Finset.sum_comm] at h0
  have h1 : ∀ T ∈ tiles, (∑ x₀ ∈ Vh, (indZ (T.y = h ∧ x₀ = T.x) +
      indZ (T.y = h ∧ x₀ = T.x + T.side) - 2 * indZ (T.y + T.side = h ∧ x₀ = T.x))) =
      2 * indZ (T.y = h) - 2 * indZ (T.y + T.side = h) := fun T hT ↦ by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_indZ_eq]
    have hz {p : Prop} {z : ℝ} (hi : p → z ∈ Vh) : indZ (p ∧ z ∈ Vh) = indZ p :=
      indZ_congr (and_iff_left_of_imp hi)
    have hb (x : ℝ) (hx : x ∈ ({T.x, T.x + T.side} : Finset ℝ)) (hy : T.y = h) : x ∈ Vh :=
      Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hy⟩, hx⟩)
    rw [hz (hb T.x (by simp)), hz (hb (T.x + T.side) (by simp)),
      hz fun hy ↦ Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨T, Finset.mem_filter.mpr ⟨hT, hy⟩, rfl⟩)]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_indZ_filter, sum_indZ_filter] at h0; omega

end

end Papers.arxiv_2201_11545
