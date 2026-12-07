module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "On
   property-$\bm{(R_1)}$ and relative Chebyshev centers in Banach spaces-II", arXiv:2207.09623,
   https://arxiv.org/abs/2207.09623, DOI: https://doi.org/10.2989/16073606.2023.2229557.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09623.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Lp.PiLp

import Papers.arxiv_2207_09623.CompactAndLindenstrauss
import Papers.arxiv_2207_09623.DirectSumsSup
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Real.Sqrt

/-!
# Subspace Examples in $\ell_\infty(2)$ and $\ell_\infty$

Formalization of Section 3 of Syamantak Das and Tanmoy Paul, *On property-$(R_1)$ and relative
Chebyshev centers in Banach spaces-II* (`arXiv:2207.09623v2`), under standard Lean axioms:

* Proposition 3.1 (`\label{p9}`, `main.tex:409-411`): `(ℓ_∞(2), span {(1, 1)}, ℱ(ℓ_∞(2)))`
  exhibits strong property-$(R_1)$ (`hasStrongPropertyR1_diagSubspace2`).
* Proposition 3.2 (`\label{p10}`, `main.tex:464-466`): `(ℓ_∞(2), span {(1, -1)}, ℱ(ℓ_∞(2)))`
  exhibits strong property-$(R_1)$ (`hasStrongPropertyR1_antiDiagSubspace2`).
* Botelho--Rao representation of bi-contractive projections on $\ell_\infty$ (`main.tex:468-475`,
  [BR, Theorem 3.9]): `exists_involutive_representation_of_bicontractive_proj`.
* Theorem 3.3 (`\label{T9}`, `main.tex:477-479` and `main.tex:558`): for any bi-contractive
  projection $P$ on $\ell_\infty$, both `(ℓ_∞, range P, ℱ(ℓ_∞))` and `(ℓ_∞, range P, 𝒦(ℓ_∞))`
  exhibit strong property-$(R_1)$ (`hasStrongPropertyR1_range_bicontractive_proj`,
  `hasStrongPropertyR1_range_bicontractive_proj_compactSets`).
* Theorem 3.4 (`\label{T3}`, `main.tex:483-485` and `main.tex:558`): both
  `(ℓ_∞, span {(1, 1, …)}, ℱ(ℓ_∞))` and `(ℓ_∞, span {(1, 1, …)}, 𝒦(ℓ_∞))` exhibit strong
  property-$(R_1)$ (`hasStrongPropertyR1_constOneSubspace`,
  `hasStrongPropertyR1_constOneSubspace_compactSets`).

## Source correspondence

* Proposition 3.1 (`\label{p9}`, `main.tex:409-411`) — `diagSubspace2`,
  `hasStrongPropertyR1_diagSubspace2`.
* Proposition 3.2 (`\label{p10}`, `main.tex:464-466`) — `antiDiagSubspace2`,
  `hasStrongPropertyR1_antiDiagSubspace2`.
* Botelho--Rao structure lemma (`main.tex:468-475`) —
  `exists_involutive_representation_of_bicontractive_proj`.
* Theorem 3.3 (`\label{T9}`, `main.tex:477-479`, `main.tex:558`) —
  `hasStrongPropertyR1_range_bicontractive_proj`,
  `hasStrongPropertyR1_range_bicontractive_proj_compactSets`.
* Theorem 3.4 (`\label{T3}`, `main.tex:483-485`, `main.tex:558`) — `lpConstOne`,
  `constOneSubspace`, `hasStrongPropertyR1_constOneSubspace`,
  `hasStrongPropertyR1_constOneSubspace_compactSets`.

## Formalization notes

None.
-/

public section

open Metric Set Bornology Filter Topology ENNReal
open scoped BigOperators

namespace Papers.arxiv_2207_09623

section Helpers

private lemma finiteSets_subset_closedBoundedSets (X : Type*) [NormedAddCommGroup X] :
    finiteSets X ⊆ closedBoundedSets X :=
  fun _ hF ↦ ⟨hF.1, hF.2.isClosed, hF.2.isBounded⟩

private lemma chebyshevRadius_image_le {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) (hf : ∀ x₁ x₂, ‖f x₁ - f x₂‖ ≤ ‖x₁ - x₂‖)
    (x : X) {B : Set X} (hBne : B.Nonempty) (hBb : IsBounded B) :
    chebyshevRadius (f x) (f '' B) ≤ chebyshevRadius x B := by
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hf a b
  refine (chebyshevRadius_le_iff (hBne.image f) (hlip.isBounded_image hBb)).mpr ?_
  rintro _ ⟨b, hb, rfl⟩; exact (hf x b).trans (norm_sub_le_chebyshevRadius hBb hb)

private lemma chebyshevRadius_image_eq_of_isometry {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) (hf : ∀ x₁ x₂, ‖f x₁ - f x₂‖ = ‖x₁ - x₂‖) (x : X) (B : Set X) :
    chebyshevRadius (f x) (f '' B) = chebyshevRadius x B := by
  simp only [chebyshevRadius_def, image_image]; congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h ▸ (hf x b).symm⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h ▸ hf x b⟩⟩

private lemma hasStrongPropertyR1_of_linearIsometry_image {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Φ : X →ₗᵢ[ℝ] Y) {V : Set X} {W : Set Y} (hVW : Φ '' V = W)
    (hSR1 : HasStrongPropertyR1 Y W (finiteSets Y)) :
    HasStrongPropertyR1 X V (finiteSets X) := by
  have hiso : ∀ a b, ‖Φ a - Φ b‖ = ‖a - b‖ := fun a b ↦ by rw [← map_sub, Φ.norm_map]
  intro v hv F hF r₁ r₂ hr₁ hr₂ hle ⟨y₀, hy₀S, hy₀V⟩
  have hle' : chebyshevRadius (Φ v) (Φ '' F) ≤ r₁ + r₂ := by
    rwa [chebyshevRadius_image_eq_of_isometry Φ hiso]
  have hinter' : (ballIntersectionSet (Φ '' F) r₂ ∩ W).Nonempty := by
    refine ⟨Φ y₀, ?_, hVW ▸ ⟨y₀, hy₀V, rfl⟩⟩
    change chebyshevRadius (Φ y₀) (Φ '' F) ≤ r₂
    rwa [chebyshevRadius_image_eq_of_isometry Φ hiso]
  obtain ⟨w, ⟨hwW, hwball⟩, hwS⟩ :=
    hSR1 (Φ v) (hVW ▸ ⟨v, hv, rfl⟩) (Φ '' F) ⟨hF.1.image _, hF.2.image _⟩ r₁ r₂ hr₁ hr₂ hle' hinter'
  rw [← hVW] at hwW; obtain ⟨u, huV, rfl⟩ := hwW
  rw [mem_closedBall, dist_eq_norm, hiso] at hwball
  refine ⟨u, ⟨huV, mem_closedBall.mpr (by rw [dist_eq_norm]; exact hwball)⟩, ?_⟩
  change chebyshevRadius u F ≤ r₂; rwa [← chebyshevRadius_image_eq_of_isometry Φ hiso]

private lemma hasStrongPropertyR1_bot_finiteSets {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] :
    HasStrongPropertyR1 X ((⊥ : Submodule ℝ X) : Set X) (finiteSets X) := by
  intro v hv F _ r₁ _ hr₁ _ _ ⟨y₀, hy₀S, hy₀0⟩
  rw [Submodule.bot_coe, mem_singleton_iff] at hv hy₀0; subst hv; subst hy₀0
  exact ⟨0, ⟨rfl, mem_closedBall_self hr₁.le⟩, hy₀S⟩

private lemma piLpTop2_norm_le_iff {x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ |x 0| ≤ r ∧ |x 1| ≤ r := by
  rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs, Fin.forall_fin_two]

/-- Shared 1D interval-intersection induction used in Proposition 3.1 (`\label{p9}`,
`main.tex:413-460`) and Theorem 3.4 (`\label{T3}`, `main.tex:517-555`). -/
private lemma exists_mem_closedInterval_inter_finset {α : Type*} (a b : α → ℝ) :
    ∀ (k : ℕ) (F : Finset α),
      F.card = k + 1 →
      ∀ (z r₁ : ℝ), 0 < r₁ →
        (∀ w ∈ F, a w ≤ z + r₁ ∧ z - r₁ ≤ b w) →
        (∃ p : ℝ, ∀ w ∈ F, a w ≤ p ∧ p ≤ b w) →
        ∃ s : ℝ, |s - z| ≤ r₁ ∧ ∀ w ∈ F, a w ≤ s ∧ s ≤ b w := by
  classical
  intro k; induction k with
  | zero =>
    intro F hcard z r₁ hr₁ hmeet ⟨p, hp⟩
    obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard
    have hw := hmeet w (Finset.mem_singleton_self w)
    have hpw := hp w (Finset.mem_singleton_self w)
    let s : ℝ := max (z - r₁) (a w)
    refine ⟨s, abs_le.mpr ⟨by dsimp only [s]; linarith [le_max_left (z - r₁) (a w)],
      by dsimp only [s]; exact sub_le_iff_le_add'.mpr (max_le (by linarith) hw.1)⟩, fun u hu ↦ ?_⟩
    rw [Finset.mem_singleton] at hu; subst hu; dsimp only [s]
    exact ⟨le_max_right _ _, max_le hw.2 (hpw.1.trans hpw.2)⟩
  | succ n ih =>
    intro F hcard z r₁ hr₁ hmeet ⟨p, hp⟩
    obtain ⟨w₁, hw₁, w₂, hw₂, hwne⟩ := Finset.one_lt_card.mp (by omega : 1 < F.card)
    let F₁ := F.erase w₁; let F₂ := F.erase w₂
    obtain ⟨s₁, hs₁z, hs₁F₁⟩ := ih F₁
      (by have := Finset.card_erase_of_mem hw₁; dsimp only [F₁]; omega) z r₁ hr₁
      (fun w hw ↦ hmeet w (Finset.mem_of_mem_erase hw))
      ⟨p, fun w hw ↦ hp w (Finset.mem_of_mem_erase hw)⟩
    obtain ⟨s₂, hs₂z, hs₂F₂⟩ := ih F₂
      (by have := Finset.card_erase_of_mem hw₂; dsimp only [F₂]; omega) z r₁ hr₁
      (fun w hw ↦ hmeet w (Finset.mem_of_mem_erase hw))
      ⟨p, fun w hw ↦ hp w (Finset.mem_of_mem_erase hw)⟩
    have hs₁z' := abs_le.mp hs₁z; have hs₂z' := abs_le.mp hs₂z
    have hpw₁ := hp w₁ hw₁; have hpw₂ := hp w₂ hw₂
    have hs₂w₁ := hs₂F₂ w₁ (Finset.mem_erase.mpr ⟨hwne, hw₁⟩)
    have hs₁w₂ := hs₁F₁ w₂ (Finset.mem_erase.mpr ⟨hwne.symm, hw₂⟩)
    have hsp₁ : ∀ w ∈ F, w = w₁ ∨ w ∈ F₁ := fun w hw ↦
      if h : w = w₁ then Or.inl h else Or.inr (Finset.mem_erase.mpr ⟨h, hw⟩)
    have hsp₂ : ∀ w ∈ F, w = w₂ ∨ w ∈ F₂ := fun w hw ↦
      if h : w = w₂ then Or.inl h else Or.inr (Finset.mem_erase.mpr ⟨h, hw⟩)
    rcases le_total p s₁ with hps₁ | hs₁p
    · rcases le_total s₁ s₂ with hs₁s₂ | hs₂s₁
      · exact ⟨s₁, hs₁z, fun w hw ↦ (hsp₁ w hw).elim (fun e ↦ e ▸ ⟨by linarith [hpw₁.1],
          by linarith [hs₂w₁.2]⟩) (hs₁F₁ w)⟩
      · rcases le_total p s₂ with hps₂ | hs₂p
        · exact ⟨s₂, hs₂z, fun w hw ↦ (hsp₂ w hw).elim (fun e ↦ e ▸ ⟨by linarith [hpw₂.1],
            by linarith [hs₁w₂.2]⟩) (hs₂F₂ w)⟩
        · exact ⟨p, abs_le.mpr ⟨by linarith [hs₂z'.1], by linarith [hs₁z'.2]⟩, hp⟩
    · rcases le_total p s₂ with hps₂ | hs₂p
      · exact ⟨p, abs_le.mpr ⟨by linarith [hs₁z'.1], by linarith [hs₂z'.2]⟩, hp⟩
      · rcases le_total s₁ s₂ with hs₁s₂ | hs₂s₁
        · exact ⟨s₂, hs₂z, fun w hw ↦ (hsp₂ w hw).elim (fun e ↦ e ▸ ⟨by linarith [hs₁w₂.1],
            by linarith [hpw₂.2]⟩) (hs₂F₂ w)⟩
        · exact ⟨s₁, hs₁z, fun w hw ↦ (hsp₁ w hw).elim (fun e ↦ e ▸ ⟨by linarith [hs₂w₁.1],
            by linarith [hpw₁.2]⟩) (hs₁F₁ w)⟩

end Helpers

section TwoDimLpTop

/-- The diagonal subspace `Z = span {(1, 1)}` of `ℓ_∞(2) = PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`. -/
@[expose] def diagSubspace2 : Submodule ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :=
  Submodule.span ℝ {WithLp.toLp ⊤ (![1, 1] : Fin 2 → ℝ)}

/-- Explicit equational unfolding of `diagSubspace2`. -/
theorem diagSubspace2_def :
    (diagSubspace2 : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) =
      (Submodule.span ℝ {WithLp.toLp ⊤ (![1, 1] : Fin 2 → ℝ)} : Set _) := rfl

/-- Membership characterization for `diagSubspace2`. -/
@[simp]
theorem mem_diagSubspace2_iff {v : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    v ∈ diagSubspace2 ↔ v 0 = v 1 := by
  rw [diagSubspace2, Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨c, rfl⟩; simp, fun h ↦ ⟨v 0, by ext i; fin_cases i <;> simp [h]⟩⟩

private def diagVec2 (c : ℝ) : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp ⊤ (![c, c] : Fin 2 → ℝ)

private lemma mem_diagSubspace2_exists {v : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} (hv : v ∈ diagSubspace2) :
    ∃ c : ℝ, v = diagVec2 c :=
  ⟨v 0, by ext i; fin_cases i <;> simp [diagVec2, mem_diagSubspace2_iff.mp hv]⟩

/-- Proposition 3.1 (`\label{p9}`, `main.tex:409-411`): `(ℓ_∞(2), span {(1, 1)}, ℱ(ℓ_∞(2)))`
exhibits strong property-$(R_1)$ in `ℓ_∞(2)`. -/
theorem hasStrongPropertyR1_diagSubspace2 :
    HasStrongPropertyR1 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))
      (diagSubspace2 : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
      (finiteSets (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) := by
  intro v hv F ⟨hFne, hFfin⟩ r₁ r₂ hr₁ hr₂ hle ⟨y, hyS, hyZ⟩
  obtain ⟨z, rfl⟩ := mem_diagSubspace2_exists hv
  obtain ⟨p, rfl⟩ := mem_diagSubspace2_exists hyZ
  have hpos : 0 < hFfin.toFinset.card := Finset.card_pos.mpr (hFfin.toFinset_nonempty.mpr hFne)
  let a : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) → ℝ := fun w ↦ max (w 0 - r₂) (w 1 - r₂)
  let b : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) → ℝ := fun w ↦ min (w 0 + r₂) (w 1 + r₂)
  have hmeet : ∀ w ∈ hFfin.toFinset, a w ≤ z + r₁ ∧ z - r₁ ≤ b w := fun w hw ↦ by
    have hzw := (piLpTop2_norm_le_iff (by positivity)).mp
      ((norm_sub_le_chebyshevRadius hFfin.isBounded (hFfin.mem_toFinset.mp hw)).trans hle)
    change |z - w 0| ≤ r₁ + r₂ ∧ |z - w 1| ≤ r₁ + r₂ at hzw
    have h0 := abs_le.mp hzw.1; have h1 := abs_le.mp hzw.2
    exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
  have hp : ∀ w ∈ hFfin.toFinset, a w ≤ p ∧ p ≤ b w := fun w hw ↦ by
    have hpw := (piLpTop2_norm_le_iff hr₂.le).mp
      ((norm_sub_le_chebyshevRadius hFfin.isBounded (hFfin.mem_toFinset.mp hw)).trans hyS)
    change |p - w 0| ≤ r₂ ∧ |p - w 1| ≤ r₂ at hpw
    have h0 := abs_le.mp hpw.1; have h1 := abs_le.mp hpw.2
    exact ⟨max_le (by linarith) (by linarith), le_min (by linarith) (by linarith)⟩
  obtain ⟨s, hsz, hsF⟩ := exists_mem_closedInterval_inter_finset a b
    (hFfin.toFinset.card - 1) hFfin.toFinset (Nat.sub_add_cancel hpos).symm z r₁ hr₁ hmeet ⟨p, hp⟩
  refine ⟨diagVec2 s, ⟨mem_diagSubspace2_iff.mpr rfl, mem_closedBall.mpr ?_⟩, ?_⟩
  · rw [dist_eq_norm, piLpTop2_norm_le_iff hr₁.le]; exact ⟨hsz, hsz⟩
  · refine (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun w hwF ↦ ?_
    obtain ⟨h1, h2⟩ := hsF w (hFfin.mem_toFinset.mpr hwF); dsimp only [a, b] at h1 h2
    have h1' := max_le_iff.mp h1; have h2' := le_min_iff.mp h2
    refine (piLpTop2_norm_le_iff hr₂.le).mpr ⟨?_, ?_⟩
    · change |s - w 0| ≤ r₂; rw [abs_le]; constructor <;> linarith
    · change |s - w 1| ≤ r₂; rw [abs_le]; constructor <;> linarith

/-- The anti-diagonal subspace `W = span {(1, -1)}` of `ℓ_∞(2) = PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)`. -/
@[expose] def antiDiagSubspace2 : Submodule ℝ (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) :=
  Submodule.span ℝ {WithLp.toLp ⊤ (![1, -1] : Fin 2 → ℝ)}

/-- Explicit equational unfolding of `antiDiagSubspace2`. -/
theorem antiDiagSubspace2_def :
    (antiDiagSubspace2 : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) =
      (Submodule.span ℝ {WithLp.toLp ⊤ (![1, -1] : Fin 2 → ℝ)} : Set _) := rfl

/-- Membership characterization for `antiDiagSubspace2`. -/
@[simp]
theorem mem_antiDiagSubspace2_iff {v : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)} :
    v ∈ antiDiagSubspace2 ↔ v 0 = -v 1 := by
  rw [antiDiagSubspace2, Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨c, rfl⟩; simp, fun h ↦ ⟨v 0, by ext i; fin_cases i <;> simp [h]⟩⟩

private def signFlip2Fun (x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp ⊤ (![x 0, -x 1] : Fin 2 → ℝ)

private def signFlip2 :
    PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ≃ₗᵢ[ℝ] PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) where
  toFun := signFlip2Fun
  invFun := signFlip2Fun
  left_inv x := by ext i; fin_cases i <;> simp [signFlip2Fun]
  right_inv x := by ext i; fin_cases i <;> simp [signFlip2Fun]
  map_add' x y := by ext i; fin_cases i <;> simp [signFlip2Fun, add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [signFlip2Fun]
  norm_map' x := by
    have hle : ∀ y : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ), ‖signFlip2Fun y‖ ≤ ‖y‖ := fun y ↦
      (piLpTop2_norm_le_iff (norm_nonneg y)).mpr
        ⟨by simpa only [signFlip2Fun, PiLp.toLp_apply, Matrix.cons_val_zero, Real.norm_eq_abs]
            using PiLp.norm_apply_le y 0,
         by simpa only [signFlip2Fun, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
            abs_neg, Real.norm_eq_abs] using PiLp.norm_apply_le y 1⟩
    have hinv : signFlip2Fun (signFlip2Fun x) = x := by
      ext i; fin_cases i <;> simp [signFlip2Fun]
    refine le_antisymm (hle x) ?_
    have h1 := hle (signFlip2Fun x); rwa [hinv] at h1

/-- Proposition 3.2 (`\label{p10}`, `main.tex:464-466`): `(ℓ_∞(2), span {(1, -1)}, ℱ(ℓ_∞(2)))`
exhibits strong property-$(R_1)$ in `ℓ_∞(2)`. -/
theorem hasStrongPropertyR1_antiDiagSubspace2 :
    HasStrongPropertyR1 (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))
      (antiDiagSubspace2 : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)))
      (finiteSets (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) := by
  have himgV :
      signFlip2 '' (diagSubspace2 : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) =
        (antiDiagSubspace2 : Set (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))) := by
    ext y; refine ⟨?_, fun hy ↦ ⟨signFlip2.symm y, ?_, signFlip2.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩; rw [SetLike.mem_coe, mem_antiDiagSubspace2_iff]
      have hx' := mem_diagSubspace2_iff.mp hx; change x 0 = -(-x 1); linarith
    · rw [SetLike.mem_coe, mem_diagSubspace2_iff]
      have hy' := mem_antiDiagSubspace2_iff.mp hy; change y 0 = -y 1; exact hy'
  have himgF :
      (fun F ↦ signFlip2 '' F) '' finiteSets (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) =
        finiteSets (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := by
    ext F; refine ⟨by rintro ⟨G, hG, rfl⟩; exact ⟨hG.1.image _, hG.2.image _⟩, fun hF ↦ ?_⟩
    refine ⟨signFlip2.symm '' F, ⟨hF.1.image _, hF.2.image _⟩, ?_⟩
    ext y; simp only [mem_image, exists_exists_and_eq_and, LinearIsometryEquiv.apply_symm_apply,
      exists_eq_right]
  rw [← himgV, ← himgF]
  exact (hasStrongPropertyR1_iff_linearIsometryEquiv signFlip2
    (diagSubspace2 : Set _) (finiteSets _)).mp hasStrongPropertyR1_diagSubspace2

end TwoDimLpTop

section BotelhoRao

private abbrev LpInfty := lp (fun _ : ℕ ↦ ℝ) ⊤

private lemma lpInfty_norm_le_iff {x : LpInfty} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ n : ℕ, |x n| ≤ r := by
  refine ⟨fun h n ↦ ?_, fun h ↦ lp.norm_le_of_forall_le hr fun n ↦ by
    simpa only [Real.norm_eq_abs] using h n⟩
  simpa only [Real.norm_eq_abs] using (lp.norm_apply_le_norm top_ne_zero x n).trans h

private lemma abs_sub_le_one_of_abs_add_eq_one {a b : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hab : |a + b| = 1) : |a - b| ≤ 1 := by
  rw [abs_le] at ha hb
  rcases abs_eq zero_le_one |>.mp hab with h1 | h1 <;> rw [abs_le] <;> constructor <;> linarith

private noncomputable def signBit (M : ℕ) (t : ℝ) (k : Fin M) : ℝ :=
  if k.1 < Nat.floor (((t + 1) / 2) * (M : ℝ)) then 1 else -1

private lemma signBit_eq_one_or_neg_one (M : ℕ) (t : ℝ) (k : Fin M) :
    signBit M t k = 1 ∨ signBit M t k = -1 := by
  dsimp only [signBit]; split_ifs <;> simp

private lemma card_fin_filter_lt (M m : ℕ) (hm : m ≤ M) :
    (Finset.univ.filter fun k : Fin M ↦ k.1 < m).card = m := by
  have heq : Finset.univ.filter (fun k : Fin M ↦ k.1 < m) =
      Finset.univ.image (Fin.castLE hm) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, Fin.ext rfl⟩, by rintro ⟨j, rfl⟩; exact j.2⟩
  rw [heq, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]

private lemma sum_signBit (M : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    ∑ k : Fin M, signBit M t k = 2 * (Nat.floor (((t + 1) / 2) * (M : ℝ)) : ℝ) - (M : ℝ) := by
  rw [abs_le] at ht
  let m : ℕ := Nat.floor (((t + 1) / 2) * (M : ℝ))
  have hm_le : m ≤ M := Nat.floor_le_of_le (by nlinarith)
  have hsum : ∑ k : Fin M, signBit M t k =
      ∑ k : Fin M, (2 * (if k.1 < m then (1 : ℝ) else 0) - 1) :=
    Finset.sum_congr rfl fun k _ ↦ by dsimp only [signBit, m]; split_ifs <;> ring
  rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    card_fin_filter_lt M m hm_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private lemma abs_sub_avg_signBit_le {M : ℕ} (hM : 0 < M) {t : ℝ} (ht : |t| ≤ 1) :
    |t - (M : ℝ)⁻¹ * ∑ k : Fin M, signBit M t k| ≤ 2 / (M : ℝ) := by
  rw [sum_signBit M t ht]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have ht' := abs_le.mp ht
  let m : ℕ := Nat.floor (((t + 1) / 2) * (M : ℝ))
  have hfloor1 : (m : ℝ) ≤ ((t + 1) / 2) * (M : ℝ) :=
    Nat.floor_le (mul_nonneg (div_nonneg (by linarith) zero_le_two) hMpos.le)
  have hfloor2 : ((t + 1) / 2) * (M : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [abs_le]; constructor
  · rw [le_sub_iff_add_le]
    have h1 : (2 * (m : ℝ) - (M : ℝ)) - 2 ≤ t * (M : ℝ) := by linarith
    calc -(2 / (M : ℝ)) + (M : ℝ)⁻¹ * (2 * (m : ℝ) - (M : ℝ))
      _ = ((2 * (m : ℝ) - (M : ℝ)) - 2) * (M : ℝ)⁻¹ := by ring
      _ ≤ (t * (M : ℝ)) * (M : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hMpos.le)
      _ = t := by field_simp [hMpos.ne']
  · rw [sub_le_iff_le_add]
    have h2 : t * (M : ℝ) ≤ (2 * (m : ℝ) - (M : ℝ)) + 2 := by linarith
    calc t = (t * (M : ℝ)) * (M : ℝ)⁻¹ := by field_simp [hMpos.ne']
      _ ≤ ((2 * (m : ℝ) - (M : ℝ)) + 2) * (M : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hMpos.le)
      _ = 2 / (M : ℝ) + (M : ℝ)⁻¹ * (2 * (m : ℝ) - (M : ℝ)) := by ring

private noncomputable def involutionOfBicontractiveProj
    (P : LpInfty →L[ℝ] LpInfty) (hP_idem : ∀ x, P (P x) = P x)
    (hP_norm : ‖P‖ ≤ 1) (hIP_norm : ‖ContinuousLinearMap.id ℝ LpInfty - P‖ ≤ 1) :
    LpInfty ≃ₗᵢ[ℝ] LpInfty := by
  let Q : LpInfty →L[ℝ] LpInfty := (2 : ℝ) • P - ContinuousLinearMap.id ℝ LpInfty
  have hQ_apply : ∀ x : LpInfty, Q x = (2 : ℝ) • P x - x := fun _ ↦ rfl
  have hQ_invol : ∀ x : LpInfty, Q (Q x) = x := fun x ↦ by
    simp only [hQ_apply, map_sub, map_smul, hP_idem]; module
  have hQ_sign : ∀ ε : LpInfty, (∀ n : ℕ, ε n = 1 ∨ ε n = -1) → ‖Q ε‖ ≤ 1 := by
    intro ε hε
    have hε_norm : ‖ε‖ ≤ 1 := (lpInfty_norm_le_iff zero_le_one).mpr fun n ↦ by
      rcases hε n with h | h <;> simp [h]
    have hu_norm : ‖P ε‖ ≤ 1 :=
      (P.le_opNorm ε).trans ((mul_le_mul hP_norm hε_norm (norm_nonneg ε) zero_le_one).trans_eq
        (one_mul 1))
    have hv_norm : ‖(ContinuousLinearMap.id ℝ LpInfty - P) ε‖ ≤ 1 :=
      ((ContinuousLinearMap.id ℝ LpInfty - P).le_opNorm ε).trans
        ((mul_le_mul hIP_norm hε_norm (norm_nonneg ε) zero_le_one).trans_eq (one_mul 1))
    refine (lpInfty_norm_le_iff zero_le_one).mpr fun n ↦ ?_
    have hQn : (Q ε) n = (P ε) n - ((ContinuousLinearMap.id ℝ LpInfty - P) ε) n := by
      simp only [hQ_apply, sub_apply, ContinuousLinearMap.coe_id', id_eq,
        lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hQn]; refine abs_sub_le_one_of_abs_add_eq_one
      ((lpInfty_norm_le_iff zero_le_one).mp hu_norm n)
      ((lpInfty_norm_le_iff zero_le_one).mp hv_norm n) ?_
    have hsum : (P ε) n + ((ContinuousLinearMap.id ℝ LpInfty - P) ε) n = ε n := by
      simp only [sub_apply, ContinuousLinearMap.coe_id', id_eq, lp.coeFn_sub, Pi.sub_apply]; ring
    rw [hsum]; rcases hε n with h | h <;> simp [h]
  have hQ_ball : ∀ x : LpInfty, ‖x‖ ≤ 1 → ‖Q x‖ ≤ 1 := by
    intro x hx; refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (‖Q‖ * 2 / δ)
    have hM_pos : 0 < M := by
      by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hM_gt
      have : 0 ≤ ‖Q‖ * 2 / δ := by positivity
      linarith
    have hM_cast_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    let ε : Fin M → LpInfty := fun k ↦ ⟨fun n ↦ signBit M (x n) k, memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩; rcases signBit_eq_one_or_neg_one M (x n) k with h | h <;> simp [h]⟩⟩
    let avg : LpInfty := ((M : ℝ)⁻¹) • ∑ k : Fin M, ε k
    have hdist : ‖x - avg‖ ≤ 2 / (M : ℝ) := by
      refine (lpInfty_norm_le_iff (by positivity)).mpr fun n ↦ ?_
      have havg_n : avg n = (M : ℝ)⁻¹ * ∑ k : Fin M, signBit M (x n) k := by
        dsimp only [avg]; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
        congr 1; simp only [Finset.sum_apply, lp.coeFn_sum]; rfl
      rw [lp.coeFn_sub, Pi.sub_apply, havg_n]
      exact abs_sub_avg_signBit_le hM_pos ((lpInfty_norm_le_iff zero_le_one).mp hx n)
    have hQavg : ‖Q avg‖ ≤ 1 := by
      dsimp only [avg]; rw [map_smul, map_sum, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hM_cast_pos.le)]
      calc (M : ℝ)⁻¹ * ‖∑ k : Fin M, Q (ε k)‖
        _ ≤ (M : ℝ)⁻¹ * ∑ k : Fin M, ‖Q (ε k)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM_cast_pos.le)
        _ ≤ (M : ℝ)⁻¹ * ∑ _k : Fin M, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
              hQ_sign (ε k) fun n ↦ signBit_eq_one_or_neg_one M (x n) k)
              (inv_nonneg.mpr hM_cast_pos.le)
        _ = 1 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            exact inv_mul_cancel₀ hM_cast_pos.ne'
    have hQdiff : ‖Q (x - avg)‖ ≤ δ := by
      calc ‖Q (x - avg)‖ ≤ ‖Q‖ * ‖x - avg‖ := Q.le_opNorm _
        _ ≤ ‖Q‖ * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left hdist (norm_nonneg Q)
        _ ≤ δ := by
            have h1 : ‖Q‖ * 2 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM_gt
            rw [mul_div_assoc', div_le_iff₀ hM_cast_pos]; linarith
    calc ‖Q x‖ = ‖Q (x - avg) + Q avg‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖Q (x - avg)‖ + ‖Q avg‖ := norm_add_le _ _
      _ ≤ δ + 1 := add_le_add hQdiff hQavg
      _ = 1 + δ := add_comm _ _
  have hQ_le : ∀ x : LpInfty, ‖Q x‖ ≤ ‖x‖ := fun x ↦ by
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have h1 := hQ_ball (‖x‖⁻¹ • x) (by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne'])
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le)] at h1
      exact ((inv_mul_le_iff₀ hnx).mp h1).trans_eq (mul_one _)
  exact
    { toLinearEquiv :=
        { toFun := Q, invFun := Q, left_inv := hQ_invol, right_inv := hQ_invol,
          map_add' := map_add Q, map_smul' := map_smul Q }
      norm_map' := fun x ↦ le_antisymm (hQ_le x) (by
        have h1 := hQ_le (Q x); rwa [hQ_invol] at h1) }

private def IsUnitFacetCenter (u : LpInfty) : Prop :=
  ‖u‖ = 1 ∧ ∀ x : LpInfty, ∃ c : ℝ,
    ‖u + ‖x - c • u‖⁻¹ • (x - c • u)‖ ≤ 1 ∧
    ‖u - ‖x - c • u‖⁻¹ • (x - c • u)‖ ≤ 1

private lemma isUnitFacetCenter_map_iff (e : LpInfty ≃ₗᵢ[ℝ] LpInfty) (u : LpInfty) :
    IsUnitFacetCenter (e u) ↔ IsUnitFacetCenter u := by
  simp only [IsUnitFacetCenter, e.norm_map]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨c, h1, h2⟩ := h (e x)
    have hnorm : ‖e x - c • e u‖ = ‖x - c • u‖ := by
      rw [← map_smul, ← map_sub, e.norm_map]
    refine ⟨c, ?_, ?_⟩
    · have heq : e u + ‖e x - c • e u‖⁻¹ • (e x - c • e u) =
          e (u + ‖x - c • u‖⁻¹ • (x - c • u)) := by
        rw [hnorm, map_add, map_smul, map_sub, map_smul]
      rwa [heq, e.norm_map] at h1
    · have heq : e u - ‖e x - c • e u‖⁻¹ • (e x - c • e u) =
          e (u - ‖x - c • u‖⁻¹ • (x - c • u)) := by
        rw [hnorm, map_sub, map_smul, map_sub, map_smul]
      rwa [heq, e.norm_map] at h2
  · obtain ⟨c, h1, h2⟩ := h (e.symm x)
    have hnorm : ‖x - c • e u‖ = ‖e.symm x - c • u‖ := by
      have : x - c • e u = e (e.symm x - c • u) := by
        rw [map_sub, map_smul, e.apply_symm_apply]
      rw [this, e.norm_map]
    refine ⟨c, ?_, ?_⟩
    · have heq : e u + ‖x - c • e u‖⁻¹ • (x - c • e u) =
          e (u + ‖e.symm x - c • u‖⁻¹ • (e.symm x - c • u)) := by
        rw [hnorm, map_add, map_smul, map_sub, map_smul, e.apply_symm_apply]
      rw [heq, e.norm_map]; exact h1
    · have heq : e u - ‖x - c • e u‖⁻¹ • (x - c • e u) =
          e (u - ‖e.symm x - c • u‖⁻¹ • (e.symm x - c • u)) := by
        rw [hnorm, map_sub, map_smul, map_sub, map_smul, e.apply_symm_apply]
      rw [heq, e.norm_map]; exact h2

private lemma isUnitFacetCenter_single_signed (m : ℕ) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    IsUnitFacetCenter (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ m s) := by
  classical
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by rw [lp.norm_single (by simp), Real.norm_eq_abs, hs_abs], fun x ↦ ?_⟩
  let u0 : LpInfty := lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ m s
  let v : LpInfty := x - (s * x m) • u0
  let w : LpInfty := ‖v‖⁻¹ • v
  have hw_norm : ‖w‖ ≤ 1 := by
    dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_le_one
  have hcoord : ∀ n : ℕ, |u0 n| + |w n| ≤ 1 := fun n ↦ by
    by_cases hnm : n = m
    · subst hnm
      have hu0n : u0 n = s := lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ n s
      have hvm : v n = 0 := by
        dsimp only [v]; rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, hu0n]; linear_combination -x n * hs_sq
      have hwm : w n = 0 := by dsimp only [w]; rw [lp.coeFn_smul, Pi.smul_apply, hvm, smul_zero]
      rw [hu0n, hwm, abs_zero, add_zero, hs_abs]
    · have hu0n : u0 n = 0 := lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ⊤ m s hnm
      have hwn : |w n| ≤ 1 := (lpInfty_norm_le_iff zero_le_one).mp hw_norm n
      rw [hu0n, abs_zero, zero_add]; exact hwn
  refine ⟨s * x m,
    (lpInfty_norm_le_iff zero_le_one).mpr fun n ↦ ?_,
    (lpInfty_norm_le_iff zero_le_one).mpr fun n ↦ ?_⟩
  · change |u0 n + w n| ≤ 1; exact (abs_add_le _ _).trans (hcoord n)
  · change |u0 n - w n| ≤ 1; exact (abs_sub _ _).trans (hcoord n)

private lemma isUnitFacetCenter_iff_single (u : LpInfty) :
    IsUnitFacetCenter u ↔ ∃ m : ℕ, u = lp.single ⊤ m 1 ∨ u = lp.single ⊤ m (-1) := by
  classical
  constructor
  · rintro ⟨hu1, hface⟩
    have h_exists : ∃ m : ℕ, |u m| = 1 := by
      by_contra hno; push Not at hno
      have hu_lt : ∀ n : ℕ, |u n| < 1 := fun n ↦
        lt_of_le_of_ne ((lpInfty_norm_le_iff zero_le_one).mp hu1.le n) (hno n)
      let x : LpInfty := ⟨fun n ↦ Real.sqrt (1 - |u n|), memℓp_infty ⟨1, by
        rintro _ ⟨n, rfl⟩; dsimp only
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_one.mpr (by linarith [abs_nonneg (u n)])⟩⟩
      obtain ⟨c, h1, h2⟩ := hface x
      let t : ℝ := ‖x - c • u‖⁻¹
      have ht : 0 < t := by
        have hpos : 0 < ‖x - c • u‖ := by
          refine norm_pos_iff.mpr fun h0 ↦ ?_
          have hciSup : (⨆ n : ℕ, |u n|) = 1 := by
            simpa only [lp.norm_eq_ciSup, Real.norm_eq_abs] using hu1
          obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
            (by rw [hciSup]; norm_num : (1 : ℝ) / 2 < ⨆ n, |u n|)
          have hxn := congrArg (fun z : LpInfty ↦ z n) h0
          simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            lp.coeFn_zero, Pi.zero_apply, sub_eq_zero] at hxn
          have hsq : (Real.sqrt (1 - |u n|)) ^ 2 = (c * u n) ^ 2 := by
            dsimp only [x] at hxn; rw [hxn]
          rw [Real.sq_sqrt (by linarith [hu_lt n]), mul_pow] at hsq
          let δ : ℝ := 1 - |u n|
          have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hu_lt n]
          have hδ_le_one : δ ≤ 1 := by dsimp only [δ]; linarith [abs_nonneg (u n)]
          have hun_sq : (u n) ^ 2 ≤ 1 := by
            rw [← sq_abs]; nlinarith [abs_nonneg (u n), hu_lt n]
          have hδ_le_csq : δ ≤ c ^ 2 := by
            have : δ = c ^ 2 * (u n) ^ 2 := hsq
            nlinarith [sq_nonneg c]
          obtain ⟨_, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
            (by rw [hciSup]; linarith : 1 - δ / 4 < ⨆ n, |u n|)
          dsimp only at hk
          have hxk := congrArg (fun z : LpInfty ↦ z k) h0
          simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            lp.coeFn_zero, Pi.zero_apply, sub_eq_zero] at hxk
          have hsqk : (Real.sqrt (1 - |u k|)) ^ 2 = (c * u k) ^ 2 := by
            dsimp only [x] at hxk; rw [hxk]
          rw [Real.sq_sqrt (by linarith [hu_lt k]), mul_pow] at hsqk
          have huk_half : (1 / 2 : ℝ) ≤ |u k| := by linarith
          have huk_sq : (1 / 2 : ℝ) ^ 2 ≤ (u k) ^ 2 := by
            rw [← sq_abs (u k)]; nlinarith [abs_nonneg (u k)]
          nlinarith
        exact inv_pos.mpr hpos
      have hbound : ∀ n : ℕ, t * |x n - c * u n| ≤ 1 - |u n| := fun n ↦ by
        have h1n := (lpInfty_norm_le_iff zero_le_one).mp h1 n
        have h2n := (lpInfty_norm_le_iff zero_le_one).mp h2 n
        simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, abs_le] at h1n h2n
        rw [← abs_of_pos ht, ← abs_mul, abs_le]
        rcases le_total 0 (u n) with hun | hun
        · rw [abs_of_nonneg hun]; constructor <;> linarith
        · rw [abs_of_nonpos hun]; constructor <;> linarith
      let ε : ℝ := if c = 0 then min (1 / 2) (t ^ 2 / 2)
        else min (1 / 4) (min (t * |c| / 8) ((|c| / 4) ^ 2))
      have hε_pos : 0 < ε := by
        dsimp only [ε]; split_ifs with hc0
        · positivity
        · have hc_pos : 0 < |c| := abs_pos.mpr hc0; positivity
      have hciSup : (⨆ n : ℕ, |u n|) = 1 := by
        simpa only [lp.norm_eq_ciSup, Real.norm_eq_abs] using hu1
      obtain ⟨_, ⟨n, rfl⟩, hn_gt⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
        (by rw [hciSup]; linarith : 1 - ε < ⨆ n, |u n|)
      let r : ℝ := 1 - |u n|
      have hr_pos : 0 < r := by dsimp only [r]; linarith [hu_lt n]
      have hr_lt : r < ε := by dsimp only [r]; linarith
      have hbn := hbound n
      change t * |Real.sqrt r - c * u n| ≤ r at hbn
      by_cases hc0 : c = 0
      · rw [hc0, zero_mul, sub_zero, abs_of_nonneg (Real.sqrt_nonneg r)] at hbn
        have hε_le : ε ≤ t ^ 2 / 2 := by
          dsimp only [ε]; simp only [hc0, ↓reduceIte]; exact min_le_right _ _
        have hsq : (t * Real.sqrt r) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by positivity) hbn 2
        rw [mul_pow, Real.sq_sqrt hr_pos.le] at hsq
        have htr : r < t ^ 2 / 2 := lt_of_lt_of_le hr_lt hε_le
        nlinarith
      · have hc_pos : 0 < |c| := abs_pos.mpr hc0
        have hε1 : ε ≤ 1 / 4 := by
          dsimp only [ε]; simp only [hc0, ↓reduceIte]; exact min_le_left _ _
        have hε2 : ε ≤ t * |c| / 8 := by
          dsimp only [ε]; simp only [hc0, ↓reduceIte]
          exact (min_le_right _ _).trans (min_le_left _ _)
        have hε3 : ε ≤ (|c| / 4) ^ 2 := by
          dsimp only [ε]; simp only [hc0, ↓reduceIte]
          exact (min_le_right _ _).trans (min_le_right _ _)
        have hsqrt_lt : Real.sqrt r < |c| / 4 := by
          have hsq : Real.sqrt r ^ 2 < (|c| / 4) ^ 2 := by rw [Real.sq_sqrt hr_pos.le]; linarith
          nlinarith [Real.sqrt_nonneg r]
        have hu_half : 1 / 2 < |u n| := by dsimp only [r] at hr_lt; linarith
        have hcu_gt : |c| / 2 < |c * u n| := by rw [abs_mul]; nlinarith
        have hdiff_gt : |c| / 4 < |Real.sqrt r - c * u n| := by
          have hrev := abs_sub_abs_le_abs_sub (c * u n) (Real.sqrt r)
          rw [abs_sub_comm, abs_of_nonneg (Real.sqrt_nonneg r)] at hrev
          linarith
        have hprod_gt : t * (|c| / 4) < t * |Real.sqrt r - c * u n| :=
          mul_lt_mul_of_pos_left hdiff_gt ht
        linarith
    obtain ⟨m, hm⟩ := h_exists
    have hzero_ne : ∀ k : ℕ, k ≠ m → u k = 0 := by
      intro k hkm
      obtain ⟨c, h1, h2⟩ := hface (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k 1)
      let v : LpInfty := lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k 1 - c • u
      have hv_pos : 0 < ‖v‖ := by
        refine norm_pos_iff.mpr fun hv0 ↦ ?_
        have hvk := congrArg (fun z : LpInfty ↦ z k) hv0
        have hvm := congrArg (fun z : LpInfty ↦ z m) hv0
        simp only [v, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ k 1,
          lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ⊤ k 1 (Ne.symm hkm),
          lp.coeFn_zero, Pi.zero_apply, sub_eq_zero] at hvk hvm
        have hc0 : c = 0 := by
          rcases abs_eq zero_le_one |>.mp hm with hum | hum <;> rw [hum] at hvm <;> linarith
        rw [hc0, zero_mul] at hvk; norm_num at hvk
      have ht : 0 < ‖v‖⁻¹ := inv_pos.mpr hv_pos
      have h1m := (lpInfty_norm_le_iff zero_le_one).mp h1 m
      have h2m := (lpInfty_norm_le_iff zero_le_one).mp h2 m
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ⊤ k 1 (Ne.symm hkm), abs_le] at h1m h2m
      have hc0 : c = 0 := by
        have h0 : ‖v‖⁻¹ * c = 0 := by
          rcases abs_eq zero_le_one |>.mp hm with hum | hum <;> rw [hum] at h1m h2m <;> linarith
        rcases mul_eq_zero.mp h0 with ht0 | hc
        · linarith
        · exact hc
      have hv_norm : ‖v‖ = 1 := by
        dsimp only [v]; rw [hc0, zero_smul, sub_zero, lp.norm_single (by simp), Real.norm_eq_abs,
          abs_one]
      have h1k := (lpInfty_norm_le_iff zero_le_one).mp h1 k
      have h2k := (lpInfty_norm_le_iff zero_le_one).mp h2 k
      rw [abs_le] at h1k h2k
      change -1 ≤ u k + ‖v‖⁻¹ * (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k 1 k - c * u k) ∧
        u k + ‖v‖⁻¹ * (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k 1 k - c * u k) ≤ 1 at h1k
      change -1 ≤ u k - ‖v‖⁻¹ * (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k 1 k - c * u k) ∧
        u k - ‖v‖⁻¹ * (lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ k 1 k - c * u k) ≤ 1 at h2k
      rw [hv_norm, inv_one, one_mul, lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ k 1,
        hc0, zero_mul, sub_zero] at h1k h2k
      linarith [h1k.1, h1k.2, h2k.1, h2k.2]
    rcases abs_eq zero_le_one |>.mp hm with hum | hum
    · refine ⟨m, Or.inl (Subtype.ext (funext fun k ↦ ?_))⟩
      by_cases hkm : k = m
      · subst hkm; simp [hum]
      · simp [hzero_ne k hkm, Pi.single_eq_of_ne hkm]
    · refine ⟨m, Or.inr (Subtype.ext (funext fun k ↦ ?_))⟩
      by_cases hkm : k = m
      · subst hkm; simp [hum]
      · simp [hzero_ne k hkm, Pi.single_eq_of_ne hkm]
  · rintro ⟨m, rfl | rfl⟩
    · exact isUnitFacetCenter_single_signed m (Or.inl rfl)
    · exact isUnitFacetCenter_single_signed m (Or.inr rfl)

/-- Botelho--Rao structure lemma (`main.tex:468-475`, [BR, Theorem 3.9]): every bi-contractive
projection `P` on `ℓ_∞ = lp (fun _ : ℕ ↦ ℝ) ⊤` is induced by an involutive permutation `τ : ℕ → ℕ`
and signs `σ : ℕ → {±1}` via `(P x) n = (x n + σ n * x (τ n)) / 2`. -/
theorem exists_involutive_representation_of_bicontractive_proj
    (P : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤)
    (hP_idem : ∀ x, P (P x) = P x)
    (hP_norm : ‖P‖ ≤ 1)
    (hIP_norm : ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) - P‖ ≤ 1) :
    ∃ (τ : ℕ → ℕ) (σ : ℕ → ℝ),
      (∀ n, τ (τ n) = n) ∧
      (∀ n, σ (τ n) = σ n) ∧
      (∀ n, σ n = 1 ∨ σ n = -1) ∧
      ∀ x n, (P x) n = (x n + σ n * x (τ n)) / 2 := by
  classical
  let eQ : LpInfty ≃ₗᵢ[ℝ] LpInfty :=
    involutionOfBicontractiveProj P hP_idem hP_norm hIP_norm
  have heQ_apply : ∀ x : LpInfty, eQ x = (2 : ℝ) • P x - x := fun _ ↦ rfl
  have heQ_invol : ∀ x : LpInfty, eQ (eQ x) = x := fun x ↦ by
    simp only [heQ_apply, map_sub, map_smul, hP_idem]; module
  have hex_single : ∀ m : ℕ, ∃ k : ℕ,
      eQ (lp.single ⊤ m 1) = lp.single ⊤ k 1 ∨ eQ (lp.single ⊤ m 1) = lp.single ⊤ k (-1) :=
    fun m ↦ (isUnitFacetCenter_iff_single (eQ (lp.single ⊤ m 1))).mp
      ((isUnitFacetCenter_map_iff eQ (lp.single ⊤ m 1)).mpr
        (isUnitFacetCenter_single_signed m (Or.inl rfl)))
  let τ : ℕ → ℕ := fun m ↦ Classical.choose (hex_single m)
  let σ : ℕ → ℝ := fun m ↦ if eQ (lp.single ⊤ m 1) = lp.single ⊤ (τ m) 1 then 1 else -1
  have hσ_sign : ∀ m : ℕ, σ m = 1 ∨ σ m = -1 := fun m ↦ by dsimp only [σ]; split_ifs <;> simp
  have heQ_single : ∀ m : ℕ, eQ (lp.single ⊤ m 1) = (σ m) • lp.single ⊤ (τ m) 1 := by
    intro m; have hm := Classical.choose_spec (hex_single m); dsimp only [σ, τ]
    split_ifs with hpos
    · rw [one_smul]; exact hpos
    · rcases hm with h1 | h2
      · exact absurd h1 hpos
      · refine Subtype.ext (funext fun k ↦ ?_)
        have h2k := congrArg (fun z : LpInfty ↦ z k) h2
        change (eQ (lp.single ⊤ m 1)) k =
          ((-1 : ℝ) • lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ (Classical.choose (hex_single m)) 1) k
        rw [h2k]; by_cases hk : k = Classical.choose (hex_single m)
        · subst hk; simp
        · simp
  have hcomp : ∀ m : ℕ, lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ m 1 =
      (σ m * σ (τ m)) • lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ (τ (τ m)) 1 := fun m ↦ by
    calc lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ m 1
      _ = eQ (eQ (lp.single ⊤ m 1)) := (heQ_invol _).symm
      _ = (σ m * σ (τ m)) • lp.single ⊤ (τ (τ m)) 1 := by
          rw [heQ_single, map_smul, heQ_single, smul_smul]
  have hτ_invol : ∀ m : ℕ, τ (τ m) = m := by
    intro m
    have hval := congrArg (fun z : LpInfty ↦ z (τ (τ m))) (hcomp m)
    rw [lp.coeFn_smul, Pi.smul_apply, lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ (τ (τ m)) 1,
      smul_eq_mul, mul_one] at hval
    by_contra hne
    rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) ⊤ m 1 hne] at hval
    rcases mul_eq_zero.mp hval.symm with hsm | hstm
    · rcases hσ_sign m with h | h <;> linarith
    · rcases hσ_sign (τ m) with h | h <;> linarith
  have hσ_invol : ∀ m : ℕ, σ (τ m) = σ m := by
    intro m
    have hval := congrArg (fun z : LpInfty ↦ z m) (hcomp m)
    rw [hτ_invol m, lp.coeFn_smul, Pi.smul_apply,
      lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ m 1, smul_eq_mul, mul_one] at hval
    rcases hσ_sign m with hm | hm <;> rcases hσ_sign (τ m) with htm | htm <;>
      rw [hm, htm] at hval ⊢ <;> linarith
  have heQ_coord_image : ∀ (x : LpInfty) (m : ℕ), (eQ x) (τ m) = σ m * x m := by
    intro x m
    obtain ⟨c, h1, h2⟩ := (isUnitFacetCenter_single_signed m (Or.inl rfl)).2 x
    let v : LpInfty := x - c • lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ m 1
    by_cases hv0 : v = 0
    · have hxm : x m = c := by
        have := congrArg (fun z : LpInfty ↦ z m) hv0
        simp only [v, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ m 1, mul_one, lp.coeFn_zero, Pi.zero_apply,
          sub_eq_zero] at this
        exact this
      have hev : eQ x = c • eQ (lp.single ⊤ m 1) := by
        have hx_eq : x = c • lp.single (E := fun _ : ℕ ↦ ℝ) ⊤ m 1 := sub_eq_zero.mp hv0
        rw [hx_eq, map_smul]
      rw [hev, heQ_single m, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
        lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ (τ m) 1, smul_eq_mul, smul_eq_mul,
        mul_one, hxm]; ring
    · have ht : 0 < ‖v‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hv0)
      have h1m := (lpInfty_norm_le_iff zero_le_one).mp h1 m
      have h2m := (lpInfty_norm_le_iff zero_le_one).mp h2 m
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ m 1, abs_le]
        at h1m h2m
      have hcx : c = x m := by
        have h0 : ‖v‖⁻¹ * (x m - c * 1) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with ht0 | hd <;> linarith
      have he1 : ‖eQ (lp.single ⊤ m 1) + ‖v‖⁻¹ • (eQ x - c • eQ (lp.single ⊤ m 1))‖ ≤ 1 := by
        have heq : eQ (lp.single ⊤ m 1) + ‖v‖⁻¹ • (eQ x - c • eQ (lp.single ⊤ m 1)) =
            eQ (lp.single ⊤ m 1 + ‖v‖⁻¹ • (x - c • lp.single ⊤ m 1)) := by
          rw [map_add, map_smul, map_sub, map_smul]
        rw [heq, eQ.norm_map]; exact h1
      have he2 : ‖eQ (lp.single ⊤ m 1) - ‖v‖⁻¹ • (eQ x - c • eQ (lp.single ⊤ m 1))‖ ≤ 1 := by
        have heq : eQ (lp.single ⊤ m 1) - ‖v‖⁻¹ • (eQ x - c • eQ (lp.single ⊤ m 1)) =
            eQ (lp.single ⊤ m 1 - ‖v‖⁻¹ • (x - c • lp.single ⊤ m 1)) := by
          rw [map_sub, map_smul, map_sub, map_smul]
        rw [heq, eQ.norm_map]; exact h2
      rw [heQ_single m] at he1 he2
      have he1' := (lpInfty_norm_le_iff zero_le_one).mp he1 (τ m)
      have he2' := (lpInfty_norm_le_iff zero_le_one).mp he2 (τ m)
      simp only [lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, lp.single_apply_self (E := fun _ : ℕ ↦ ℝ) ⊤ (τ m) 1,
        mul_one, abs_le] at he1' he2'
      rcases hσ_sign m with hsm | hsm <;> rw [hsm] at he1' he2' ⊢
      · have h0 : ‖v‖⁻¹ * ((eQ x) (τ m) - c * 1) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with ht0 | hd <;> linarith
      · have h0 : ‖v‖⁻¹ * ((eQ x) (τ m) - c * (-1)) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with ht0 | hd <;> linarith
  refine ⟨τ, σ, hτ_invol, hσ_invol, hσ_sign, fun x n ↦ ?_⟩
  have hQn : (eQ x) n = σ n * x (τ n) := by
    calc (eQ x) n = (eQ x) (τ (τ n)) := by rw [hτ_invol n]
      _ = σ (τ n) * x (τ n) := heQ_coord_image x (τ n)
      _ = σ n * x (τ n) := by rw [hσ_invol n]
  have hQdef : (eQ x) n = 2 * (P x) n - x n := by
    simp only [heQ_apply, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

end BotelhoRao

section WeakStarAndBicontractiveRange

private noncomputable abbrev lpCoordTop : TopologicalSpace LpInfty :=
  TopologicalSpace.induced (fun x : LpInfty ↦ (x : ℕ → ℝ)) Pi.topologicalSpace

private lemma lpCoordTop_le :
    (UniformSpace.toTopologicalSpace : TopologicalSpace LpInfty) ≤ lpCoordTop := by
  rw [← continuous_id_iff_le]
  exact continuous_induced_rng.mpr
    (continuous_pi fun n ↦ (lp.lipschitzWith_one_eval ⊤ n).continuous)

private lemma lpCoordTop_isClosed_to_norm {S : Set LpInfty}
    (hS : @IsClosed LpInfty lpCoordTop S) : IsClosed S := by
  have hopen : @IsOpen LpInfty lpCoordTop Sᶜ := by
    let _ : TopologicalSpace LpInfty := lpCoordTop
    exact isOpen_compl_iff.mpr hS
  exact isOpen_compl_iff.mp (lpCoordTop_le _ hopen)

private lemma continuous_lpCoordTop_eval (n : ℕ) :
    @Continuous LpInfty ℝ lpCoordTop inferInstance (fun x : LpInfty ↦ x n) := by
  let _ : TopologicalSpace LpInfty := lpCoordTop
  exact (continuous_apply n).comp continuous_induced_dom

private lemma lpCoordTop_isClosed_linear_eq (n m : ℕ) (c : ℝ) :
    @IsClosed LpInfty lpCoordTop {y : LpInfty | y n - c * y m = 0} := by
  let _ : TopologicalSpace LpInfty := lpCoordTop
  exact isClosed_singleton.preimage ((continuous_lpCoordTop_eval n).sub
    ((continuous_const_mul c).comp (continuous_lpCoordTop_eval m)))

private lemma lpCoordTop_isCompact_closedBall (R : ℝ) :
    @IsCompact LpInfty lpCoordTop (closedBall (0 : LpInfty) R) := by
  let _ : TopologicalSpace LpInfty := lpCoordTop
  by_cases hR : R < 0
  · rw [closedBall_eq_empty.mpr hR]; exact isCompact_empty
  · push Not at hR
    have hind : Topology.IsInducing (fun x : LpInfty ↦ (x : ℕ → ℝ)) := ⟨rfl⟩
    rw [hind.isCompact_iff]
    have himg : (fun x : LpInfty ↦ (x : ℕ → ℝ)) '' closedBall (0 : LpInfty) R =
        Set.pi univ (fun _ : ℕ ↦ Icc (-R) R) := by
      ext f; simp only [mem_image, mem_closedBall_zero_iff, lpInfty_norm_le_iff hR, mem_univ_pi,
        mem_Icc, abs_le]
      exact ⟨by rintro ⟨x, hx, rfl⟩ n; exact hx n, fun hf ↦ ⟨⟨f, memℓp_infty ⟨R, by
        rintro _ ⟨n, rfl⟩; dsimp only; rw [Real.norm_eq_abs, abs_le]; exact hf n⟩⟩, hf, rfl⟩⟩
    rw [himg]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma lpCoordTop_isClosed_closedBall (x : LpInfty) (r : ℝ) :
    @IsClosed LpInfty lpCoordTop (closedBall x r) := by
  let _ : TopologicalSpace LpInfty := lpCoordTop
  by_cases hr : r < 0
  · rw [closedBall_eq_empty.mpr hr]; exact isClosed_empty
  · push Not at hr
    have heq : closedBall x r =
        ⋂ n : ℕ, (fun y : LpInfty ↦ y n) ⁻¹' Icc (x n - r) (x n + r) := by
      ext y; simp only [mem_closedBall, dist_eq_norm, lpInfty_norm_le_iff hr, lp.coeFn_sub,
        Pi.sub_apply, abs_le, mem_iInter, mem_preimage, mem_Icc]
      exact forall_congr' fun n ↦ ⟨by rintro ⟨h1, h2⟩; constructor <;> linarith,
        by rintro ⟨h1, h2⟩; constructor <;> linarith⟩
    rw [heq]; exact isClosed_iInter fun n ↦ isClosed_Icc.preimage (continuous_lpCoordTop_eval n)

private abbrev X₂ := PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)
private noncomputable abbrev LpInfty2 := lp (fun _ : ℕ ↦ X₂) ⊤

private noncomputable def lpTopFamilySubspace (Y : ℕ → Submodule ℝ X₂) : Submodule ℝ LpInfty2 where
  carrier := {z | ∀ n : ℕ, z n ∈ Y n}
  zero_mem' n := (Y n).zero_mem
  add_mem' hx hy n := (Y n).add_mem (hx n) (hy n)
  smul_mem' c _ hx n := (Y n).smul_mem c (hx n)

private lemma isClosed_lpTopFamilySubspace {Y : ℕ → Submodule ℝ X₂}
    (hYclosed : ∀ n : ℕ, IsClosed (Y n : Set X₂)) :
    IsClosed (lpTopFamilySubspace Y : Set LpInfty2) := by
  have heq : (lpTopFamilySubspace Y : Set LpInfty2) =
      ⋂ n : ℕ, (fun z : LpInfty2 ↦ z n) ⁻¹' (Y n : Set X₂) :=
    Set.ext fun _ ↦ by rw [mem_iInter]; rfl
  rw [heq]; exact isClosed_iInter fun n ↦
    (hYclosed n).preimage (lp.lipschitzWith_one_eval ⊤ n).continuous

private lemma hasStrongPropertyR1_lpTopFamilySubspace {Y : ℕ → Submodule ℝ X₂}
    (hYclosed : ∀ n : ℕ, IsClosed (Y n : Set X₂))
    (hSR1 : ∀ n : ℕ, HasStrongPropertyR1 X₂ (Y n : Set X₂) (finiteSets X₂)) :
    HasStrongPropertyR1 LpInfty2 (lpTopFamilySubspace Y : Set LpInfty2) (finiteSets LpInfty2) := by
  have hYfam_set : (lpTopFamilySubspace Y : Set LpInfty2) ∈ closedConvexSets LpInfty2 :=
    ⟨⟨0, (lpTopFamilySubspace Y).zero_mem⟩, isClosed_lpTopFamilySubspace hYclosed,
      (lpTopFamilySubspace Y).convex⟩
  have hR1 : HasPropertyR1 LpInfty2 (lpTopFamilySubspace Y : Set LpInfty2)
      (finiteSets LpInfty2) := by
    refine (hasPropertyR1_iff_strict hYfam_set (finiteSets_subset_closedBoundedSets LpInfty2)).mpr
      fun y₀ hy₀ F ⟨hFne, hFfin⟩ r₁ r₂ hr₁ hr₂ hlt ⟨z₀, hz₀S, hz₀Y⟩ ↦ ?_
    let sl : ℕ → Set X₂ := fun n ↦ (fun x : LpInfty2 ↦ x n) '' F
    have hsl : ∀ n, sl n ∈ finiteSets X₂ := fun n ↦ ⟨hFne.image _, hFfin.image _⟩
    have hex : ∀ n : ℕ,
        ∃ w ∈ (Y n : Set X₂) ∩ closedBall (y₀ n) r₁ ∩ ballIntersectionSet (sl n) r₂, True := by
      intro n
      obtain ⟨w, hw⟩ := (hasPropertyR1_iff_strict
        ⟨⟨0, (Y n).zero_mem⟩, hYclosed n, (Y n).convex⟩ (finiteSets_subset_closedBoundedSets X₂)).mp
        (hSR1 n).hasPropertyR1 (y₀ n) (hy₀ n) (sl n) (hsl n) r₁ r₂ hr₁ hr₂
        ((chebyshevRadius_image_le _ (fun a b ↦ lp.norm_apply_le_norm top_ne_zero (a - b) n)
          y₀ hFne hFfin.isBounded).trans_lt hlt)
        ⟨z₀ n, (chebyshevRadius_image_le _ (fun a b ↦ lp.norm_apply_le_norm top_ne_zero (a - b) n)
          z₀ hFne hFfin.isBounded).trans hz₀S, hz₀Y n⟩
      exact ⟨w, hw, trivial⟩
    choose w hw _ using hex
    have hw_mem : Memℓp w ⊤ := memℓp_infty ⟨‖y₀‖ + r₁, by
      rintro _ ⟨n, rfl⟩
      calc ‖w n‖ ≤ ‖y₀ n‖ + ‖w n - y₀ n‖ := norm_le_insert' (w n) (y₀ n)
        _ ≤ ‖y₀‖ + r₁ := add_le_add (lp.norm_apply_le_norm top_ne_zero y₀ n)
            (mem_closedBall_iff_norm.mp (hw n).1.2)⟩
    refine ⟨⟨w, hw_mem⟩, ⟨fun n ↦ (hw n).1.1, mem_closedBall_iff_norm.mpr
      (lp.norm_le_of_forall_le hr₁.le fun n ↦ mem_closedBall_iff_norm.mp (hw n).1.2)⟩, ?_⟩
    refine (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦
      lp.norm_le_of_forall_le hr₂.le fun n ↦ ?_
    exact (chebyshevRadius_le_iff (hsl n).1 (hsl n).2.isBounded).mp (hw n).2 (b n) ⟨b, hb, rfl⟩
  have htfae := (hasStrongPropertyR1_tfae (isClosed_lpTopFamilySubspace hYclosed)
    (finiteSets_subset_closedBoundedSets LpInfty2)
    (fun F hF v _ ↦ ⟨hF.1.image _, hF.2.image _⟩)
    (fun F hF c _ ↦ ⟨hF.1.image _, hF.2.image _⟩)).out 2 1
  refine htfae.mp ⟨hR1, fun F ⟨hFne, hFfin⟩ ↦ ?_⟩
  let sl : ℕ → Set X₂ := fun n ↦ (fun x : LpInfty2 ↦ x n) '' F
  have hsl : ∀ n, sl n ∈ finiteSets X₂ := fun n ↦ ⟨hFne.image _, hFfin.image _⟩
  have hex : ∀ n : ℕ,
      ∃ y ∈ relChebyshevCenter ((Y n : Set X₂) ∩ closedBall (0 : X₂) 1) (sl n), True := fun n ↦
    let ⟨y, hy⟩ := (hSR1 n).hasRestrictedCenterProperty_closedBall (hYclosed n)
      (finiteSets_subset_closedBoundedSets X₂) (sl n) (hsl n)
    ⟨y, hy, trivial⟩
  choose y hy _ using hex
  have hy_mem : Memℓp y ⊤ := memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩; exact mem_closedBall_zero_iff.mp (hy n).1.2⟩
  let BYfam : Set LpInfty2 := (lpTopFamilySubspace Y : Set LpInfty2) ∩ closedBall 0 1
  have hBYne : BYfam.Nonempty :=
    ⟨0, (lpTopFamilySubspace Y).zero_mem, mem_closedBall_self zero_le_one⟩
  have hy₀BY : (⟨y, hy_mem⟩ : LpInfty2) ∈ BYfam := ⟨fun n ↦ (hy n).1.1, mem_closedBall_zero_iff.mpr
    (lp.norm_le_of_forall_le zero_le_one fun n ↦ mem_closedBall_zero_iff.mp (hy n).1.2)⟩
  refine ⟨⟨y, hy_mem⟩, hy₀BY, le_antisymm ?_
    (relChebyshevRadius_le_chebyshevRadius hFne hFfin.isBounded hy₀BY)⟩
  refine (le_relChebyshevRadius_iff hBYne hFne hFfin.isBounded).mpr
    fun z hz ↦ (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦ ?_
  refine lp.norm_le_of_forall_le (chebyshevRadius_nonneg hFne hFfin.isBounded) fun n ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply]
  have hz_n : z n ∈ (Y n : Set X₂) ∩ closedBall (0 : X₂) 1 := ⟨hz.1 n, mem_closedBall_zero_iff.mpr
    ((lp.norm_apply_le_norm top_ne_zero z n).trans (mem_closedBall_zero_iff.mp hz.2))⟩
  calc ‖y n - b n‖
    _ ≤ chebyshevRadius (y n) (sl n) :=
        norm_sub_le_chebyshevRadius (hsl n).2.isBounded ⟨b, hb, rfl⟩
    _ = relChebyshevRadius ((Y n : Set X₂) ∩ closedBall (0 : X₂) 1) (sl n) := (hy n).2
    _ ≤ chebyshevRadius (z n) (sl n) :=
        relChebyshevRadius_le_chebyshevRadius (hsl n).1 (hsl n).2.isBounded hz_n
    _ ≤ chebyshevRadius z F :=
        chebyshevRadius_image_le _ (fun a c ↦ lp.norm_apply_le_norm top_ne_zero (a - c) n)
          z hFne hFfin.isBounded

private inductive PairCase
  | diag
  | antiDiag
  | zero
  deriving DecidableEq

private noncomputable def pairIdx (τ : ℕ → ℕ) (σ : ℕ → ℝ) (n : ℕ) : PairCase :=
  if n ≤ τ n ∧ σ n = 1 then .diag else if n < τ n ∧ σ n = -1 then .antiDiag else .zero

private lemma pairIdx_eq_diag {τ : ℕ → ℕ} {σ : ℕ → ℝ} {n : ℕ} (h : n ≤ τ n ∧ σ n = 1) :
    pairIdx τ σ n = .diag := by
  dsimp only [pairIdx]; simp only [h, and_self, ↓reduceIte]

private lemma pairIdx_eq_antiDiag {τ : ℕ → ℕ} {σ : ℕ → ℝ} {n : ℕ} (h : n < τ n ∧ σ n = -1) :
    pairIdx τ σ n = .antiDiag := by
  dsimp only [pairIdx]; split_ifs with h1
  · linarith [h.2, h1.2]
  · rfl

private lemma pairIdx_eq_zero {τ : ℕ → ℕ} {σ : ℕ → ℝ} {n : ℕ}
    (h1 : ¬(n ≤ τ n ∧ σ n = 1)) (h2 : ¬(n < τ n ∧ σ n = -1)) :
    pairIdx τ σ n = .zero := by
  dsimp only [pairIdx]; simp only [h1, h2, ↓reduceIte]

private noncomputable def pairInvolCoord (τ : ℕ → ℕ) (σ : ℕ → ℝ) (x : LpInfty) (n : ℕ) : X₂ :=
  match pairIdx τ σ n with
  | .diag => WithLp.toLp ⊤ (![x n, x (τ n)] : Fin 2 → ℝ)
  | .antiDiag => WithLp.toLp ⊤ (![x n, x (τ n)] : Fin 2 → ℝ)
  | .zero => if τ n = n then WithLp.toLp ⊤ (![x n, 0] : Fin 2 → ℝ) else 0

private lemma pairInvolCoord_norm_le (τ : ℕ → ℕ) (σ : ℕ → ℝ) (x : LpInfty) (n : ℕ) :
    ‖pairInvolCoord τ σ x n‖ ≤ ‖x‖ := by
  dsimp only [pairInvolCoord]
  rcases pairIdx τ σ n with _ | _ | _
  · exact (piLpTop2_norm_le_iff (norm_nonneg x)).mpr
      ⟨(lpInfty_norm_le_iff (norm_nonneg x)).mp le_rfl n,
       (lpInfty_norm_le_iff (norm_nonneg x)).mp le_rfl (τ n)⟩
  · exact (piLpTop2_norm_le_iff (norm_nonneg x)).mpr
      ⟨(lpInfty_norm_le_iff (norm_nonneg x)).mp le_rfl n,
       (lpInfty_norm_le_iff (norm_nonneg x)).mp le_rfl (τ n)⟩
  · split_ifs
    · exact (piLpTop2_norm_le_iff (norm_nonneg x)).mpr
        ⟨(lpInfty_norm_le_iff (norm_nonneg x)).mp le_rfl n, by simp [norm_nonneg]⟩
    · rw [norm_zero]; exact norm_nonneg x

private noncomputable def pairInvolFun (τ : ℕ → ℕ) (σ : ℕ → ℝ) (x : LpInfty) : LpInfty2 :=
  ⟨pairInvolCoord τ σ x,
    memℓp_infty ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact pairInvolCoord_norm_le τ σ x n⟩⟩

private noncomputable def pairInvolEmbedding (τ : ℕ → ℕ) (σ : ℕ → ℝ)
    (hτ : ∀ n, τ (τ n) = n) (hσ_invol : ∀ n, σ (τ n) = σ n)
    (hσ_sign : ∀ n, σ n = 1 ∨ σ n = -1) :
    LpInfty →ₗᵢ[ℝ] LpInfty2 where
  toFun := pairInvolFun τ σ
  map_add' x y := by
    refine Subtype.ext (funext fun n ↦ ?_)
    change pairInvolCoord τ σ (x + y) n = pairInvolCoord τ σ x n + pairInvolCoord τ σ y n
    dsimp only [pairInvolCoord]
    rcases pairIdx τ σ n with _ | _ | _
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
    · split_ifs <;> [ext i; skip] <;> [fin_cases i; skip] <;> simp
  map_smul' c x := by
    refine Subtype.ext (funext fun n ↦ ?_)
    change pairInvolCoord τ σ (c • x) n = c • pairInvolCoord τ σ x n
    dsimp only [pairInvolCoord]
    rcases pairIdx τ σ n with _ | _ | _
    · ext i; fin_cases i <;> simp
    · ext i; fin_cases i <;> simp
    · split_ifs <;> [ext i; skip] <;> [fin_cases i; skip] <;> simp
  norm_map' x := by
    change ‖pairInvolFun τ σ x‖ = ‖x‖
    refine le_antisymm
      (lp.norm_le_of_forall_le (norm_nonneg x) fun n ↦ pairInvolCoord_norm_le τ σ x n)
      ((lpInfty_norm_le_iff (norm_nonneg _)).mpr fun k ↦ ?_)
    have hcoord : ∀ n : ℕ, ‖pairInvolCoord τ σ x n‖ ≤ ‖pairInvolFun τ σ x‖ :=
      fun n ↦ lp.norm_apply_le_norm top_ne_zero (pairInvolFun τ σ x) n
    rcases hσ_sign k with hsk | hsk
    · by_cases hk : k ≤ τ k
      · have h1 := hcoord k; dsimp only [pairInvolCoord] at h1
        rw [pairIdx_eq_diag ⟨hk, hsk⟩] at h1
        exact ((piLpTop2_norm_le_iff (norm_nonneg _)).mp h1).1
      · have h1 := hcoord (τ k); dsimp only [pairInvolCoord] at h1
        rw [pairIdx_eq_diag ⟨by rw [hτ k]; omega, (hσ_invol k).trans hsk⟩] at h1
        have h2 := ((piLpTop2_norm_le_iff (norm_nonneg _)).mp h1).2
        simpa only [PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hτ k] using h2
    · rcases lt_trichotomy k (τ k) with hk | hk | hk
      · have h1 := hcoord k; dsimp only [pairInvolCoord] at h1
        rw [pairIdx_eq_antiDiag ⟨hk, hsk⟩] at h1
        exact ((piLpTop2_norm_le_iff (norm_nonneg _)).mp h1).1
      · have h1 := hcoord k; dsimp only [pairInvolCoord] at h1
        rw [pairIdx_eq_zero (fun h ↦ by linarith [hsk, h.2]) (fun h ↦ by have := h.1; omega)] at h1
        simp only [hk.symm, ↓reduceIte] at h1
        exact ((piLpTop2_norm_le_iff (norm_nonneg _)).mp h1).1
      · have h1 := hcoord (τ k); dsimp only [pairInvolCoord] at h1
        rw [pairIdx_eq_antiDiag ⟨by rw [hτ k]; exact hk, (hσ_invol k).trans hsk⟩] at h1
        have h2 := ((piLpTop2_norm_le_iff (norm_nonneg _)).mp h1).2
        simpa only [PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero, hτ k] using h2

/-- Theorem 3.3 (`\label{T9}`, `main.tex:477-479`): if `P` is a bi-contractive projection on
`ℓ_∞ = lp (fun _ : ℕ ↦ ℝ) ⊤`, then `(ℓ_∞, range P, ℱ(ℓ_∞))` exhibits strong property-$(R_1)$. -/
theorem hasStrongPropertyR1_range_bicontractive_proj
    (P : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤)
    (hP_idem : ∀ x, P (P x) = P x)
    (hP_norm : ‖P‖ ≤ 1)
    (hIP_norm : ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) - P‖ ≤ 1) :
    HasStrongPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤)
      (LinearMap.range P.toLinearMap : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))
      (finiteSets (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  obtain ⟨τ, σ, hτ, hσ_invol, hσ_sign, hP_rep⟩ :=
    exists_involutive_representation_of_bicontractive_proj P hP_idem hP_norm hIP_norm
  have hmem_range : ∀ y : LpInfty,
      y ∈ (LinearMap.range P.toLinearMap : Set LpInfty) ↔ ∀ n : ℕ, y n = σ n * y (τ n) := by
    intro y; rw [SetLike.mem_coe, LinearMap.mem_range]
    refine ⟨?_, fun hy ↦ ⟨y, by ext n; change (P y) n = y n; rw [hP_rep y n, ← hy n]; ring⟩⟩
    rintro ⟨x, rfl⟩ n; change (P x) n = σ n * (P x) (τ n)
    rw [hP_rep x n, hP_rep x (τ n), hτ n, hσ_invol n]
    rcases hσ_sign n with hs | hs <;> rw [hs] <;> ring
  let Y : ℕ → Submodule ℝ X₂ := fun n ↦
    match pairIdx τ σ n with
    | .diag => diagSubspace2
    | .antiDiag => antiDiagSubspace2
    | .zero => ⊥
  have hY_closed : ∀ n : ℕ, IsClosed (Y n : Set X₂) := fun n ↦ by
    dsimp only [Y]; rcases pairIdx τ σ n with _ | _ | _
    · exact diagSubspace2.isClosed_of_finiteDimensional
    · exact antiDiagSubspace2.isClosed_of_finiteDimensional
    · exact isClosed_singleton
  have hY_SR1 : ∀ n : ℕ, HasStrongPropertyR1 X₂ (Y n : Set X₂) (finiteSets X₂) := fun n ↦ by
    dsimp only [Y]; rcases pairIdx τ σ n with _ | _ | _
    · exact hasStrongPropertyR1_diagSubspace2
    · exact hasStrongPropertyR1_antiDiagSubspace2
    · exact hasStrongPropertyR1_bot_finiteSets
  let Φ := pairInvolEmbedding τ σ hτ hσ_invol hσ_sign
  have himg : Φ '' (LinearMap.range P.toLinearMap : Set LpInfty) =
      (lpTopFamilySubspace Y : Set LpInfty2) := by
    ext z; rw [mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩ n
      have hy' := (hmem_range y).mp hy
      change pairInvolCoord τ σ y n ∈ Y n
      dsimp only [pairInvolCoord, Y]
      rcases h : pairIdx τ σ n with _ | _ | _
      · have hc : n ≤ τ n ∧ σ n = 1 := by
          dsimp only [pairIdx] at h; split_ifs at h with h1 _; exact h1
        rw [mem_diagSubspace2_iff]; simp [hy' n, hc.2]
      · have hc : n < τ n ∧ σ n = -1 := by
          dsimp only [pairIdx] at h; split_ifs at h with _ h2; exact h2
        rw [mem_antiDiagSubspace2_iff]; have := hy' n; rw [hc.2] at this; simp [this]
      · split_ifs with htn
        · rw [Submodule.mem_bot]
          have hs : σ n = -1 := by
            rcases hσ_sign n with hs1 | hs2
            · have h0 := pairIdx_eq_diag ⟨htn.ge, hs1⟩; rw [h] at h0; cases h0
            · exact hs2
          have hyn0 : y n = 0 := by have := hy' n; rw [htn, hs] at this; linarith
          ext i; fin_cases i <;> simp [hyn0]
        · exact (⊥ : Submodule ℝ X₂).zero_mem
    · intro hz
      let y_fn : ℕ → ℝ := fun n ↦
        match pairIdx τ σ n with
        | .diag => (z n) 0
        | .antiDiag => (z n) 0
        | .zero => if τ n < n then (z (τ n)) 1 else 0
      have hy_mem : Memℓp y_fn ⊤ := memℓp_infty ⟨‖z‖, by
        rintro _ ⟨n, rfl⟩; dsimp only [y_fn]
        rcases pairIdx τ σ n with _ | _ | _
        · exact ((piLpTop2_norm_le_iff (norm_nonneg z)).mp
            (lp.norm_apply_le_norm top_ne_zero z n)).1
        · exact ((piLpTop2_norm_le_iff (norm_nonneg z)).mp
            (lp.norm_apply_le_norm top_ne_zero z n)).1
        · split_ifs
          · exact ((piLpTop2_norm_le_iff (norm_nonneg z)).mp
              (lp.norm_apply_le_norm top_ne_zero z (τ n))).2
          · rw [norm_zero]; exact norm_nonneg z⟩
      let y : LpInfty := ⟨y_fn, hy_mem⟩
      have hyP : y ∈ (LinearMap.range P.toLinearMap : Set LpInfty) := by
        rw [hmem_range]; intro n
        change y_fn n = σ n * y_fn (τ n); dsimp only [y_fn]
        rcases hσ_sign n with hsn | hsn
        · have hstn : σ (τ n) = 1 := (hσ_invol n).trans hsn
          rcases lt_trichotomy n (τ n) with hlt | heq | hgt
          · have hidx1 : pairIdx τ σ n = .diag := pairIdx_eq_diag ⟨hlt.le, hsn⟩
            have hidx2 : pairIdx τ σ (τ n) = .zero :=
              pairIdx_eq_zero (by rw [hτ n]; omega) (by rw [hτ n]; omega)
            have hzn := hz n; dsimp only [Y] at hzn; rw [hidx1, mem_diagSubspace2_iff] at hzn
            simp [hidx1, hidx2, hτ n, hlt, hsn, hzn]
          · have hidx1 : pairIdx τ σ n = .diag := pairIdx_eq_diag ⟨heq.le, hsn⟩
            rw [← heq]; simp [hidx1, hsn]
          · have hidx1 : pairIdx τ σ n = .zero := pairIdx_eq_zero (by omega) (by omega)
            have hidx2 : pairIdx τ σ (τ n) = .diag :=
              pairIdx_eq_diag ⟨by rw [hτ n]; exact hgt.le, hstn⟩
            have hztn := hz (τ n); dsimp only [Y] at hztn
            rw [hidx2, mem_diagSubspace2_iff] at hztn
            simp [hidx1, hidx2, hgt, hsn, hztn]
        · have hstn : σ (τ n) = -1 := (hσ_invol n).trans hsn
          rcases lt_trichotomy n (τ n) with hlt | heq | hgt
          · have hidx1 : pairIdx τ σ n = .antiDiag := pairIdx_eq_antiDiag ⟨hlt, hsn⟩
            have hidx2 : pairIdx τ σ (τ n) = .zero :=
              pairIdx_eq_zero (fun h ↦ by linarith [hstn, h.2])
                (fun h ↦ by have := h.1; rw [hτ n] at this; omega)
            have hzn := hz n; dsimp only [Y] at hzn; rw [hidx1, mem_antiDiagSubspace2_iff] at hzn
            simp [hidx1, hidx2, hτ n, hlt, hsn, hzn]
          · have hidx1 : pairIdx τ σ n = .zero :=
              pairIdx_eq_zero (fun h ↦ by linarith [hsn, h.2]) (fun h ↦ by have := h.1; omega)
            rw [← heq]; simp [hidx1, ← heq]
          · have hidx1 : pairIdx τ σ n = .zero :=
              pairIdx_eq_zero (fun h ↦ by linarith [hsn, h.2]) (fun h ↦ by have := h.1; omega)
            have hidx2 : pairIdx τ σ (τ n) = .antiDiag :=
              pairIdx_eq_antiDiag ⟨by rw [hτ n]; exact hgt, hstn⟩
            have hztn := hz (τ n); dsimp only [Y] at hztn
            rw [hidx2, mem_antiDiagSubspace2_iff] at hztn
            simp [hidx1, hidx2, hgt, hsn, hztn]
      refine ⟨y, hyP, Subtype.ext (funext fun n ↦ ?_)⟩
      change pairInvolCoord τ σ y n = z n
      have hzn := hz n; dsimp only [pairInvolCoord, Y] at hzn ⊢
      rcases h : pairIdx τ σ n with _ | _ | _
      · rw [h, mem_diagSubspace2_iff] at hzn
        have hc : n ≤ τ n ∧ σ n = 1 := by
          dsimp only [pairIdx] at h; split_ifs at h with h1 _; exact h1
        have hyn : y n = (z n) 0 := by change y_fn n = (z n) 0; dsimp only [y_fn]; rw [h]
        have hytn : y (τ n) = (z n) 1 := by
          change y_fn (τ n) = (z n) 1; dsimp only [y_fn]
          by_cases heq : τ n = n
          · rw [heq, h, hzn]
          · have hidx2 : pairIdx τ σ (τ n) = .zero :=
              pairIdx_eq_zero (by rw [hτ n]; omega) (by rw [hτ n]; omega)
            simp [hidx2, hτ n, show n < τ n by omega]
        ext i; fin_cases i <;> simp [hyn, hytn]
      · rw [h, mem_antiDiagSubspace2_iff] at hzn
        have hc : n < τ n ∧ σ n = -1 := by
          dsimp only [pairIdx] at h; split_ifs at h with _ h2; exact h2
        have hyn : y n = (z n) 0 := by change y_fn n = (z n) 0; dsimp only [y_fn]; rw [h]
        have hytn : y (τ n) = (z n) 1 := by
          change y_fn (τ n) = (z n) 1; dsimp only [y_fn]
          have hidx2 : pairIdx τ σ (τ n) = .zero :=
            pairIdx_eq_zero (fun h ↦ by linarith [(hσ_invol n).trans hc.2, h.2])
              (fun h ↦ by have := h.1; rw [hτ n] at this; omega)
          simp [hidx2, hτ n, hc.1]
        ext i; fin_cases i <;> simp [hyn, hytn]
      · rw [h, Submodule.mem_bot] at hzn
        split_ifs with htn
        · have hyn0 : y n = 0 := by
            change y_fn n = 0; dsimp only [y_fn]; rw [h]; simp [htn]
          rw [hzn]; ext i; fin_cases i <;> simp [hyn0]
        · exact hzn.symm
  exact hasStrongPropertyR1_of_linearIsometry_image Φ himg
    (hasStrongPropertyR1_lpTopFamilySubspace hY_closed hY_SR1)

/-- Compact-family extension of Theorem 3.3 (`\label{T9}`, `main.tex:558`): for any
bi-contractive projection `P` on `ℓ_∞ = lp (fun _ : ℕ ↦ ℝ) ⊤`, `(ℓ_∞, range P, 𝒦(ℓ_∞))`
exhibits strong property-$(R_1)$. -/
theorem hasStrongPropertyR1_range_bicontractive_proj_compactSets
    (P : lp (fun _ : ℕ ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : ℕ ↦ ℝ) ⊤)
    (hP_idem : ∀ x, P (P x) = P x)
    (hP_norm : ‖P‖ ≤ 1)
    (hIP_norm : ‖ContinuousLinearMap.id ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) - P‖ ≤ 1) :
    HasStrongPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤)
      (LinearMap.range P.toLinearMap : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))
      (compactSets (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  obtain ⟨τ, σ, hτ, hσ_invol, hσ_sign, hP_rep⟩ :=
    exists_involutive_representation_of_bicontractive_proj P hP_idem hP_norm hIP_norm
  let V : Submodule ℝ LpInfty := LinearMap.range P.toLinearMap
  have hV_eq : (V : Set LpInfty) = ⋂ n : ℕ, {y : LpInfty | y n - σ n * y (τ n) = 0} := by
    ext y
    simp only [V, SetLike.mem_coe, LinearMap.mem_range, mem_iInter, mem_ofPred_eq, sub_eq_zero]
    refine ⟨?_, fun hy ↦ ⟨y, by ext n; change (P y) n = y n; rw [hP_rep y n, ← hy n]; ring⟩⟩
    rintro ⟨x, rfl⟩ n; change (P x) n = σ n * (P x) (τ n)
    rw [hP_rep x n, hP_rep x (τ n), hτ n, hσ_invol n]
    rcases hσ_sign n with hs | hs <;> rw [hs] <;> ring
  have hV_τ : @IsClosed LpInfty lpCoordTop (V : Set LpInfty) := by
    let _ : TopologicalSpace LpInfty := lpCoordTop
    rw [hV_eq]; exact isClosed_iInter fun n ↦ lpCoordTop_isClosed_linear_eq n (τ n) (σ n)
  have hV_cc : (V : Set LpInfty) ∈ closedConvexSets LpInfty :=
    ⟨⟨0, V.zero_mem⟩, lpCoordTop_isClosed_to_norm hV_τ, V.convex⟩
  exact @hasStrongPropertyR1_compactSets_of_weakTopology LpInfty inferInstance inferInstance
    inferInstance lpCoordTop lpCoordTop_le
    lpCoordTop_isCompact_closedBall lpCoordTop_isClosed_closedBall (V : Set LpInfty) hV_cc hV_τ
    (hasStrongPropertyR1_range_bicontractive_proj P hP_idem hP_norm hIP_norm)

end WeakStarAndBicontractiveRange

section ConstantOneSubspace

/-- The constant sequence `(1, 1, …)` in `ℓ_∞ = lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
@[expose] noncomputable def lpConstOne : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩

/-- Explicit equational unfolding of `lpConstOne`. -/
theorem lpConstOne_def :
    lpConstOne = ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩ := rfl

/-- Coordinate evaluation of `lpConstOne`. -/
@[simp]
theorem lpConstOne_apply (n : ℕ) : lpConstOne n = 1 := rfl

/-- The constant-sequence subspace `Y = span {(1, 1, …)}` of `ℓ_∞ = lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
@[expose] noncomputable def constOneSubspace : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ⊤) :=
  Submodule.span ℝ {lpConstOne}

/-- Explicit equational unfolding of `constOneSubspace`. -/
theorem constOneSubspace_def :
    (constOneSubspace : Set (lp (fun _ : ℕ ↦ ℝ) ⊤)) =
      (Submodule.span ℝ {lpConstOne} : Set _) := rfl

/-- Membership characterization for `constOneSubspace`. -/
@[simp]
theorem mem_constOneSubspace_iff {v : lp (fun _ : ℕ ↦ ℝ) ⊤} :
    v ∈ constOneSubspace ↔ ∀ n : ℕ, v n = v 0 := by
  rw [constOneSubspace, Submodule.mem_span_singleton]
  exact ⟨by rintro ⟨c, rfl⟩ n; simp, fun h ↦ ⟨v 0, by ext n; simp [h n]⟩⟩

private noncomputable def lpConstSeq (c : ℝ) : LpInfty := c • lpConstOne

private lemma lpConstSeq_apply (c : ℝ) (n : ℕ) : lpConstSeq c n = c := by simp [lpConstSeq]

private lemma lpConstSeq_mem (c : ℝ) : lpConstSeq c ∈ constOneSubspace :=
  mem_constOneSubspace_iff.mpr fun n ↦ by simp [lpConstSeq]

private lemma mem_constOneSubspace_exists {v : LpInfty} (hv : v ∈ constOneSubspace) :
    ∃ c : ℝ, v = lpConstSeq c :=
  ⟨v 0, by ext n; rw [lpConstSeq_apply, mem_constOneSubspace_iff.mp hv n]⟩

private lemma lpConstSeq_mem_closedBall_iff (s x : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    lpConstSeq s ∈ closedBall (lpConstSeq x) r ↔ |s - x| ≤ r := by
  rw [mem_closedBall, dist_eq_norm, lpInfty_norm_le_iff hr]
  simp only [lp.coeFn_sub, Pi.sub_apply, lpConstSeq_apply]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

private lemma lpConstSeq_mem_ballIntersectionSet_iff (s : ℝ)
    {F : Set LpInfty} (hFne : F.Nonempty) (hFb : IsBounded F) {r : ℝ} (hr : 0 ≤ r) :
    lpConstSeq s ∈ ballIntersectionSet F r ↔ ∀ w ∈ F, ∀ i : ℕ, |s - w i| ≤ r := by
  change chebyshevRadius (lpConstSeq s) F ≤ r ↔ _
  rw [chebyshevRadius_le_iff hFne hFb]
  refine forall₂_congr fun w _ ↦ ?_
  rw [lpInfty_norm_le_iff hr]; simp only [lp.coeFn_sub, Pi.sub_apply, lpConstSeq_apply]

/-- Theorem 3.4 (`\label{T3}`, `main.tex:483-485`): `(ℓ_∞, span {(1, 1, …)}, ℱ(ℓ_∞))` exhibits
strong property-$(R_1)$ in `ℓ_∞ = lp (fun _ : ℕ ↦ ℝ) ⊤`. -/
theorem hasStrongPropertyR1_constOneSubspace :
    HasStrongPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤)
      (constOneSubspace : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))
      (finiteSets (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  intro v hv F hF r₁ r₂ hr₁ hr₂ hle ⟨u, huS, huY⟩
  obtain ⟨hFne, hFfin⟩ := hF
  obtain ⟨x, rfl⟩ := mem_constOneSubspace_exists hv
  obtain ⟨s₀, rfl⟩ := mem_constOneSubspace_exists huY
  have hs₀F : ∀ w ∈ F, ∀ i : ℕ, |s₀ - w i| ≤ r₂ :=
    (lpConstSeq_mem_ballIntersectionSet_iff s₀ hFne hFfin.isBounded hr₂.le).mp huS
  have hxF : ∀ w ∈ F, ∀ i : ℕ, |x - w i| ≤ r₁ + r₂ := fun w hw i ↦ by
    have h1 := (lpInfty_norm_le_iff (by positivity)).mp
      ((norm_sub_le_chebyshevRadius hFfin.isBounded hw).trans hle) i
    simpa only [lp.coeFn_sub, Pi.sub_apply, lpConstSeq_apply] using h1
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr
      (hFfin.toFinset_nonempty.mpr hFne))) with hcard1 | hcard_gt1
  · obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hcard1.symm
    have hF_eq : F = {x₁} := by rw [← hFfin.coe_toFinset, hx₁_eq, Finset.coe_singleton]
    subst hF_eq
    have hx₁ := hxF x₁ (mem_singleton x₁); have hs₀₁ := hs₀F x₁ (mem_singleton x₁)
    let z_fn : ℕ → ℝ := fun i ↦ max (x - r₁) (x₁ i - r₂)
    have hz_ball_x : ∀ i : ℕ, |z_fn i - x| ≤ r₁ := fun i ↦ by
      have hi1 := abs_le.mp (hx₁ i); have hi2 := abs_le.mp (hs₀₁ i)
      rw [abs_le]; dsimp only [z_fn]
      exact ⟨by linarith [le_max_left (x - r₁) (x₁ i - r₂)],
        sub_le_iff_le_add'.mpr (max_le (by linarith) (by linarith))⟩
    have hz_ball_x₁ : ∀ i : ℕ, |z_fn i - x₁ i| ≤ r₂ := fun i ↦ by
      have hi1 := abs_le.mp (hx₁ i); have hi2 := abs_le.mp (hs₀₁ i)
      rw [abs_le]; dsimp only [z_fn]
      exact ⟨by linarith [le_max_right (x - r₁) (x₁ i - r₂)],
        sub_le_iff_le_add'.mpr (max_le (by linarith) (by linarith))⟩
    let S : Set ℝ := range z_fn
    have hSne : S.Nonempty := ⟨z_fn 0, 0, rfl⟩
    have hSbdd_below : BddBelow S := ⟨-(|x| + r₁), by
      rintro _ ⟨i, rfl⟩
      have h1 := hz_ball_x i
      have htri : |z_fn i| ≤ |z_fn i - x| + |x| := by
        simpa only [sub_add_cancel] using abs_add_le (z_fn i - x) x
      exact (abs_le.mp (by linarith : |z_fn i| ≤ |x| + r₁)).1⟩
    have hSbdd_above : BddAbove S := ⟨|x| + r₁, by
      rintro _ ⟨i, rfl⟩
      have h1 := hz_ball_x i; have habs := le_abs_self (z_fn i)
      have htri : |z_fn i| ≤ |z_fn i - x| + |x| := by
        simpa only [sub_add_cancel] using abs_add_le (z_fn i - x) x
      linarith⟩
    let α : ℝ := sInf S; let β : ℝ := sSup S
    have hα_le : ∀ i : ℕ, α ≤ z_fn i := fun i ↦ csInf_le hSbdd_below ⟨i, rfl⟩
    have hle_β : ∀ i : ℕ, z_fn i ≤ β := fun i ↦ le_csSup hSbdd_above ⟨i, rfl⟩
    have hα_x : |α - x| ≤ r₁ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_csInf_lt hSne (by linarith : α < α + ε)
      have hzN := abs_le.mp (hz_ball_x N); have hαN := hα_le N
      rw [abs_le]; constructor <;> linarith
    have hβ_x : |β - x| ≤ r₁ := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨N, rfl⟩, hN⟩ := exists_lt_of_lt_csSup hSne (by linarith : β - ε < β)
      have hzN := abs_le.mp (hz_ball_x N); have hβN := hle_β N
      rw [abs_le]; constructor <;> linarith
    rcases le_total s₀ α with hyα | hαy
    · refine ⟨lpConstSeq α, ⟨lpConstSeq_mem α,
        (lpConstSeq_mem_closedBall_iff α x hr₁.le).mpr hα_x⟩, ?_⟩
      rw [lpConstSeq_mem_ballIntersectionSet_iff α
        (singleton_nonempty x₁) isBounded_singleton hr₂.le]
      rintro _ rfl i
      have hyi := abs_le.mp (hs₀₁ i); have hzi := abs_le.mp (hz_ball_x₁ i); have hαi := hα_le i
      rw [abs_le]; constructor <;> linarith
    · rcases le_total s₀ β with hyβ | hβy
      · refine ⟨lpConstSeq s₀, ⟨lpConstSeq_mem s₀,
          (lpConstSeq_mem_closedBall_iff s₀ x hr₁.le).mpr ?_⟩, huS⟩
        have hα' := abs_le.mp hα_x; have hβ' := abs_le.mp hβ_x
        rw [abs_le]; constructor <;> linarith
      · refine ⟨lpConstSeq β, ⟨lpConstSeq_mem β,
          (lpConstSeq_mem_closedBall_iff β x hr₁.le).mpr hβ_x⟩, ?_⟩
        rw [lpConstSeq_mem_ballIntersectionSet_iff β
          (singleton_nonempty x₁) isBounded_singleton hr₂.le]
        rintro _ rfl i
        have hyi := abs_le.mp (hs₀₁ i); have hzi := abs_le.mp (hz_ball_x₁ i); have hβi := hle_β i
        rw [abs_le]; constructor <;> linarith
  · let a : LpInfty → ℝ := fun w ↦ sSup (range fun i : ℕ ↦ w i) - r₂
    let b : LpInfty → ℝ := fun w ↦ sInf (range fun i : ℕ ↦ w i) + r₂
    have hrange_bdd : ∀ w : LpInfty,
        BddBelow (range fun i : ℕ ↦ w i) ∧ BddAbove (range fun i : ℕ ↦ w i) := fun w ↦
      ⟨⟨-‖w‖, by
        rintro _ ⟨i, rfl⟩
        exact (abs_le.mp ((lpInfty_norm_le_iff (norm_nonneg w)).mp le_rfl i)).1⟩,
       ⟨‖w‖, by
        rintro _ ⟨i, rfl⟩
        exact (abs_le.mp ((lpInfty_norm_le_iff (norm_nonneg w)).mp le_rfl i)).2⟩⟩
    have hmeet : ∀ w ∈ hFfin.toFinset, a w ≤ x + r₁ ∧ x - r₁ ≤ b w := fun w hw ↦ by
      have hwF := hFfin.mem_toFinset.mp hw
      refine ⟨?_, ?_⟩
      · dsimp only [a]; rw [sub_le_iff_le_add]; refine csSup_le (range_nonempty fun i : ℕ ↦ w i) ?_
        rintro _ ⟨i, rfl⟩; have hi := abs_le.mp (hxF w hwF i); linarith
      · dsimp only [b]; rw [← sub_le_iff_le_add]
        refine le_csInf (range_nonempty fun i : ℕ ↦ w i) ?_
        rintro _ ⟨i, rfl⟩; have hi := abs_le.mp (hxF w hwF i); linarith
    have hp : ∀ w ∈ hFfin.toFinset, a w ≤ s₀ ∧ s₀ ≤ b w := fun w hw ↦ by
      have hwF := hFfin.mem_toFinset.mp hw
      refine ⟨?_, ?_⟩
      · dsimp only [a]; rw [sub_le_iff_le_add]; refine csSup_le (range_nonempty fun i : ℕ ↦ w i) ?_
        rintro _ ⟨i, rfl⟩; have hi := abs_le.mp (hs₀F w hwF i); linarith
      · dsimp only [b]; rw [← sub_le_iff_le_add]
        refine le_csInf (range_nonempty fun i : ℕ ↦ w i) ?_
        rintro _ ⟨i, rfl⟩; have hi := abs_le.mp (hs₀F w hwF i); linarith
    obtain ⟨p, hpx, hpF⟩ := exists_mem_closedInterval_inter_finset a b
      (hFfin.toFinset.card - 1) hFfin.toFinset (by omega) x r₁ hr₁ hmeet ⟨s₀, hp⟩
    refine ⟨lpConstSeq p, ⟨lpConstSeq_mem p,
      (lpConstSeq_mem_closedBall_iff p x hr₁.le).mpr hpx⟩, ?_⟩
    refine (lpConstSeq_mem_ballIntersectionSet_iff p hFne hFfin.isBounded hr₂.le).mpr
      fun w hwF i ↦ ?_
    obtain ⟨h1, h2⟩ := hpF w (hFfin.mem_toFinset.mpr hwF)
    dsimp only [a, b] at h1 h2
    have hle_sup : w i ≤ sSup (range fun j : ℕ ↦ w j) := le_csSup (hrange_bdd w).2 ⟨i, rfl⟩
    have hinf_le : sInf (range fun j : ℕ ↦ w j) ≤ w i := csInf_le (hrange_bdd w).1 ⟨i, rfl⟩
    rw [abs_le]; constructor <;> linarith

/-- Compact-family extension of Theorem 3.4 (`\label{T3}`, `main.tex:558`):
`(ℓ_∞, span {(1, 1, …)}, 𝒦(ℓ_∞))` exhibits strong property-$(R_1)$ in `ℓ_∞`. -/
theorem hasStrongPropertyR1_constOneSubspace_compactSets :
    HasStrongPropertyR1 (lp (fun _ : ℕ ↦ ℝ) ⊤)
      (constOneSubspace : Set (lp (fun _ : ℕ ↦ ℝ) ⊤))
      (compactSets (lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  have hV_eq : (constOneSubspace : Set LpInfty) =
      ⋂ n : ℕ, {y : LpInfty | y n - 1 * y 0 = 0} := by
    ext y; simp only [SetLike.mem_coe, mem_constOneSubspace_iff, mem_iInter, mem_ofPred_eq,
      one_mul, sub_eq_zero]
  have hV_τ : @IsClosed LpInfty lpCoordTop (constOneSubspace : Set LpInfty) := by
    let _ : TopologicalSpace LpInfty := lpCoordTop
    rw [hV_eq]; exact isClosed_iInter fun n ↦ lpCoordTop_isClosed_linear_eq n 0 1
  have hV_cc : (constOneSubspace : Set LpInfty) ∈ closedConvexSets LpInfty :=
    ⟨⟨0, constOneSubspace.zero_mem⟩, lpCoordTop_isClosed_to_norm hV_τ, constOneSubspace.convex⟩
  exact @hasStrongPropertyR1_compactSets_of_weakTopology LpInfty inferInstance inferInstance
    inferInstance lpCoordTop lpCoordTop_le
    lpCoordTop_isCompact_closedBall lpCoordTop_isClosed_closedBall (constOneSubspace : Set LpInfty)
    hV_cc hV_τ hasStrongPropertyR1_constOneSubspace

end ConstantOneSubspace

end Papers.arxiv_2207_09623
