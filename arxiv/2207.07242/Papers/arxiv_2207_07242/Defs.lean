module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Brazas, "Constructing arcs from
   paths using Zorn's Lemma", arXiv:2207.07242v1, https://arxiv.org/abs/2207.07242, DOI:
   https://doi.org/10.1216/rmj.2024.54.965. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Minimal
public import Mathlib.Topology.Connected.PathConnected

/-!
# Loop Deletion, Loop-Cancellations, and Collapsibility

Foundational definitions and preliminary results of Section 1 ("A proof of Theorem 1") of
Jeremy Brazas, *Constructing arcs from paths using Zorn's Lemma* (`arXiv:2207.07242v1`):

- Loops (`IsLoop`) and increasing-homeomorphism path reparameterization (`IsReparameterization`,
  $\alpha \equiv \beta$).
- Path-connectedness (`IsPathConnectedSpace`) and arcwise connectedness (`ArcwiseConnectedSpace`,
  Section 1, Definition 1), with `ArcwiseConnectedSpace.isPathConnectedSpace`.
- Spaces permitting loop deletion (`PermitsLoopDeletion`, Section 1, Definition 2), subinterval and
  sequence-agreement loop deletion (Figure 1), and `PermitsLoopDeletion.of_t2Space`
  (Remark 1).
- Loop-cancellations $\mathscr{U} \in \mathscr{L}(\alpha)$ (`IsLoopCancellation`,
  `LoopCancellation`), the partial order $\mathscr{V} \geq \mathscr{U}$ on $\mathscr{L}(\alpha)$,
  and collapsible loop-cancellations (`IsCollapsible`, `LoopCancellation.IsCollapsible`, Section 1,
  Definition 3) with `LoopCancellation.isCollapsible_of_isMaximal` (Remark 2).

## Main declarations

- `Papers.arxiv_2207_07242.IsLoop`, `Papers.arxiv_2207_07242.IsReparameterization`
- `Papers.arxiv_2207_07242.IsPathConnectedSpace`,
  `Papers.arxiv_2207_07242.ArcwiseConnectedSpace`
- `Papers.arxiv_2207_07242.PermitsLoopDeletion`,
  `Papers.arxiv_2207_07242.PermitsLoopDeletion.of_t2Space`
- `Papers.arxiv_2207_07242.IsLoopCancellation`, `Papers.arxiv_2207_07242.LoopCancellation`
- `Papers.arxiv_2207_07242.IsCollapsible`,
  `Papers.arxiv_2207_07242.LoopCancellation.IsCollapsible`,
  `Papers.arxiv_2207_07242.LoopCancellation.isCollapsible_of_isMaximal`
-/

public section

open Filter Function Order Set Topology
open scoped unitInterval

namespace Papers.arxiv_2207_07242

variable {X : Type*} [TopologicalSpace X]

/-! ### Loops, reparameterizations, and arcwise connectedness -/

/-- A path `α : Path x y` is a *loop* if its endpoints agree (`α 0 = α 1`, i.e., `x = y`). -/
def IsLoop {x y : X} (α : Path x y) : Prop :=
  α 0 = α 1

theorem isLoop_def {x y : X} (α : Path x y) : IsLoop α = (α 0 = α 1) := by rfl

@[simp]
theorem isLoop_iff {x y : X} (α : Path x y) : IsLoop α ↔ x = y := by
  simp [IsLoop]

/-- A path `α` is a *reparameterization* of `β` (written $\alpha \equiv \beta$ in Section 1, L79)
if $\alpha = \beta \circ \phi$ for some strictly increasing homeomorphism
$\phi : [0, 1] \to [0, 1]$. -/
def IsReparameterization {x₁ y₁ x₂ y₂ : X} (α : Path x₁ y₁) (β : Path x₂ y₂) : Prop :=
  ∃ φ : I ≃ₜ I, StrictMono φ ∧ ∀ t : I, α t = β (φ t)

theorem isReparameterization_def {x₁ y₁ x₂ y₂ : X} (α : Path x₁ y₁) (β : Path x₂ y₂) :
    IsReparameterization α β = (∃ φ : I ≃ₜ I, StrictMono φ ∧ ∀ t : I, α t = β (φ t)) := by rfl

@[simp]
theorem isReparameterization_iff {x₁ y₁ x₂ y₂ : X} (α : Path x₁ y₁) (β : Path x₂ y₂) :
    IsReparameterization α β ↔ ∃ φ : I ≃ₜ I, StrictMono φ ∧ ∀ t : I, α t = β (φ t) := by
  rfl

/-- Any strictly increasing homeomorphism $\phi : [0, 1] \to [0, 1]$ fixes $0$ and $1$. -/
theorem homeomorph_unitInterval_zero_one (φ : I ≃ₜ I) (hφ : StrictMono φ) :
    φ 0 = 0 ∧ φ 1 = 1 := by
  constructor
  · refine le_antisymm ?_ (show (0 : I) ≤ φ 0 from (φ 0).2.1)
    obtain ⟨t, ht⟩ := φ.surjective 0
    have hle : φ 0 ≤ φ t := hφ.monotone (show (0 : I) ≤ t from t.2.1)
    exact hle.trans_eq ht
  · refine le_antisymm (show φ 1 ≤ (1 : I) from (φ 1).2.2) ?_
    obtain ⟨t, ht⟩ := φ.surjective 1
    have hle : φ t ≤ φ 1 := hφ.monotone (show t ≤ (1 : I) from t.2.2)
    exact ht.symm.trans_le hle

theorem IsReparameterization.refl {x y : X} (α : Path x y) : IsReparameterization α α :=
  ⟨Homeomorph.refl I, strictMono_id, fun _ ↦ rfl⟩

theorem IsReparameterization.symm {x₁ y₁ x₂ y₂ : X} {α : Path x₁ y₁} {β : Path x₂ y₂}
    (h : IsReparameterization α β) : IsReparameterization β α := by
  rcases h with ⟨φ, hφ, hαβ⟩
  have hsymm : StrictMono φ.symm := by
    intro a b hab
    by_contra hge
    push Not at hge
    exact hab.not_ge (by simpa using hφ.monotone hge)
  refine ⟨φ.symm, hsymm, fun t ↦ ?_⟩
  have := hαβ (φ.symm t)
  simpa using this.symm

theorem IsReparameterization.trans {x₁ y₁ x₂ y₂ x₃ y₃ : X}
    {α : Path x₁ y₁} {β : Path x₂ y₂} {γ : Path x₃ y₃}
    (h₁ : IsReparameterization α β) (h₂ : IsReparameterization β γ) :
    IsReparameterization α γ := by
  rcases h₁ with ⟨φ₁, hφ₁, h₁⟩
  rcases h₂ with ⟨φ₂, hφ₂, h₂⟩
  exact ⟨φ₁.trans φ₂, hφ₂.comp hφ₁, fun t ↦ (h₁ t).trans (h₂ (φ₁ t))⟩

theorem IsReparameterization.endpoints_eq {x₁ y₁ x₂ y₂ : X} {α : Path x₁ y₁} {β : Path x₂ y₂}
    (h : IsReparameterization α β) : x₁ = x₂ ∧ y₁ = y₂ := by
  rcases h with ⟨φ, hφ, hαβ⟩
  obtain ⟨h0, h1⟩ := homeomorph_unitInterval_zero_one φ hφ
  have hx : x₁ = x₂ := by
    calc x₁ = α 0 := α.source.symm
      _ = β (φ 0) := hαβ 0
      _ = β 0 := by rw [h0]
      _ = x₂ := β.source
  have hy : y₁ = y₂ := by
    calc y₁ = α 1 := α.target.symm
      _ = β (φ 1) := hαβ 1
      _ = β 1 := by rw [h1]
      _ = y₂ := β.target
  exact ⟨hx, hy⟩

variable (X) in
/-- Definition 1(1) (Section 1, L82-85): A space $X$ is *path connected* if whenever $x, y \in X$,
there exists a path from $x$ to $y$. -/
def IsPathConnectedSpace : Prop :=
  ∀ x y : X, Joined x y

variable (X) in
theorem isPathConnectedSpace_def :
    IsPathConnectedSpace X = (∀ x y : X, Joined x y) := by rfl

@[simp]
theorem isPathConnectedSpace_iff :
    IsPathConnectedSpace X ↔ ∀ x y : X, Joined x y := by rfl

theorem isPathConnectedSpace_of_pathConnectedSpace [PathConnectedSpace X] :
    IsPathConnectedSpace X :=
  fun x y ↦ PathConnectedSpace.joined x y

theorem isPathConnectedSpace_iff_pathConnectedSpace [Nonempty X] :
    IsPathConnectedSpace X ↔ PathConnectedSpace X :=
  ⟨fun h ↦ ⟨inferInstance, h⟩, fun _ ↦ isPathConnectedSpace_of_pathConnectedSpace⟩

variable (X) in
/-- Definition 1(2) (Section 1, L82-88): A space $X$ is *arcwise connected* if whenever $x \neq y$
in $X$, there exists a path $\alpha : [0, 1] \to X$ from $x$ to $y$ that is a topological
embedding (a homeomorphism onto its image). -/
class ArcwiseConnectedSpace : Prop where
  exists_isEmbedding_path : ∀ ⦃x y : X⦄, x ≠ y → ∃ α : Path x y, IsEmbedding α

theorem arcwiseConnectedSpace_iff :
    ArcwiseConnectedSpace X ↔ ∀ ⦃x y : X⦄, x ≠ y → ∃ α : Path x y, IsEmbedding α :=
  ⟨fun h ↦ h.exists_isEmbedding_path, fun h ↦ ⟨h⟩⟩

/-- Section 1, L90: "Certainly, arcwise connected $\Rightarrow$ path connected." -/
theorem ArcwiseConnectedSpace.isPathConnectedSpace [ArcwiseConnectedSpace X] :
    IsPathConnectedSpace X := by
  intro x y
  by_cases hxy : x = y
  · subst hxy; exact Joined.refl x
  · obtain ⟨α, _⟩ := ArcwiseConnectedSpace.exists_isEmbedding_path hxy; exact ⟨α⟩

/-- Every nonempty arcwise connected space is a `PathConnectedSpace`. -/
theorem ArcwiseConnectedSpace.toPathConnectedSpace [Nonempty X] [ArcwiseConnectedSpace X] :
    PathConnectedSpace X :=
  ⟨inferInstance, ArcwiseConnectedSpace.isPathConnectedSpace⟩

/-! ### Spaces that permit loop deletion -/

variable (X) in
/-- Definition 2 (Section 1, L94-96): A space $X$ *permits loop deletion* if whenever
$\alpha : [0, 1] \to X$ is a path and there exist sequences
$0 \leq \cdots \leq a_3 \leq a_2 \leq a_1 < b_1 \leq b_2 \leq b_3 \leq \cdots \leq 1$ in $[0, 1]$
such that $a_n \to 0$, $b_n \to 1$, and $\alpha(a_n) = \alpha(b_n)$ for all $n \in \mathbb{N}$,
we have $\alpha(0) = \alpha(1)$. -/
class PermitsLoopDeletion : Prop where
  eq_of_antitone_monotone_tendsto :
    ∀ ⦃x y : X⦄ (α : Path x y) ⦃a b : ℕ → I⦄,
      Antitone a → Monotone b → a 0 < b 0 →
      Tendsto a atTop (𝓝 0) → Tendsto b atTop (𝓝 1) →
      (∀ n, α (a n) = α (b n)) → x = y

theorem permitsLoopDeletion_iff :
    PermitsLoopDeletion X ↔
      ∀ ⦃x y : X⦄ (α : Path x y) ⦃a b : ℕ → I⦄,
        Antitone a → Monotone b → a 0 < b 0 →
        Tendsto a atTop (𝓝 0) → Tendsto b atTop (𝓝 1) →
        (∀ n, α (a n) = α (b n)) → x = y :=
  ⟨fun h ↦ h.eq_of_antitone_monotone_tendsto, fun h ↦ ⟨h⟩⟩

/-- Remark 1 (Section 1, L105-107): If a space $X$ is Hausdorff, then convergent sequences in $X$
have unique limits; hence every Hausdorff space permits loop deletion. -/
instance PermitsLoopDeletion.of_t2Space [T2Space X] : PermitsLoopDeletion X where
  eq_of_antitone_monotone_tendsto {x y} α {a b} _ _ _ ha0 hb1 heq := by
    have h1 : Tendsto (α ∘ a) atTop (𝓝 (α 0)) :=
      (α.continuous.tendsto 0).comp ha0
    have h2 : Tendsto (α ∘ b) atTop (𝓝 (α 1)) :=
      (α.continuous.tendsto 1).comp hb1
    have hfun : (α ∘ a) = (α ∘ b) := funext heq
    rw [hfun] at h1
    have h01 : α 0 = α 1 := tendsto_nhds_unique h1 h2
    exact α.source.symm.trans (h01.trans α.target)

/-- Affine interpolation map $s \mapsto (1 - s)c + sd$ from $[0, 1]$ to
$[c, d] \subseteq [0, 1]$. -/
private def affineInterp (c d : I) (s : I) : I :=
  ⟨(1 - (s : ℝ)) * (c : ℝ) + (s : ℝ) * (d : ℝ),
    by nlinarith [s.2.1, s.2.2, c.2.1, d.2.1],
    by nlinarith [s.2.1, s.2.2, c.2.2, d.2.2]⟩

private theorem continuous_affineInterp (c d : I) : Continuous (affineInterp c d) := by
  unfold affineInterp
  fun_prop

/-- Subinterval form of loop deletion (used in Lemma 3, L153): if $X$ permits loop deletion,
$\alpha : [0, 1] \to X$ is a path, $c < d$ in $[0, 1]$, and $c_n, d_n \in [c, d]$ satisfy
$c \leq \cdots \leq c_2 \leq c_1 < d_1 \leq d_2 \leq \cdots \leq d$ with $c_n \to c$, $d_n \to d$,
and $\alpha(c_n) = \alpha(d_n)$ for all $n$, then $\alpha(c) = \alpha(d)$. -/
theorem PermitsLoopDeletion.eq_of_subinterval [PermitsLoopDeletion X] {x y : X} (α : Path x y)
    {c d : I} (hcd : c < d) {cSeq dSeq : ℕ → I}
    (hc_ge : ∀ n, c ≤ cSeq n) (hd_le : ∀ n, dSeq n ≤ d)
    (hc_anti : Antitone cSeq) (hd_mono : Monotone dSeq) (hcd0 : cSeq 0 < dSeq 0)
    (hc_lim : Tendsto cSeq atTop (𝓝 c)) (hd_lim : Tendsto dSeq atTop (𝓝 d))
    (heq : ∀ n, α (cSeq n) = α (dSeq n)) : α c = α d := by
  have hcd_pos : (0 : ℝ) < (d : ℝ) - (c : ℝ) := sub_pos.mpr hcd
  have hc_le_d : ∀ n, (cSeq n : ℝ) ≤ (d : ℝ) := fun n ↦
    ((hc_anti (Nat.zero_le n)).trans hcd0.le).trans (hd_le 0)
  have hc_le_dSeq : ∀ n, (c : ℝ) ≤ (dSeq n : ℝ) := fun n ↦
    (hc_ge 0).trans (hcd0.le.trans (hd_mono (Nat.zero_le n)))
  let a : ℕ → I := fun n ↦
    ⟨((cSeq n : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)),
      div_nonneg (sub_nonneg.mpr (show (c : ℝ) ≤ cSeq n from hc_ge n)) hcd_pos.le,
      (div_le_one hcd_pos).mpr (sub_le_sub_right (hc_le_d n) _)⟩
  let b : ℕ → I := fun n ↦
    ⟨((dSeq n : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)),
      div_nonneg (sub_nonneg.mpr (hc_le_dSeq n)) hcd_pos.le,
      (div_le_one hcd_pos).mpr (sub_le_sub_right (show (dSeq n : ℝ) ≤ d from hd_le n) _)⟩
  have ha_anti : Antitone a := fun m n hmn ↦ by
    change ((cSeq n : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) ≤
      ((cSeq m : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ))
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (show (cSeq n : ℝ) ≤ cSeq m from hc_anti hmn) _) hcd_pos.le
  have hb_mono : Monotone b := fun m n hmn ↦ by
    change ((dSeq m : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) ≤
      ((dSeq n : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ))
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (show (dSeq m : ℝ) ≤ dSeq n from hd_mono hmn) _) hcd_pos.le
  have hab0 : a 0 < b 0 := by
    change ((cSeq 0 : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)) <
      ((dSeq 0 : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ))
    exact div_lt_div_of_pos_right
      (sub_lt_sub_right (show (cSeq 0 : ℝ) < dSeq 0 from hcd0) _) hcd_pos
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n ↦ (cSeq n : ℝ)) atTop (𝓝 (c : ℝ)) :=
      (continuous_subtype_val.tendsto c).comp hc_lim
    have h2 : Tendsto (fun n ↦ (cSeq n : ℝ) - (c : ℝ)) atTop (𝓝 ((c : ℝ) - (c : ℝ))) :=
      Filter.Tendsto.sub h1 tendsto_const_nhds
    rw [sub_self] at h2
    simpa [a, zero_div] using h2.div_const ((d : ℝ) - (c : ℝ))
  have hb_lim : Tendsto b atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n ↦ (dSeq n : ℝ)) atTop (𝓝 (d : ℝ)) :=
      (continuous_subtype_val.tendsto d).comp hd_lim
    have h2 : Tendsto (fun n ↦ (dSeq n : ℝ) - (c : ℝ)) atTop (𝓝 ((d : ℝ) - (c : ℝ))) :=
      Filter.Tendsto.sub h1 tendsto_const_nhds
    simpa [b, div_self hcd_pos.ne'] using h2.div_const ((d : ℝ) - (c : ℝ))
  let γ : Path (α c) (α d) :=
    { toFun := fun s ↦ α (affineInterp c d s)
      continuous_toFun := α.continuous.comp (continuous_affineInterp c d)
      source' := by
        congr 1
        ext
        simp [affineInterp]
      target' := by
        congr 1
        ext
        simp [affineInterp] }
  have hγ_eq : ∀ n, γ (a n) = γ (b n) := fun n ↦ by
    have ha_eq : affineInterp c d (a n) = cSeq n := by
      ext
      dsimp [affineInterp, a]
      have hne : (d : ℝ) - (c : ℝ) ≠ 0 := hcd_pos.ne'
      field_simp
      ring
    have hb_eq : affineInterp c d (b n) = dSeq n := by
      ext
      dsimp [affineInterp, b]
      have hne : (d : ℝ) - (c : ℝ) ≠ 0 := hcd_pos.ne'
      field_simp
      ring
    change α (affineInterp c d (a n)) = α (affineInterp c d (b n))
    rw [ha_eq, hb_eq, heq n]
  exact PermitsLoopDeletion.eq_of_antitone_monotone_tendsto γ ha_anti hb_mono hab0 ha_lim hb_lim
    hγ_eq

/-- Figure 1 / Section 1, L98-103: In a space that permits loop deletion, there
cannot be two paths $\alpha, \beta : [0, 1] \to X$ that agree on a decreasing sequence $t_n \to 0$
(such as $t_n = 1/(n+1)$) with $\alpha(0) \neq \beta(0)$. -/
theorem PermitsLoopDeletion.eq_zero_of_eq_on_seq [PermitsLoopDeletion X]
    {x₁ y₁ x₂ y₂ : X} (α : Path x₁ y₁) (β : Path x₂ y₂)
    {t : ℕ → I} (ht_lt : t 1 < t 0) (ht_anti : Antitone t) (ht_lim : Tendsto t atTop (𝓝 0))
    (heq : ∀ n, α (t n) = β (t n)) : α 0 = β 0 := by
  have ht0_pos : (0 : ℝ) < (t 0 : ℝ) := lt_of_le_of_lt (t 1).2.1 ht_lt
  let α₀ : Path (α 0) (α (t 0)) :=
    { toFun := fun s ↦ α (affineInterp 0 (t 0) s)
      continuous_toFun := α.continuous.comp (continuous_affineInterp 0 (t 0))
      source' := by congr 1; ext; simp [affineInterp]
      target' := by congr 1; ext; simp [affineInterp] }
  let β₀ : Path (β (t 0)) (β 0) :=
    { toFun := fun s ↦ β (affineInterp (t 0) 0 s)
      continuous_toFun := β.continuous.comp (continuous_affineInterp (t 0) 0)
      source' := by congr 1; ext; simp [affineInterp]
      target' := by congr 1; ext; simp [affineInterp] }
  let γ : Path (α 0) (β 0) := α₀.trans (β₀.cast (heq 0) rfl)
  let a : ℕ → I := fun n ↦
    ⟨(t (n + 1) : ℝ) / (2 * (t 0 : ℝ)),
      div_nonneg (t (n + 1)).2.1 (by positivity),
      (div_le_one (by positivity)).mpr
        (by linarith [show (t (n + 1) : ℝ) ≤ t 0 from ht_anti (Nat.zero_le _)])⟩
  let b : ℕ → I := fun n ↦
    ⟨1 - (t (n + 1) : ℝ) / (2 * (t 0 : ℝ)),
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        (by linarith [show (t (n + 1) : ℝ) ≤ t 0 from ht_anti (Nat.zero_le _)])),
      sub_le_self 1 (div_nonneg (t (n + 1)).2.1 (by positivity))⟩
  have ha_anti : Antitone a := fun m n hmn ↦ by
    change (t (n + 1) : ℝ) / (2 * (t 0 : ℝ)) ≤ (t (m + 1) : ℝ) / (2 * (t 0 : ℝ))
    exact div_le_div_of_nonneg_right (ht_anti (Nat.add_le_add_right hmn 1)) (by positivity)
  have hb_mono : Monotone b := fun m n hmn ↦ by
    change 1 - (t (m + 1) : ℝ) / (2 * (t 0 : ℝ)) ≤ 1 - (t (n + 1) : ℝ) / (2 * (t 0 : ℝ))
    exact sub_le_sub_left (show (a n : ℝ) ≤ a m from ha_anti hmn) 1
  have hab0 : a 0 < b 0 := by
    change (t 1 : ℝ) / (2 * (t 0 : ℝ)) < 1 - (t 1 : ℝ) / (2 * (t 0 : ℝ))
    have hlt_half : (t 1 : ℝ) / (2 * (t 0 : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) two_pos]
      linarith [show (t 1 : ℝ) < t 0 from ht_lt]
    linarith
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n ↦ (t (n + 1) : ℝ)) atTop (𝓝 0) :=
      ((continuous_subtype_val.tendsto (0 : I)).comp ht_lim).comp (tendsto_add_atTop_nat 1)
    simpa [a, zero_div] using h1.div_const (2 * (t 0 : ℝ))
  have hb_lim : Tendsto b atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    have h1 : Tendsto (fun n ↦ (t (n + 1) : ℝ) / (2 * (t 0 : ℝ))) atTop (𝓝 0) :=
      tendsto_subtype_rng.mp ha_lim
    have h2 : Tendsto (fun n ↦ (1 : ℝ) - (t (n + 1) : ℝ) / (2 * (t 0 : ℝ))) atTop (𝓝 (1 - 0)) :=
      Filter.Tendsto.sub tendsto_const_nhds h1
    simpa [b] using h2
  have hγ_eq : ∀ n, γ (a n) = γ (b n) := fun n ↦ by
    have ha_le : (a n : ℝ) ≤ 1 / 2 := by
      dsimp [a]
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith [show (t (n + 1) : ℝ) ≤ t 0 from ht_anti (Nat.zero_le _)]
    have hb_not_le : ¬ ((b n : ℝ) ≤ 1 / 2) := by
      dsimp [b]
      rw [not_le]
      have hlt : (t (n + 1) : ℝ) / (2 * (t 0 : ℝ)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos]
        have : (t (n + 1) : ℝ) ≤ t 1 := ht_anti (Nat.le_add_left 1 n)
        linarith [show (t 1 : ℝ) < t 0 from ht_lt]
      linarith
    have hγa : γ (a n) = α (t (n + 1)) := by
      simp only [γ, Path.trans_apply, ha_le, ↓reduceDIte]
      change α (affineInterp 0 (t 0) _) = α (t (n + 1))
      congr 1
      ext
      dsimp [affineInterp, a]
      have hne : (t 0 : ℝ) ≠ 0 := ht0_pos.ne'
      field_simp
      ring
    have hγb : γ (b n) = β (t (n + 1)) := by
      simp only [γ, Path.trans_apply, hb_not_le, ↓reduceDIte, Path.cast_coe]
      change β (affineInterp (t 0) 0 _) = β (t (n + 1))
      congr 1
      ext
      dsimp [affineInterp, b]
      have hne : (t 0 : ℝ) ≠ 0 := ht0_pos.ne'
      field_simp
      ring
    rw [hγa, hγb, heq (n + 1)]
  exact PermitsLoopDeletion.eq_of_antitone_monotone_tendsto γ ha_anti hb_mono hab0 ha_lim hb_lim
    hγ_eq

/-! ### Open intervals in the unit interval -/

/-- The midpoint of two points $a < b$ in the unit interval lies in $(a, b)$. -/
theorem exists_midpoint_mem_Ioo {a b : I} (hab : a < b) :
    ∃ m : I, m ∈ Ioo a b := by
  refine ⟨⟨((a : ℝ) + b) / 2, by linarith [a.2.1, b.2.1], by linarith [a.2.2, b.2.2]⟩, ?_, ?_⟩
  · change (a : ℝ) < ((a : ℝ) + b) / 2
    linarith [show (a : ℝ) < b from hab]
  · change ((a : ℝ) + b) / 2 < (b : ℝ)
    linarith [show (a : ℝ) < b from hab]

theorem Ioo_subset_Ioo_iff_unitInterval {a b c d : I} (hab : a < b) :
    Ioo a b ⊆ Ioo c d ↔ c ≤ a ∧ b ≤ d := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩,
    fun ⟨hca, hbd⟩ t ht ↦ ⟨lt_of_le_of_lt hca ht.1, lt_of_lt_of_le ht.2 hbd⟩⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_midpoint_mem_Ioo (lt_min hab hlt)
    have hm_ab : m ∈ Ioo a b := ⟨hm.1, lt_of_lt_of_le hm.2 (min_le_left b c)⟩
    have hm_lt_c : m < c := lt_of_lt_of_le hm.2 (min_le_right b c)
    exact not_lt_of_gt (h hm_ab).1 hm_lt_c
  · by_contra hlt
    push Not at hlt
    obtain ⟨m, hm⟩ := exists_midpoint_mem_Ioo (max_lt hab hlt)
    have hm_ab : m ∈ Ioo a b := ⟨lt_of_le_of_lt (le_max_left a d) hm.1, hm.2⟩
    have hd_lt_m : d < m := lt_of_le_of_lt (le_max_right a d) hm.1
    exact not_lt_of_gt (h hm_ab).2 hd_lt_m

theorem Ioo_eq_Ioo_iff_unitInterval {a b c d : I} (hab : a < b) (hcd : c < d) :
    Ioo a b = Ioo c d ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have h1 := (Ioo_subset_Ioo_iff_unitInterval hab).mp h.subset
  have h2 := (Ioo_subset_Ioo_iff_unitInterval hcd).mp h.symm.subset
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h1.2 h2.2⟩

theorem disjoint_Ioo_Ioo_iff_unitInterval {a b c d : I} (hab : a < b) (hcd : c < d) :
    Disjoint (Ioo a b) (Ioo c d) ↔ b ≤ c ∨ d ≤ a := by
  rw [Set.disjoint_iff]
  refine ⟨fun h ↦ ?_, fun h t ⟨ht1, ht2⟩ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hlt : max a c < min b d :=
      max_lt (lt_min hab hnot.2) (lt_min hnot.1 hcd)
    obtain ⟨m, hm⟩ := exists_midpoint_mem_Ioo hlt
    exact h ⟨⟨lt_of_le_of_lt (le_max_left a c) hm.1, lt_of_lt_of_le hm.2 (min_le_left b d)⟩,
      ⟨lt_of_le_of_lt (le_max_right a c) hm.1, lt_of_lt_of_le hm.2 (min_le_right b d)⟩⟩
  · rcases h with hbc | hda
    · exact not_lt_of_ge hbc (lt_trans ht2.1 ht1.2)
    · exact not_lt_of_ge hda (lt_trans ht1.1 ht2.2)

theorem closure_Ioo_unitInterval {a b : I} (hab : a < b) :
    closure (Ioo a b) = Icc a b := by
  refine subset_antisymm (isClosed_Icc.closure_subset_iff.mpr Ioo_subset_Icc_self) fun t ht ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hta : (a : ℝ) ≤ (t : ℝ) := ht.1
  have htb : (t : ℝ) ≤ (b : ℝ) := ht.2
  let m : ℝ := ((a : ℝ) + b) / 2
  have ham : (a : ℝ) < m := by dsimp [m]; linarith [show (a : ℝ) < b from hab]
  have hmb : m < (b : ℝ) := by dsimp [m]; linarith [show (a : ℝ) < b from hab]
  let θ : ℝ := min (1 / 2) (ε / (2 * ((b : ℝ) - a)))
  have hba_pos : 0 < (b : ℝ) - a := sub_pos.mpr hab
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ_lt_one : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let sR : ℝ := (1 - θ) * (t : ℝ) + θ * m
  have ha_lt_sR : (a : ℝ) < sR := by
    dsimp [sR]
    have h1 : (1 - θ) * (a : ℝ) ≤ (1 - θ) * (t : ℝ) :=
      mul_le_mul_of_nonneg_left hta (by linarith)
    have h2 : θ * (a : ℝ) < θ * m := mul_lt_mul_of_pos_left ham hθ_pos
    linarith
  have hsR_lt_b : sR < (b : ℝ) := by
    dsimp [sR]
    have h1 : (1 - θ) * (t : ℝ) ≤ (1 - θ) * (b : ℝ) :=
      mul_le_mul_of_nonneg_left htb (by linarith)
    have h2 : θ * m < θ * (b : ℝ) := mul_lt_mul_of_pos_left hmb hθ_pos
    linarith
  let s : I := ⟨sR, a.2.1.trans ha_lt_sR.le, hsR_lt_b.le.trans b.2.2⟩
  refine ⟨s, ⟨ha_lt_sR, hsR_lt_b⟩, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  have hdiff : (t : ℝ) - sR = θ * ((t : ℝ) - m) := by dsimp [sR]; ring
  have habs_tm : |(t : ℝ) - m| ≤ (b : ℝ) - a := by
    rw [abs_le]
    dsimp [m]
    constructor <;> linarith
  calc |(t : ℝ) - (s : ℝ)| = |θ * ((t : ℝ) - m)| := by rw [← hdiff]
    _ = θ * |(t : ℝ) - m| := by rw [abs_mul, abs_of_pos hθ_pos]
    _ ≤ (ε / (2 * ((b : ℝ) - a))) * ((b : ℝ) - a) :=
      mul_le_mul (min_le_right _ _) habs_tm (abs_nonneg _) (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

theorem disjoint_closure_Ioo_iff_unitInterval {a b c d : I} (hab : a < b) (hcd : c < d) :
    Disjoint (closure (Ioo a b)) (closure (Ioo c d)) ↔ b < c ∨ d < a := by
  rw [closure_Ioo_unitInterval hab, closure_Ioo_unitInterval hcd, Set.disjoint_iff]
  refine ⟨fun h ↦ ?_, fun h t ⟨ht1, ht2⟩ ↦ ?_⟩
  · by_contra hnot
    push Not at hnot
    have hle : max a c ≤ min b d :=
      max_le (le_min hab.le hnot.2) (le_min hnot.1 hcd.le)
    exact h ⟨⟨le_max_left a c, hle.trans (min_le_left b d)⟩,
      ⟨le_max_right a c, hle.trans (min_le_right b d)⟩⟩
  · rcases h with hbc | hda
    · exact not_lt_of_ge ht2.1 (lt_of_le_of_lt ht1.2 hbc)
    · exact not_lt_of_ge ht1.1 (lt_of_le_of_lt ht2.2 hda)

/-! ### Loop-cancellations and the poset $\mathscr{L}(\alpha)$ -/

/-- Section 1, L109: Given a path $\alpha : [0, 1] \to X$, a *loop-cancellation of* $\alpha$ is a
set $\mathscr{U}$ of pairwise-disjoint nonempty open intervals $(a, b)$ in $[0, 1]$ such that for
each $(a, b) \in \mathscr{U}$, we have $\alpha(a) = \alpha(b)$ (i.e., $\alpha|_{[a, b]}$ is a
loop). -/
def IsLoopCancellation {x y : X} (α : Path x y) (𝒰 : Set (Set I)) : Prop :=
  𝒰.PairwiseDisjoint id ∧
    ∀ U ∈ 𝒰, ∃ a b : I, a < b ∧ U = Ioo a b ∧ α a = α b

theorem isLoopCancellation_def {x y : X} (α : Path x y) (𝒰 : Set (Set I)) :
    IsLoopCancellation α 𝒰 =
      (𝒰.PairwiseDisjoint id ∧ ∀ U ∈ 𝒰, ∃ a b : I, a < b ∧ U = Ioo a b ∧ α a = α b) := by rfl

@[simp]
theorem isLoopCancellation_iff {x y : X} (α : Path x y) (𝒰 : Set (Set I)) :
    IsLoopCancellation α 𝒰 ↔
      𝒰.PairwiseDisjoint id ∧ ∀ U ∈ 𝒰, ∃ a b : I, a < b ∧ U = Ioo a b ∧ α a = α b := by rfl

theorem isLoopCancellation_empty {x y : X} (α : Path x y) :
    IsLoopCancellation α ∅ :=
  ⟨pairwiseDisjoint_empty, fun _ h ↦ False.elim h⟩

theorem IsLoopCancellation.nonempty_of_mem {x y : X} {α : Path x y} {𝒰 : Set (Set I)}
    (h𝒰 : IsLoopCancellation α 𝒰) {U : Set I} (hU : U ∈ 𝒰) : U.Nonempty := by
  obtain ⟨a, b, hab, rfl, _⟩ := h𝒰.2 U hU
  exact exists_midpoint_mem_Ioo hab

theorem IsLoopCancellation.isOpen_of_mem {x y : X} {α : Path x y} {𝒰 : Set (Set I)}
    (h𝒰 : IsLoopCancellation α 𝒰) {U : Set I} (hU : U ∈ 𝒰) : IsOpen U := by
  obtain ⟨a, b, _, rfl, _⟩ := h𝒰.2 U hU
  exact isOpen_Ioo

theorem IsLoopCancellation.zero_notMem_sUnion {x y : X} {α : Path x y} {𝒰 : Set (Set I)}
    (h𝒰 : IsLoopCancellation α 𝒰) : (0 : I) ∉ ⋃₀ 𝒰 := by
  rintro ⟨U, hU, h0⟩
  obtain ⟨a, b, _, rfl, _⟩ := h𝒰.2 U hU
  exact not_lt_of_ge a.2.1 h0.1

theorem IsLoopCancellation.one_notMem_sUnion {x y : X} {α : Path x y} {𝒰 : Set (Set I)}
    (h𝒰 : IsLoopCancellation α 𝒰) : (1 : I) ∉ ⋃₀ 𝒰 := by
  rintro ⟨U, hU, h1⟩
  obtain ⟨a, b, _, rfl, _⟩ := h𝒰.2 U hU
  exact not_lt_of_ge b.2.2 h1.2

theorem IsLoopCancellation.endpoints_notMem_sUnion {x y : X} {α : Path x y} {𝒰 : Set (Set I)}
    (h𝒰 : IsLoopCancellation α 𝒰) {a b : I} (hab : a < b) (hU : Ioo a b ∈ 𝒰) :
    a ∉ ⋃₀ 𝒰 ∧ b ∉ ⋃₀ 𝒰 := by
  constructor
  · rintro ⟨V, hV, haV⟩
    obtain ⟨c, d, hcd, rfl, _⟩ := h𝒰.2 V hV
    by_cases heq : Ioo a b = Ioo c d
    · exact ne_of_gt haV.1 ((Ioo_eq_Ioo_iff_unitInterval hab hcd).mp heq).1
    · rcases (disjoint_Ioo_Ioo_iff_unitInterval hab hcd).mp (h𝒰.1 hU hV heq) with hbc | hda
      · exact not_lt_of_ge hbc (lt_trans haV.1 hab)
      · exact not_lt_of_ge hda haV.2
  · rintro ⟨V, hV, hbV⟩
    obtain ⟨c, d, hcd, rfl, _⟩ := h𝒰.2 V hV
    by_cases heq : Ioo a b = Ioo c d
    · exact ne_of_lt hbV.2 ((Ioo_eq_Ioo_iff_unitInterval hab hcd).mp heq).2
    · rcases (disjoint_Ioo_Ioo_iff_unitInterval hab hcd).mp (h𝒰.1 hU hV heq) with hbc | hda
      · exact not_lt_of_ge hbc hbV.1
      · exact not_lt_of_ge hda (lt_trans hab hbV.2)

/-- Section 1, L109: "We endow each loop-cancellation with the linear ordering inherited from the
ordering of $[0, 1]$": any two distinct intervals in a loop-cancellation lie strictly to the left
or right of one another. -/
theorem IsLoopCancellation.lt_or_lt_of_ne {x y : X} {α : Path x y} {𝒰 : Set (Set I)}
    (h𝒰 : IsLoopCancellation α 𝒰) {U V : Set I} (hU : U ∈ 𝒰) (hV : V ∈ 𝒰) (hne : U ≠ V) :
    (∀ u ∈ U, ∀ v ∈ V, u < v) ∨ (∀ v ∈ V, ∀ u ∈ U, v < u) := by
  obtain ⟨a, b, hab, rfl, _⟩ := h𝒰.2 U hU
  obtain ⟨c, d, hcd, rfl, _⟩ := h𝒰.2 V hV
  rcases (disjoint_Ioo_Ioo_iff_unitInterval hab hcd).mp (h𝒰.1 hU hV hne) with hbc | hda
  · exact Or.inl fun u hu v hv ↦ lt_of_lt_of_le hu.2 (le_trans hbc (le_of_lt hv.1))
  · exact Or.inr fun v hv u hu ↦ lt_of_lt_of_le hv.2 (le_trans hda (le_of_lt hu.1))

/-- The type $\mathscr{L}(\alpha)$ of all loop-cancellations of a path $\alpha : [0, 1] \to X$
(Section 1, L109). -/
@[ext]
structure LoopCancellation {x y : X} (α : Path x y) where
  /-- The underlying set of pairwise-disjoint open intervals in $[0, 1]$. -/
  intervals : Set (Set I)
  /-- Proof that `intervals` is a loop-cancellation of `α`. -/
  isLoopCancellation : IsLoopCancellation α intervals

namespace LoopCancellation

variable {x y : X} {α : Path x y}

/-- Section 1, L109: Partial order on $\mathscr{L}(\alpha)$ defined by
$\mathscr{V} \geq \mathscr{U}$ if for each $U \in \mathscr{U}$, there exists $V \in \mathscr{V}$
such that $U \subseteq V$. -/
instance : PartialOrder (LoopCancellation α) where
  le 𝒰 𝒱 := ∀ U ∈ 𝒰.intervals, ∃ V ∈ 𝒱.intervals, U ⊆ V
  le_refl 𝒰 U hU := ⟨U, hU, Subset.rfl⟩
  le_trans 𝒰 𝒱 𝒲 h₁ h₂ U hU := by
    obtain ⟨V, hV, hUV⟩ := h₁ U hU
    obtain ⟨W, hW, hVW⟩ := h₂ V hV
    exact ⟨W, hW, hUV.trans hVW⟩
  le_antisymm 𝒰 𝒱 h₁ h₂ := by
    ext U
    refine ⟨fun hU ↦ ?_, fun hU ↦ ?_⟩
    · obtain ⟨V, hV, hUV⟩ := h₁ U hU
      obtain ⟨U', hU', hVU'⟩ := h₂ V hV
      obtain ⟨t, ht⟩ := 𝒰.isLoopCancellation.nonempty_of_mem hU
      have hUU' : U = U' := by
        by_contra hne
        exact Set.disjoint_left.mp
          (𝒰.isLoopCancellation.1 hU hU' hne) ht (hVU' (hUV ht))
      have hUV_eq : U = V := Subset.antisymm hUV (hUU' ▸ hVU')
      exact hUV_eq ▸ hV
    · obtain ⟨V, hV, hUV⟩ := h₂ U hU
      obtain ⟨U', hU', hVU'⟩ := h₁ V hV
      obtain ⟨t, ht⟩ := 𝒱.isLoopCancellation.nonempty_of_mem hU
      have hUU' : U = U' := by
        by_contra hne
        exact Set.disjoint_left.mp
          (𝒱.isLoopCancellation.1 hU hU' hne) ht (hVU' (hUV ht))
      have hUV_eq : U = V := Subset.antisymm hUV (hUU' ▸ hVU')
      exact hUV_eq ▸ hV

theorem le_def (𝒰 𝒱 : LoopCancellation α) :
    (𝒰 ≤ 𝒱) = (∀ U ∈ 𝒰.intervals, ∃ V ∈ 𝒱.intervals, U ⊆ V) := by rfl

@[simp]
theorem le_iff (𝒰 𝒱 : LoopCancellation α) :
    𝒰 ≤ 𝒱 ↔ ∀ U ∈ 𝒰.intervals, ∃ V ∈ 𝒱.intervals, U ⊆ V := by rfl

theorem sUnion_subset_sUnion_of_le {𝒰 𝒱 : LoopCancellation α} (h : 𝒰 ≤ 𝒱) :
    ⋃₀ 𝒰.intervals ⊆ ⋃₀ 𝒱.intervals := by
  rintro t ⟨U, hU, ht⟩
  obtain ⟨V, hV, hUV⟩ := h U hU
  exact ⟨V, hV, hUV ht⟩

/-- Section 1, L109: "Clearly, the empty set is minimal in $\mathscr{L}(\alpha)$." -/
instance : OrderBot (LoopCancellation α) where
  bot := ⟨∅, isLoopCancellation_empty α⟩
  bot_le _ _ hU := False.elim hU

@[simp]
theorem bot_intervals : (⊥ : LoopCancellation α).intervals = ∅ := by rfl

/-- A loop-cancellation $\mathscr{U}$ is *maximal in $\mathscr{L}(\alpha)$* if it is maximal with
respect to the partial order on $\mathscr{L}(\alpha)$ (Section 1, L109). -/
def IsMaximal (𝒰 : LoopCancellation α) : Prop :=
  ∀ ⦃𝒱 : LoopCancellation α⦄, 𝒰 ≤ 𝒱 → 𝒱 = 𝒰

theorem isMaximal_def (𝒰 : LoopCancellation α) :
    𝒰.IsMaximal = (∀ ⦃𝒱 : LoopCancellation α⦄, 𝒰 ≤ 𝒱 → 𝒱 = 𝒰) := by rfl

@[simp]
theorem isMaximal_iff (𝒰 : LoopCancellation α) :
    𝒰.IsMaximal ↔ ∀ ⦃𝒱 : LoopCancellation α⦄, 𝒰 ≤ 𝒱 → 𝒱 = 𝒰 := by rfl

/-- Section 1, L109: "If $\alpha$ is itself a loop, then $\{(0, 1)\}$ is a maximal
loop-cancellation of $\alpha$." -/
def fullLoopCancellation (α : Path x y) (hloop : IsLoop α) : LoopCancellation α where
  intervals := {Ioo (0 : I) 1}
  isLoopCancellation :=
    ⟨pairwiseDisjoint_singleton _ _, fun _ hU ↦
      ⟨0, 1, zero_lt_one, mem_singleton_iff.mp hU, hloop⟩⟩

@[simp]
theorem fullLoopCancellation_intervals (α : Path x y) (hloop : IsLoop α) :
    (fullLoopCancellation α hloop).intervals = {Ioo (0 : I) 1} := by rfl

theorem le_fullLoopCancellation (hloop : IsLoop α) (𝒰 : LoopCancellation α) :
    𝒰 ≤ fullLoopCancellation α hloop := by
  intro U hU
  obtain ⟨a, b, _, rfl, _⟩ := 𝒰.isLoopCancellation.2 U hU
  exact ⟨Ioo (0 : I) 1, mem_singleton _, fun t ht ↦
    ⟨lt_of_le_of_lt (show (0 : I) ≤ a from a.2.1) ht.1,
      lt_of_lt_of_le ht.2 (show b ≤ (1 : I) from b.2.2)⟩⟩

theorem isMaximal_fullLoopCancellation (hloop : IsLoop α) :
    (fullLoopCancellation α hloop).IsMaximal :=
  fun 𝒱 hle ↦ le_antisymm (le_fullLoopCancellation hloop 𝒱) hle

end LoopCancellation

/-! ### Collapsible loop-cancellations and Remark 2 -/

/-- Definition 3 (Section 1, L113-115): A loop-cancellation $\mathscr{U} \in \mathscr{L}(\alpha)$
is *collapsible* if $\mathscr{U} \neq \{(0, 1)\}$ and the elements of $\mathscr{U}$ have pairwise
disjoint closures. -/
def IsCollapsible {x y : X} (α : Path x y) (𝒰 : Set (Set I)) : Prop :=
  IsLoopCancellation α 𝒰 ∧ 𝒰 ≠ {Ioo (0 : I) 1} ∧ 𝒰.PairwiseDisjoint closure

theorem isCollapsible_def {x y : X} (α : Path x y) (𝒰 : Set (Set I)) :
    IsCollapsible α 𝒰 =
      (IsLoopCancellation α 𝒰 ∧ 𝒰 ≠ {Ioo (0 : I) 1} ∧ 𝒰.PairwiseDisjoint closure) := by rfl

@[simp]
theorem isCollapsible_iff {x y : X} (α : Path x y) (𝒰 : Set (Set I)) :
    IsCollapsible α 𝒰 ↔
      IsLoopCancellation α 𝒰 ∧ 𝒰 ≠ {Ioo (0 : I) 1} ∧ 𝒰.PairwiseDisjoint closure := by rfl

namespace LoopCancellation

variable {x y : X} {α : Path x y}

/-- A bundled `LoopCancellation α` is *collapsible* if its interval collection is not $\{(0, 1)\}$
and its elements have pairwise disjoint closures (Section 1, Definition 3, L113-115). -/
def IsCollapsible (𝒰 : LoopCancellation α) : Prop :=
  𝒰.intervals ≠ {Ioo (0 : I) 1} ∧ 𝒰.intervals.PairwiseDisjoint closure

theorem isCollapsible_def (𝒰 : LoopCancellation α) :
    𝒰.IsCollapsible = (𝒰.intervals ≠ {Ioo (0 : I) 1} ∧ 𝒰.intervals.PairwiseDisjoint closure) := by
  rfl

@[simp]
theorem isCollapsible_iff (𝒰 : LoopCancellation α) :
    𝒰.IsCollapsible ↔ 𝒰.intervals ≠ {Ioo (0 : I) 1} ∧ 𝒰.intervals.PairwiseDisjoint closure := by
  rfl

theorem isCollapsible_bot : (⊥ : LoopCancellation α).IsCollapsible :=
  ⟨fun h ↦ Set.singleton_ne_empty _ h.symm, pairwiseDisjoint_empty⟩

/-- Helper for Remark 2: if $(a, b), (b, c) \in \mathscr{U}$ with $a < b < c$, replacing them by
$(a, c)$ produces a strictly larger loop-cancellation in $\mathscr{L}(\alpha)$. -/
private theorem not_isMaximal_of_adjacent_intervals {𝒰 : LoopCancellation α}
    {a b c : I} (hab : a < b) (hbc : b < c)
    (h1 : Ioo a b ∈ 𝒰.intervals) (h2 : Ioo b c ∈ 𝒰.intervals) :
    ¬ 𝒰.IsMaximal := by
  intro hmax
  obtain ⟨a₁, b₁, hab₁, heq₁, hα₁⟩ := 𝒰.isLoopCancellation.2 (Ioo a b) h1
  obtain ⟨rfl, rfl⟩ := (Ioo_eq_Ioo_iff_unitInterval hab hab₁).mp heq₁
  obtain ⟨b₂, c₂, hbc₂, heq₂, hα₂⟩ := 𝒰.isLoopCancellation.2 (Ioo b c) h2
  obtain ⟨rfl, rfl⟩ := (Ioo_eq_Ioo_iff_unitInterval hbc hbc₂).mp heq₂
  have hac : a < c := hab.trans hbc
  have hα_ac : α a = α c := hα₁.trans hα₂
  let S : Set (Set I) := (𝒰.intervals \ {Ioo a b, Ioo b c}) ∪ {Ioo a c}
  have hdisj_ac : ∀ W ∈ 𝒰.intervals \ {Ioo a b, Ioo b c}, Disjoint W (Ioo a c) := by
    rintro W ⟨hW, hnot⟩
    obtain ⟨u, v, huv, rfl, _⟩ := 𝒰.isLoopCancellation.2 W hW
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    have hdisj1 : b ≤ u ∨ v ≤ a :=
      (disjoint_Ioo_Ioo_iff_unitInterval hab huv).mp (𝒰.isLoopCancellation.1 h1 hW (Ne.symm hnot.1))
    have hdisj2 : c ≤ u ∨ v ≤ b :=
      (disjoint_Ioo_Ioo_iff_unitInterval hbc huv).mp (𝒰.isLoopCancellation.1 h2 hW (Ne.symm hnot.2))
    rw [disjoint_Ioo_Ioo_iff_unitInterval huv hac]
    rcases hdisj1 with hbu | hva
    · rcases hdisj2 with hcu | hvb
      · exact Or.inr hcu
      · exact False.elim (huv.not_ge (hvb.trans hbu))
    · exact Or.inl hva
  have hS_loop : IsLoopCancellation α S := by
    refine ⟨fun U hU V hV hUV ↦ ?_, ?_⟩
    · rcases hU with ⟨hU1, hU2⟩ | hU_ac <;> rcases hV with ⟨hV1, hV2⟩ | hV_ac
      · exact 𝒰.isLoopCancellation.1 hU1 hV1 hUV
      · rw [mem_singleton_iff.mp hV_ac]; exact hdisj_ac U ⟨hU1, hU2⟩
      · rw [mem_singleton_iff.mp hU_ac]; exact (hdisj_ac V ⟨hV1, hV2⟩).symm
      · exact absurd ((mem_singleton_iff.mp hU_ac).trans (mem_singleton_iff.mp hV_ac).symm) hUV
    · rintro U (⟨hU1, _⟩ | hU_ac)
      · exact 𝒰.isLoopCancellation.2 U hU1
      · rw [mem_singleton_iff.mp hU_ac]; exact ⟨a, c, hac, rfl, hα_ac⟩
  let 𝒱 : LoopCancellation α := ⟨S, hS_loop⟩
  have hle : 𝒰 ≤ 𝒱 := fun U hU ↦ by
    by_cases hU_pair : U ∈ ({Ioo a b, Ioo b c} : Set (Set I))
    · refine ⟨Ioo a c, Or.inr (mem_singleton _), ?_⟩
      rcases hU_pair with rfl | hU_bc
      · exact Ioo_subset_Ioo_right hbc.le
      · rw [mem_singleton_iff.mp hU_bc]; exact Ioo_subset_Ioo_left hab.le
    · exact ⟨U, Or.inl ⟨hU, hU_pair⟩, Subset.rfl⟩
  have hb_mem : b ∈ ⋃₀ 𝒱.intervals := ⟨Ioo a c, Or.inr (mem_singleton _), ⟨hab, hbc⟩⟩
  rw [hmax hle] at hb_mem
  exact (𝒰.isLoopCancellation.endpoints_notMem_sUnion hab h1).2 hb_mem

/-- Remark 2 (Section 1, L117-119): If $\alpha$ is not a loop and
$\mathscr{U}$ is maximal in $\mathscr{L}(\alpha)$, then $\mathscr{U}$ is necessarily collapsible. -/
theorem isCollapsible_of_isMaximal (hnot_loop : ¬ IsLoop α) {𝒰 : LoopCancellation α}
    (hmax : 𝒰.IsMaximal) : 𝒰.IsCollapsible := by
  refine ⟨fun h01 ↦ ?_, fun U₁ hU₁ U₂ hU₂ hne ↦ ?_⟩
  · obtain ⟨a, b, hab, heq, hα⟩ :=
      𝒰.isLoopCancellation.2 (Ioo (0 : I) 1) (by simp [h01])
    obtain ⟨rfl, rfl⟩ := (Ioo_eq_Ioo_iff_unitInterval zero_lt_one hab).mp heq
    exact hnot_loop hα
  · obtain ⟨a, b, hab, rfl, _⟩ := 𝒰.isLoopCancellation.2 U₁ hU₁
    obtain ⟨c, d, hcd, rfl, _⟩ := 𝒰.isLoopCancellation.2 U₂ hU₂
    rw [Function.onFun, disjoint_closure_Ioo_iff_unitInterval hab hcd]
    rcases (disjoint_Ioo_Ioo_iff_unitInterval hab hcd).mp
      (𝒰.isLoopCancellation.1 hU₁ hU₂ hne) with hbc | hda
    · exact (eq_or_lt_of_le hbc).elim
        (fun h ↦ False.elim (not_isMaximal_of_adjacent_intervals hab (h ▸ hcd) hU₁ (h ▸ hU₂) hmax))
        Or.inl
    · exact (eq_or_lt_of_le hda).elim
        (fun h ↦ False.elim (not_isMaximal_of_adjacent_intervals hcd (h ▸ hab) hU₂ (h ▸ hU₁) hmax))
        Or.inr

end LoopCancellation

end Papers.arxiv_2207_07242
