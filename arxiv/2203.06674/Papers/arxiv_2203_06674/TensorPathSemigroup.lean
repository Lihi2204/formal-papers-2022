module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanhui Wang and Dazhi Meng, "Quasi-semilattices on networks", arXiv:2203.06674 (v1),
https://arxiv.org/abs/2203.06674. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_06674.GraphInverse

/-!
# Extended Chain Addition and Isomorphism `I(\Gamma) \simeq* T(\Gamma)` (`arXiv:2203.06674v1`)

This module formalizes the extended chain addition `\overline{\oplus}`, the `InverseSemigroup`
structure and idempotent semilattice characterization for `TensorPathSemigroup V`, the
multiplicative isomorphism `I(\Gamma) \simeq* T(\Gamma)`, and concrete quiver witnesses from
Section 5 of Yanhui Wang and Dazhi Meng, *Quasi-semilattices on networks*
(`arXiv:2203.06674v1`):

1. **Extended chain addition `\overline{\oplus}` and `InverseSemigroup` structure on `T(\Gamma)`**:
   explicit branch-by-branch extended chain addition `TensorPathSemigroup.chainAddExt`, the proof
   `chainAddExt_eq_mul`, the `InverseSemigroup` instance, and the idempotent characterization
   `TensorPathSemigroup.mem_idempotents_iff`.
2. **Isomorphism `I(\Gamma) \simeq* T(\Gamma)`**: explicit multiplicative isomorphism
   `GraphInvSemigroup.theta` with normal-form inverse `invThetaHom`, commutation `theta_star`, and
   the induced `InverseSemigroup` structure on `GraphInvSemigroup V`.
3. **Concrete witnesses**: nontriviality and non-commutativity witnesses on `OneLoopQuiver` and
   `TauCeti.Quiver.TotalPath.TwoVertexQuiver`.

## Main declarations

- `Papers.arxiv_2203_06674.TensorPathSemigroup.chainAddExt`,
  `TensorPathSemigroup.chainAddExt_eq_mul`, `TensorPathSemigroup.instInverseSemigroup`,
  `TensorPathSemigroup.mem_idempotents_iff`: extended chain addition, inverse semigroup structure,
  and idempotent semilattice characterization on `T(\Gamma)`.
- `Papers.arxiv_2203_06674.GraphInvSemigroup.theta`,
  `GraphInvSemigroup.instInverseSemigroup`: multiplicative isomorphism `I(\Gamma) \simeq* T(\Gamma)`
  and induced inverse semigroup structure on `I(\Gamma)`.
- `Papers.arxiv_2203_06674.OneLoopQuiver`, `Papers.arxiv_2203_06674.TwoVertexWitnesses`:
  concrete one-loop and two-vertex quiver witnesses.

## Source correspondence

- `main.tex` (Section 5, lines 503–594):
  - Definition 5.2 (lines 503–516): `TensorPathSemigroup.chainAddExt`,
    `TensorPathSemigroup.chainAddExt_eq_mul`.
  - Lemma 5.3 (lines 521–564): `TensorPathSemigroup.instInverseSemigroup`,
    `TensorPathSemigroup.mem_idempotents_iff`,
    `TensorPathSemigroup.pair_self_mul_pair_self_of_eq_comp`,
    `TensorPathSemigroup.pair_self_mul_pair_self_of_comp_eq`,
    `TensorPathSemigroup.pair_self_mul_pair_self_eq_zero`.
  - Proposition 5.4 (lines 566–593): `GraphInvSemigroup.theta`,
    `GraphInvSemigroup.instInverseSemigroup`.

## Formalization Notes

- Formalization notes on `main.tex` (`arXiv:2203.06674v1`):
  - In Definition 5.2 (line 509), the condition `t₁, t₂ ∈ T or t₁, t₂ ∈ T^* or
    t₁ ∈ T, t₂ ∈ T^* and φ(t₁) = ψ(t₂)` requires `φ(t₁) = ψ(t₂)` across all three disjuncts for
    `t₁ t₂` to form a directed path.
  - Proposition 5.4 states injectivity of `θ` without proof (line 592); we establish
    injectivity via an explicit inverse from `TensorPathSemigroup V` to `GraphInvSemigroup V`.
-/

public section

namespace Papers.arxiv_2203_06674

open Quiver TauCeti.Quiver

universe u v

section ExtendedChainAddition

namespace TensorPathSemigroup

variable {V : Type u} [Quiver.{v} V]

/-- Explicit extended chain addition `\overline{\oplus}` on pairs of generators in
`Option (NetworkTensor V)`, matching every branch of the piecewise definition. -/
@[expose] noncomputable def chainAddExt :
    Option (NetworkTensor V) → Option (NetworkTensor V) → TensorPathSemigroup V := by
  classical
  exact fun a b ↦
    match a, b with
    | none, _ => empty
    | _, none => empty
    | some t₁, some t₂ =>
      match t₁, t₂ with
      | t₁, .vertex v => if t₁.contra = v then gen (some t₁) else empty
      | .vertex u, t₂ => if u = t₂.cov then gen (some t₂) else empty
      | @NetworkTensor.edge _ _ u₁ w₁ e₁, @NetworkTensor.edge _ _ u₂ w₂ e₂ =>
        if h : w₁ = u₂ then pair (e₁.toPath.comp (h ▸ e₂.toPath)) .nil else empty
      | @NetworkTensor.invEdge _ _ u₁ w₁ e₁, @NetworkTensor.invEdge _ _ u₂ w₂ e₂ =>
        if h : u₁ = w₂ then pair .nil (e₂.toPath.comp (h.symm ▸ e₁.toPath)) else empty
      | @NetworkTensor.edge _ _ u₁ w₁ e₁, @NetworkTensor.invEdge _ _ u₂ w₂ e₂ =>
        if h : w₁ = w₂ then pair (h ▸ e₁.toPath) e₂.toPath else empty
      | @NetworkTensor.invEdge _ _ u₁ w₁ e₁, @NetworkTensor.edge _ _ u₂ w₂ e₂ =>
        if (⟨u₁, w₁, e₁⟩ : Σ x y, x ⟶ y) = ⟨u₂, w₂, e₂⟩ then
          gen (some (.vertex w₂)) else empty

/-- Defining equation for `TensorPathSemigroup.chainAddExt`. -/
theorem chainAddExt_def (a b : Option (NetworkTensor V)) :
    chainAddExt a b = by
      classical
      exact match a, b with
        | none, _ => empty
        | _, none => empty
        | some t₁, some t₂ =>
          match t₁, t₂ with
          | t₁, .vertex v => if t₁.contra = v then gen (some t₁) else empty
          | .vertex u, t₂ => if u = t₂.cov then gen (some t₂) else empty
          | @NetworkTensor.edge _ _ u₁ w₁ e₁, @NetworkTensor.edge _ _ u₂ w₂ e₂ =>
            if h : w₁ = u₂ then pair (e₁.toPath.comp (h ▸ e₂.toPath)) .nil else empty
          | @NetworkTensor.invEdge _ _ u₁ w₁ e₁, @NetworkTensor.invEdge _ _ u₂ w₂ e₂ =>
            if h : u₁ = w₂ then pair .nil (e₂.toPath.comp (h.symm ▸ e₁.toPath)) else empty
          | @NetworkTensor.edge _ _ u₁ w₁ e₁, @NetworkTensor.invEdge _ _ u₂ w₂ e₂ =>
            if h : w₁ = w₂ then pair (h ▸ e₁.toPath) e₂.toPath else empty
          | @NetworkTensor.invEdge _ _ u₁ w₁ e₁, @NetworkTensor.edge _ _ u₂ w₂ e₂ =>
            if (⟨u₁, w₁, e₁⟩ : Σ x y, x ⟶ y) = ⟨u₂, w₂, e₂⟩ then
              gen (some (.vertex w₂)) else empty := rfl

private theorem not_isPrefix_of_length_gt {u₁ t₁ u₂ t₂ : V} {p : Path u₁ t₁} {q : Path u₂ t₂}
    (h : q.length < p.length) : ¬ TotalPath.IsPrefix ⟨u₁, t₁, p⟩ ⟨u₂, t₂, q⟩ := by
  intro hp
  obtain ⟨rfl, z, hz⟩ := totalPath_isPrefix_iff.mp hp
  have hlen := congrArg Path.length hz
  simp only [Path.length_comp] at hlen; omega

private theorem not_isPrefix_nil_of_ne {u₁ u₂ t₂ : V} {q : Path u₂ t₂} (h : u₁ ≠ u₂) :
    ¬ TotalPath.IsPrefix ⟨u₁, u₁, (.nil : Path u₁ u₁)⟩ ⟨u₂, t₂, q⟩ := by
  intro hp; obtain ⟨hu, -, -⟩ := totalPath_isPrefix_iff.mp hp; exact h hu

private theorem total_eq_of_isPrefix_toPath {u₁ w₁ u₂ w₂ : V} (e₁ : u₁ ⟶ w₁) (e₂ : u₂ ⟶ w₂)
    (hp : TotalPath.IsPrefix ⟨u₁, w₁, e₁.toPath⟩ ⟨u₂, w₂, e₂.toPath⟩) :
    (⟨u₁, w₁, e₁⟩ : Σ x y, x ⟶ y) = ⟨u₂, w₂, e₂⟩ := by
  obtain ⟨rfl, z, hz⟩ := totalPath_isPrefix_iff.mp hp
  have hzlen := congrArg Path.length hz
  simp only [Path.length_comp, Path.length_toPath] at hzlen
  have hz0 : z.length = 0 := by omega
  obtain rfl := z.eq_of_length_zero hz0
  obtain rfl := z.eq_nil_of_length_zero hz0
  rw [Path.comp_nil] at hz
  obtain rfl := eq_of_heq (Path.hom_heq_of_cons_eq_cons hz)
  rfl

/-- Extended chain addition `chainAddExt` agrees with multiplication in `TensorPathSemigroup V`
on all generators in `Option (NetworkTensor V)`. -/
theorem chainAddExt_eq_mul (a b : Option (NetworkTensor V)) :
    chainAddExt a b = gen a * gen b := by
  rw [chainAddExt_def]
  cases a with
  | none => simp [empty_eq_zero]
  | some t₁ =>
    cases b with
    | none => simp [empty_eq_zero]
    | some t₂ =>
      cases t₁ <;> cases t₂ <;> dsimp only
      · split_ifs with h
        · simp only [NetworkTensor.contra_vertex] at h; subst h
          rw [gen_vertex, pair_mul_pair_of_comp .nil .nil .nil .nil .nil rfl, Path.comp_nil]
        · simp only [NetworkTensor.contra_vertex] at h
          exact (pair_mul_pair_eq_zero .nil .nil .nil .nil
            (not_isPrefix_nil_of_ne h) (not_isPrefix_nil_of_ne (Ne.symm h))).symm
      · split_ifs with h
        · simp only [NetworkTensor.cov_edge] at h; subst h
          rw [gen_vertex, gen_edge, pair_mul_pair_of_comp .nil .nil _ .nil _ (Path.nil_comp _),
            Path.nil_comp]
        · simp only [NetworkTensor.cov_edge] at h
          exact (pair_mul_pair_eq_zero .nil .nil _ .nil
            (not_isPrefix_nil_of_ne h) (not_isPrefix_of_length_gt (by simp))).symm
      · split_ifs with h
        · simp only [NetworkTensor.cov_invEdge] at h; subst h
          rw [gen_vertex, gen_invEdge, pair_mul_pair_of_comp .nil .nil .nil _ .nil rfl,
            Path.nil_comp]
        · simp only [NetworkTensor.cov_invEdge] at h
          exact (pair_mul_pair_eq_zero .nil .nil .nil _
            (not_isPrefix_nil_of_ne h) (not_isPrefix_nil_of_ne (Ne.symm h))).symm
      · split_ifs with h
        · simp only [NetworkTensor.contra_edge] at h; subst h
          rw [gen_edge, gen_vertex, pair_mul_pair_of_comp _ .nil .nil .nil .nil rfl, Path.comp_nil]
        · simp only [NetworkTensor.contra_edge] at h
          exact (pair_mul_pair_eq_zero _ .nil .nil .nil
            (not_isPrefix_nil_of_ne h) (not_isPrefix_nil_of_ne (Ne.symm h))).symm
      · split_ifs with h
        · subst h; dsimp only
          rw [gen_edge, gen_edge, pair_mul_pair_of_comp _ .nil _ .nil _ (Path.nil_comp _)]
        · exact (pair_mul_pair_eq_zero _ .nil _ .nil
            (not_isPrefix_nil_of_ne h) (not_isPrefix_of_length_gt (by simp))).symm
      · split_ifs with h
        · subst h; dsimp only
          rw [gen_edge, gen_invEdge, pair_mul_pair_of_comp _ .nil .nil _ .nil rfl, Path.comp_nil]
        · exact (pair_mul_pair_eq_zero _ .nil .nil _
            (not_isPrefix_nil_of_ne h) (not_isPrefix_nil_of_ne (Ne.symm h))).symm
      · split_ifs with h
        · simp only [NetworkTensor.contra_invEdge] at h; subst h
          rw [gen_invEdge, gen_vertex,
            pair_mul_pair_of_comp' .nil _ .nil .nil _ (Path.nil_comp _), Path.nil_comp]
        · simp only [NetworkTensor.contra_invEdge] at h
          exact (pair_mul_pair_eq_zero .nil _ .nil .nil
            (not_isPrefix_of_length_gt (by simp)) (not_isPrefix_nil_of_ne (Ne.symm h))).symm
      · split_ifs with h
        · obtain ⟨rfl, h'⟩ := Sigma.mk.inj h
          obtain ⟨rfl, he⟩ := Sigma.mk.inj (eq_of_heq h')
          obtain rfl := eq_of_heq he
          rw [gen_invEdge, gen_edge, gen_vertex,
            pair_mul_pair_of_comp .nil _ _ .nil .nil (by simp), Path.comp_nil]
        · exact (pair_mul_pair_eq_zero .nil _ _ .nil
            (fun hp ↦ h (total_eq_of_isPrefix_toPath _ _ hp))
            (fun hp ↦ h (total_eq_of_isPrefix_toPath _ _ hp).symm)).symm
      · split_ifs with h
        · subst h; dsimp only
          rw [gen_invEdge, gen_invEdge,
            pair_mul_pair_of_comp' .nil _ .nil _ _ (Path.nil_comp _)]
        · exact (pair_mul_pair_eq_zero .nil _ .nil _
            (not_isPrefix_of_length_gt (by simp)) (not_isPrefix_nil_of_ne (Ne.symm h))).symm

/-- Every element `x` of `TensorPathSemigroup V` satisfies `x * x = x` iff `x = 0` or `x = pair p p`
for some coterminal path `p`. -/
theorem mem_idempotents_iff (x : TensorPathSemigroup V) :
    x ∈ InverseSemigroup.idempotents (TensorPathSemigroup V) ↔
      x = 0 ∨ ∃ (u t : V) (p : Path u t), x = pair p p := by
  rw [InverseSemigroup.mem_idempotents_iff]
  constructor
  · intro hx
    cases x with
    | empty => exact Or.inl rfl
    | @pair u w t p q =>
      rcases pair_mul_pair_cases p q p q with
        ⟨h, z, hz, hmul⟩ | ⟨h, z, hz, hmul⟩ | ⟨-, -, hmul⟩
      · subst h; rw [hmul, pair_inj_same] at hx
        have hlen := congrArg Path.length hx.1; rw [Path.length_comp] at hlen
        have hz0 : z.length = 0 := by omega
        obtain rfl := z.eq_nil_of_length_zero hz0
        rw [Path.comp_nil] at hz; subst hz; exact Or.inr ⟨_, _, q, rfl⟩
      · subst h; rw [hmul, pair_inj_same] at hx
        have hlen := congrArg Path.length hx.2; rw [Path.length_comp] at hlen
        have hz0 : z.length = 0 := by omega
        obtain rfl := z.eq_nil_of_length_zero hz0
        rw [Path.comp_nil] at hz; subst hz; exact Or.inr ⟨_, _, p, rfl⟩
      · rw [hmul] at hx; exact False.elim (empty_ne_pair p q hx)
  · rintro (rfl | ⟨u, t, p, rfl⟩)
    · exact zero_mul 0
    · rw [pair_mul_pair_of_comp p p p p .nil (by simp), Path.comp_nil]

/-- Product of two idempotents `pair p p` and `pair q q` when `p = q z`. -/
theorem pair_self_mul_pair_self_of_eq_comp {u₁ t₁ u₂ t₂ : V} (p : Path u₁ t₁) (q : Path u₂ t₂)
    (h : u₂ = u₁) (z : Path t₂ t₁) (hz : (h ▸ q).comp z = p) :
    pair p p * pair q q = pair p p := by
  subst h; rw [pair_mul_pair_of_comp_eq p p q q rfl z hz, hz]

/-- Product of two idempotents `pair p p` and `pair q q` when `q = p w`. -/
theorem pair_self_mul_pair_self_of_comp_eq {u₁ t₁ u₂ t₂ : V} (p : Path u₁ t₁) (q : Path u₂ t₂)
    (h : u₁ = u₂) (w : Path t₁ t₂) (hw : (h ▸ p).comp w = q) :
    pair p p * pair q q = pair q q := by
  subst h; rw [pair_mul_pair_of_eq_comp p p q q rfl w hw, hw]

/-- Product of two idempotents `pair p p` and `pair q q` is `0` when neither prefix divides the
other. -/
theorem pair_self_mul_pair_self_eq_zero {u₁ t₁ u₂ t₂ : V} (p : Path u₁ t₁) (q : Path u₂ t₂)
    (h₁ : ¬ TotalPath.IsPrefix ⟨u₁, t₁, p⟩ ⟨u₂, t₂, q⟩)
    (h₂ : ¬ TotalPath.IsPrefix ⟨u₂, t₂, q⟩ ⟨u₁, t₁, p⟩) :
    pair p p * pair q q = 0 :=
  pair_mul_pair_eq_zero p p q q h₁ h₂

/-- Idempotents `pair p p` and `pair q q` commute in `TensorPathSemigroup V`. -/
theorem pair_self_mul_pair_self_comm {u₁ t₁ u₂ t₂ : V} (p : Path u₁ t₁) (q : Path u₂ t₂) :
    pair p p * pair q q = pair q q * pair p p := by
  by_cases h₁ : TotalPath.IsPrefix ⟨u₁, t₁, p⟩ ⟨u₂, t₂, q⟩
  · obtain ⟨h, w, hw⟩ := totalPath_isPrefix_iff.mp h₁
    rw [pair_self_mul_pair_self_of_comp_eq p q h w hw,
      pair_self_mul_pair_self_of_eq_comp q p h w hw]
  · by_cases h₂ : TotalPath.IsPrefix ⟨u₂, t₂, q⟩ ⟨u₁, t₁, p⟩
    · obtain ⟨h, z, hz⟩ := totalPath_isPrefix_iff.mp h₂
      rw [pair_self_mul_pair_self_of_eq_comp p q h z hz,
        pair_self_mul_pair_self_of_comp_eq q p h z hz]
    · rw [pair_self_mul_pair_self_eq_zero p q h₁ h₂,
        pair_self_mul_pair_self_eq_zero q p h₂ h₁]

/-- Inverse semigroup structure on `TensorPathSemigroup V`. -/
noncomputable instance instInverseSemigroup : InverseSemigroup (TensorPathSemigroup V) where
  toSemigroup := instSemigroupWithZero.toSemigroup
  toStarMul := instStarMul
  mul_star_mul_self s := by
    cases s with
    | empty => simp [empty_eq_zero]
    | @pair u w t p q =>
      rw [star_pair, pair_mul_pair_of_comp p q q p .nil (by simp), Path.comp_nil,
        pair_mul_pair_of_comp p p p q .nil (by simp), Path.comp_nil]
  comm_of_idempotent {e f} he hf := by
    rcases (mem_idempotents_iff e).mp he with rfl | ⟨u₁, t₁, p, rfl⟩
    · simp
    · rcases (mem_idempotents_iff f).mp hf with rfl | ⟨u₂, t₂, q, rfl⟩
      · simp
      · exact pair_self_mul_pair_self_comm p q

end TensorPathSemigroup

end ExtendedChainAddition

section IsomorphismSection

namespace GraphInvSemigroup

variable {V : Type u} [Quiver.{v} V]

/-- Homomorphism `I(\Gamma) \to T(\Gamma)` induced by sending tensor generators to
`TensorPathSemigroup.gen`. -/
@[expose] noncomputable def thetaHom (V : Type u) [Quiver.{v} V] :
    GraphInvSemigroup V →ₙ* TensorPathSemigroup V :=
  liftHom (fun x ↦ TensorPathSemigroup.gen (some x))
    zero_mul mul_zero
    (fun x ↦ by
      rw [← TensorPathSemigroup.chainAddExt_eq_mul, TensorPathSemigroup.chainAddExt_def]
      cases x <;> simp)
    (fun x ↦ by
      rw [← TensorPathSemigroup.chainAddExt_eq_mul, TensorPathSemigroup.chainAddExt_def]
      cases x <;> simp)
    (fun h ↦ by
      rw [← TensorPathSemigroup.chainAddExt_eq_mul, TensorPathSemigroup.chainAddExt_def]
      simp [h, TensorPathSemigroup.empty_eq_zero])
    (fun e f h ↦ by
      rw [← TensorPathSemigroup.chainAddExt_eq_mul, TensorPathSemigroup.chainAddExt_def]
      simp [h, TensorPathSemigroup.empty_eq_zero])
    (fun e ↦ by
      rw [← TensorPathSemigroup.chainAddExt_eq_mul, TensorPathSemigroup.chainAddExt_def]; simp)

@[simp] theorem thetaHom_zero : thetaHom V (0 : GraphInvSemigroup V) = 0 :=
  liftHom_zero _ _ _ _ _ _ _ _
@[simp] theorem thetaHom_ofTensor (x : NetworkTensor V) :
    thetaHom V (ofTensor x) = TensorPathSemigroup.gen (some x) :=
  liftHom_ofTensor _ _ _ _ _ _ _ _ x
@[simp] theorem thetaHom_ofVertex (v : V) :
    thetaHom V (ofVertex v) = TensorPathSemigroup.pair (.nil : Path v v) .nil :=
  liftHom_ofVertex _ _ _ _ _ _ _ _ v
@[simp] theorem thetaHom_ofEdge {u w : V} (e : u ⟶ w) :
    thetaHom V (ofEdge e) = TensorPathSemigroup.pair e.toPath .nil :=
  liftHom_ofEdge _ _ _ _ _ _ _ _ e
@[simp] theorem thetaHom_ofInvEdge {u w : V} (e : u ⟶ w) :
    thetaHom V (ofInvEdge e) = TensorPathSemigroup.pair .nil e.toPath :=
  liftHom_ofInvEdge _ _ _ _ _ _ _ _ e

/-- Embed a directed path `p : Path a b` into `GraphInvSemigroup V`. -/
@[expose] def ofPath {a b : V} : Path a b → GraphInvSemigroup V
  | .nil => ofVertex a
  | .cons p e => ofPath p * ofEdge e
/-- Defining equation for `GraphInvSemigroup.ofPath`. -/
theorem ofPath_def {a b : V} (p : Path a b) :
    ofPath p = match p with | .nil => ofVertex a | .cons q e => ofPath q * ofEdge e := by
  cases p <;> rfl
@[simp, grind =] theorem ofPath_nil (a : V) : ofPath (.nil : Path a a) = ofVertex a := rfl
@[simp, grind =] theorem ofPath_cons {a b c : V} (p : Path a b) (e : b ⟶ c) :
    ofPath (p.cons e) = ofPath p * ofEdge e := rfl
@[simp, grind =] theorem ofPath_toPath {a b : V} (e : a ⟶ b) : ofPath e.toPath = ofEdge e := by
  simp [Hom.toPath]
@[simp] theorem ofVertex_mul_ofPath {a b : V} (p : Path a b) :
    ofVertex a * ofPath p = ofPath p := by
  induction p with | nil => simp | cons p e ih => rw [ofPath_cons, ← mul_assoc, ih]
@[simp] theorem ofPath_mul_ofVertex {a b : V} (p : Path a b) :
    ofPath p * ofVertex b = ofPath p := by
  cases p with | nil => simp | cons p e => rw [ofPath_cons, mul_assoc, ofEdge_mul_ofVertex]
@[simp, grind =] theorem ofPath_comp {a b c : V} (p : Path a b) (q : Path b c) :
    ofPath (p.comp q) = ofPath p * ofPath q := by
  induction q with
  | nil => simp
  | cons q e ih => rw [Path.comp_cons, ofPath_cons, ih, ofPath_cons, mul_assoc]

/-- Embed the reversed path `q^*` of a directed path `q : Path a b` into `GraphInvSemigroup V`. -/
@[expose] def ofInvPath {a b : V} (p : Path a b) : GraphInvSemigroup V := star (ofPath p)
/-- Defining equation for `GraphInvSemigroup.ofInvPath`. -/
theorem ofInvPath_def {a b : V} (p : Path a b) : ofInvPath p = star (ofPath p) := rfl
@[simp, grind =] theorem ofInvPath_nil (a : V) : ofInvPath (.nil : Path a a) = ofVertex a := by
  simp [ofInvPath]
@[simp, grind =] theorem ofInvPath_cons {a b c : V} (p : Path a b) (e : b ⟶ c) :
    ofInvPath (p.cons e) = ofInvEdge e * ofInvPath p := by simp [ofInvPath]
@[simp, grind =] theorem ofInvPath_toPath {a b : V} (e : a ⟶ b) :
    ofInvPath e.toPath = ofInvEdge e := by simp [ofInvPath]
@[simp] theorem ofVertex_mul_ofInvPath {a b : V} (p : Path a b) :
    ofVertex b * ofInvPath p = ofInvPath p := by
  rw [ofInvPath, ← star_ofVertex b, ← star_mul, ofPath_mul_ofVertex]
@[simp] theorem ofInvPath_mul_ofVertex {a b : V} (p : Path a b) :
    ofInvPath p * ofVertex a = ofInvPath p := by
  rw [ofInvPath, ← star_ofVertex a, ← star_mul, ofVertex_mul_ofPath]
@[simp, grind =] theorem ofInvPath_comp {a b c : V} (p : Path a b) (q : Path b c) :
    ofInvPath (p.comp q) = ofInvPath q * ofInvPath p := by simp [ofInvPath]

@[simp] theorem ofInvPath_mul_ofPath_self {a b : V} (p : Path a b) :
    ofInvPath p * ofPath p = ofVertex b := by
  induction p with
  | nil => simp
  | @cons c d p e ih =>
    calc
      ofInvPath (p.cons e) * ofPath (p.cons e)
          = ofInvEdge e * (ofInvPath p * ofPath p) * ofEdge e := by
            simp only [ofInvPath_cons, ofPath_cons, mul_assoc]
      _ = ofInvEdge e * ofVertex c * ofEdge e := by rw [ih]
      _ = ofInvEdge e * ofEdge e := by rw [ofInvEdge_mul_ofVertex]
      _ = ofVertex d := ofInvEdge_mul_ofEdge_self e

private theorem isPrefix_prepend_arrow {w c t t' : V} (e : w ⟶ c) {p : Path c t} {q : Path c t'}
    (h : TotalPath.IsPrefix ⟨c, t, p⟩ ⟨c, t', q⟩) :
    TotalPath.IsPrefix ⟨w, t, e.toPath.comp p⟩ ⟨w, t', e.toPath.comp q⟩ := by
  obtain ⟨_, z, hz⟩ := TensorPathSemigroup.totalPath_isPrefix_iff.mp h
  dsimp only at hz
  exact TensorPathSemigroup.totalPath_isPrefix_iff.mpr ⟨rfl, z, by rw [Path.comp_assoc, hz]⟩

/-- When neither `q` nor `x` is a prefix of the other, `ofInvPath q * ofPath x = 0` in
`GraphInvSemigroup V`. -/
theorem ofInvPath_mul_ofPath_eq_zero {w t u' t' : V} (q : Path w t) (x : Path u' t')
    (h₁ : ¬ TotalPath.IsPrefix ⟨w, t, q⟩ ⟨u', t', x⟩)
    (h₂ : ¬ TotalPath.IsPrefix ⟨u', t', x⟩ ⟨w, t, q⟩) :
    ofInvPath q * ofPath x = 0 := by
  suffices ∀ n : ℕ, ∀ {w t u' t' : V} (q : Path w t) (x : Path u' t'),
      q.length + x.length = n → ¬ TotalPath.IsPrefix ⟨w, t, q⟩ ⟨u', t', x⟩ →
      ¬ TotalPath.IsPrefix ⟨u', t', x⟩ ⟨w, t, q⟩ → ofInvPath q * ofPath x = 0 from
    this (q.length + x.length) q x rfl h₁ h₂
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w t u' t' q x hlen h₁ h₂
    by_cases hq0 : q.length = 0
    · obtain rfl := q.eq_of_length_zero hq0; obtain rfl := q.eq_nil_of_length_zero hq0
      have hne : w ≠ u' := fun heq ↦ by
        subst heq; exact h₁ (TotalPath.isPrefix_iff.mpr ⟨⟨w, t', x⟩, by simp⟩)
      rw [ofInvPath_nil, ← ofVertex_mul_ofPath x, ← mul_assoc, ofVertex_mul_ofVertex_ne hne,
        zero_mul]
    · by_cases hx0 : x.length = 0
      · obtain rfl := x.eq_of_length_zero hx0; obtain rfl := x.eq_nil_of_length_zero hx0
        have hne : w ≠ u' := fun heq ↦ by
          subst heq; exact h₂ (TotalPath.isPrefix_iff.mpr ⟨⟨w, t, q⟩, by simp⟩)
        rw [ofPath_nil, ← ofInvPath_mul_ofVertex q, mul_assoc, ofVertex_mul_ofVertex_ne hne,
          mul_zero]
      · obtain ⟨c₁, e₁, q', hq_eq, hq_len⟩ := (Path.length_ne_zero_iff_eq_comp q).mp hq0
        obtain ⟨c₂, e₂, x', hx_eq, hx_len⟩ := (Path.length_ne_zero_iff_eq_comp x).mp hx0
        subst hq_eq; subst hx_eq
        by_cases heq : (⟨w, c₁, e₁⟩ : Σ a b, a ⟶ b) = ⟨u', c₂, e₂⟩
        · obtain ⟨rfl, h'⟩ := Sigma.mk.inj heq
          obtain ⟨rfl, he⟩ := Sigma.mk.inj (eq_of_heq h'); obtain rfl := eq_of_heq he
          have h₁' : ¬ TotalPath.IsPrefix ⟨c₁, t, q'⟩ ⟨c₁, t', x'⟩ :=
            fun hp ↦ h₁ (isPrefix_prepend_arrow e₁ hp)
          have h₂' : ¬ TotalPath.IsPrefix ⟨c₁, t', x'⟩ ⟨c₁, t, q'⟩ :=
            fun hp ↦ h₂ (isPrefix_prepend_arrow e₁ hp)
          calc
            ofInvPath (e₁.toPath.comp q') * ofPath (e₁.toPath.comp x')
                = ofInvPath q' * (ofInvEdge e₁ * ofEdge e₁) * ofPath x' := by
                  simp only [ofInvPath_comp, ofPath_comp, ofInvPath_toPath, ofPath_toPath,
                    mul_assoc]
            _ = (ofInvPath q' * ofVertex c₁) * ofPath x' := by rw [ofInvEdge_mul_ofEdge_self]
            _ = ofInvPath q' * ofPath x' := by rw [ofInvPath_mul_ofVertex]
            _ = 0 := ih _ (by omega) q' x' rfl h₁' h₂'
        · calc
            ofInvPath (e₁.toPath.comp q') * ofPath (e₂.toPath.comp x')
                = ofInvPath q' * (ofInvEdge e₁ * ofEdge e₂) * ofPath x' := by
                  simp only [ofInvPath_comp, ofPath_comp, ofInvPath_toPath, ofPath_toPath,
                    mul_assoc]
            _ = 0 := by rw [ofInvEdge_mul_ofEdge_ne e₁ e₂ heq, mul_zero, zero_mul]

/-- Explicit inverse homomorphism `T(\Gamma) \to I(\Gamma)` sending `0 \mapsto 0` and
`p q^* \mapsto ofPath p * ofInvPath q`. -/
@[expose] def invThetaHom (V : Type u) [Quiver.{v} V] :
    TensorPathSemigroup V →ₙ* GraphInvSemigroup V where
  toFun
    | .empty => 0
    | .pair p q => ofPath p * ofInvPath q
  map_mul' a b := by
    cases a with
    | empty => simp [TensorPathSemigroup.empty_eq_zero]
    | @pair u w t p q =>
      cases b with
      | empty => simp [TensorPathSemigroup.empty_eq_zero]
      | @pair u' w' t' x y =>
        rcases TensorPathSemigroup.pair_mul_pair_cases p q x y with
          ⟨rfl, z, hz, hmul⟩ | ⟨rfl, z, hz, hmul⟩ | ⟨h₁, h₂, hmul⟩
        · rw [hmul]; dsimp only at hz; subst hz
          calc
            ofPath (p.comp z) * ofInvPath y = (ofPath p * ofPath z) * ofInvPath y := by
              rw [ofPath_comp]
            _ = ofPath p * ((ofInvPath q * ofPath q) * ofPath z) * ofInvPath y := by
              rw [ofInvPath_mul_ofPath_self, ofVertex_mul_ofPath]
            _ = (ofPath p * ofInvPath q) * (ofPath (q.comp z) * ofInvPath y) := by
              simp only [ofPath_comp, mul_assoc]
        · rw [hmul]; dsimp only at hz; subst hz
          calc
            ofPath p * ofInvPath (y.comp z)
                = ofPath p * (ofInvPath z * ofInvPath y) := by rw [ofInvPath_comp]
            _ = ofPath p * (ofInvPath z * (ofInvPath x * ofPath x)) * ofInvPath y := by
              rw [ofInvPath_mul_ofPath_self, ofInvPath_mul_ofVertex, mul_assoc]
            _ = (ofPath p * ofInvPath (x.comp z)) * (ofPath x * ofInvPath y) := by
              simp only [ofInvPath_comp, mul_assoc]
        · rw [hmul]
          calc
            (0 : GraphInvSemigroup V) = ofPath p * (ofInvPath q * ofPath x) * ofInvPath y := by
              rw [ofInvPath_mul_ofPath_eq_zero q x h₁ h₂, mul_zero, zero_mul]
            _ = (ofPath p * ofInvPath q) * (ofPath x * ofInvPath y) := by
              simp only [mul_assoc]

@[simp] theorem invThetaHom_zero : invThetaHom V (0 : TensorPathSemigroup V) = 0 := rfl
@[simp] theorem invThetaHom_pair {u w t : V} (p : Path u t) (q : Path w t) :
    invThetaHom V (TensorPathSemigroup.pair p q) = ofPath p * ofInvPath q := rfl

@[simp] theorem thetaHom_ofPath {a b : V} (p : Path a b) :
    thetaHom V (ofPath p) = TensorPathSemigroup.pair p .nil := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [ofPath_cons, map_mul, ih, thetaHom_ofEdge,
      TensorPathSemigroup.pair_mul_pair_of_comp p .nil e.toPath .nil e.toPath (Path.nil_comp _)]
    rfl

@[simp] theorem thetaHom_ofInvPath {a b : V} (p : Path a b) :
    thetaHom V (ofInvPath p) = TensorPathSemigroup.pair .nil p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [ofInvPath_cons, map_mul, ih, thetaHom_ofInvEdge,
      TensorPathSemigroup.pair_mul_pair_of_comp' .nil e.toPath .nil p e.toPath (Path.nil_comp _)]
    rfl

/-- Explicit multiplicative isomorphism `\theta : I(\Gamma) \simeq* T(\Gamma)` between the graph
inverse semigroup and the tensor path semigroup of an arbitrary quiver `V`. -/
@[expose] noncomputable def theta (V : Type u) [Quiver.{v} V] :
    GraphInvSemigroup V ≃* TensorPathSemigroup V where
  toFun := thetaHom V
  invFun := invThetaHom V
  left_inv := by
    have hcomp : (invThetaHom V).comp (thetaHom V) = MulHom.id (GraphInvSemigroup V) := by
      refine hom_ext (by simp) fun x ↦ ?_
      cases x <;> (simp; rfl)
    exact DFunLike.congr_fun hcomp
  right_inv s := by
    cases s with
    | empty => rfl
    | @pair u w t p q =>
      change thetaHom V (ofPath p * ofInvPath q) = TensorPathSemigroup.pair p q
      rw [map_mul, thetaHom_ofPath, thetaHom_ofInvPath,
        TensorPathSemigroup.pair_mul_pair_of_comp p .nil .nil q .nil rfl, Path.comp_nil]
  map_mul' := (thetaHom V).map_mul

@[simp, grind =] theorem theta_zero : theta V (0 : GraphInvSemigroup V) = 0 := by simp [theta]
@[simp, grind =] theorem theta_ofTensor (x : NetworkTensor V) :
    theta V (ofTensor x) = TensorPathSemigroup.gen (some x) := by simp [theta]
@[simp, grind =] theorem theta_ofVertex (v : V) :
    theta V (ofVertex v) = TensorPathSemigroup.gen (some (.vertex v)) := by simp [theta]
@[simp, grind =] theorem theta_ofEdge {u w : V} (e : u ⟶ w) :
    theta V (ofEdge e) = TensorPathSemigroup.gen (some (.edge e)) := by simp [theta]
@[simp, grind =] theorem theta_ofInvEdge {u w : V} (e : u ⟶ w) :
    theta V (ofInvEdge e) = TensorPathSemigroup.gen (some (.invEdge e)) := by simp [theta]
@[simp, grind =] theorem theta_symm_zero :
    (theta V).symm (0 : TensorPathSemigroup V) = 0 := rfl
@[simp, grind =] theorem theta_symm_pair {u w t : V} (p : Path u t) (q : Path w t) :
    (theta V).symm (TensorPathSemigroup.pair p q) = ofPath p * ofInvPath q := rfl
@[simp, grind =] theorem theta_symm_gen (a : Option (NetworkTensor V)) :
    (theta V).symm (TensorPathSemigroup.gen a) =
      match a with | none => 0 | some x => ofTensor x := by
  cases a with
  | none => simp [TensorPathSemigroup.empty_eq_zero]
  | some x => cases x <;> (simp; rfl)

/-- The isomorphism `theta V` commutes with `star`. -/
@[simp, grind =] theorem theta_star (x : GraphInvSemigroup V) :
    theta V (star x) = star (theta V x) := by
  induction x using induction_on with
  | h a =>
    cases a with
    | none =>
      rw [mk_none, star_zero, theta_zero, TensorPathSemigroup.star_zero]
    | some w =>
      induction w using FreeSemigroup.recOnMul with
      | ih1 t =>
        rw [← ofTensor_def]
        cases t <;> simp
      | ih2 t w' _ ihw =>
        rw [mk_cons_word, star_mul, map_mul, map_mul, star_mul, ihw]
        cases t <;> simp

/-- Normal-form reduction in `GraphInvSemigroup V`: every element is either `0` or of the form
`ofPath p * ofInvPath q` for coterminal directed paths `p` and `q`. -/
theorem eq_zero_or_exists_ofPath_mul_ofInvPath (x : GraphInvSemigroup V) :
    x = 0 ∨ ∃ (u w t : V) (p : Path u t) (q : Path w t), x = ofPath p * ofInvPath q := by
  have hx : (theta V).symm (theta V x) = x := (theta V).left_inv x
  cases h : theta V x with
  | empty => left; rw [← hx, h]; rfl
  | @pair u w t p q => right; refine ⟨u, w, t, p, q, ?_⟩; rw [← hx, h, theta_symm_pair]

/-- Inverse semigroup structure on `GraphInvSemigroup V`, transferred across `theta V`. -/
noncomputable instance instInverseSemigroup : InverseSemigroup (GraphInvSemigroup V) where
  toSemigroup := instSemigroupWithZero.toSemigroup
  toStarMul := instStarMul
  mul_star_mul_self s := by
    apply (theta V).injective
    rw [map_mul, map_mul, theta_star]
    exact InverseSemigroup.mul_star_mul_self (theta V s)
  comm_of_idempotent {e f} he hf := by
    apply (theta V).injective
    rw [map_mul, map_mul]
    exact InverseSemigroup.comm_of_idempotent
      (by simpa [map_mul] using congrArg (theta V) he)
      (by simpa [map_mul] using congrArg (theta V) hf)

end GraphInvSemigroup

end IsomorphismSection

section Witnesses

open TauCeti.Quiver.TotalPath

/-- Single-vertex carrier for the one-loop quiver generating the bicyclic monoid with zero. -/
inductive OneLoopQuiver : Type
  | /-- The unique vertex. -/ pt : OneLoopQuiver
  deriving DecidableEq

/-- Arrow type of `OneLoopQuiver`: a single self-loop `loop : pt ⟶ pt`. -/
inductive OneLoopArrow : OneLoopQuiver → OneLoopQuiver → Type
  | /-- The unique self-loop at `pt`. -/ loop : OneLoopArrow .pt .pt
  deriving DecidableEq

/-- Canonical quiver instance on `OneLoopQuiver`. -/
instance instQuiverOneLoopQuiver : Quiver OneLoopQuiver := ⟨OneLoopArrow⟩

namespace OneLoopQuiver

/-- The unique self-loop arrow in `OneLoopQuiver` viewed in `Quiver.Hom`. -/
abbrev loopE : (OneLoopQuiver.pt : OneLoopQuiver) ⟶ .pt := OneLoopArrow.loop

/-- `TensorPathSemigroup OneLoopQuiver` is nontrivial (`pair .nil .nil ≠ 0`). -/
instance instNontrivialTensorPathSemigroup : Nontrivial (TensorPathSemigroup OneLoopQuiver) :=
  ⟨⟨TensorPathSemigroup.pair (.nil : Path OneLoopQuiver.pt OneLoopQuiver.pt) .nil, 0,
    TensorPathSemigroup.pair_ne_empty _ _⟩⟩

/-- `GraphInvSemigroup OneLoopQuiver` is nontrivial (`ofVertex .pt ≠ 0`). -/
instance instNontrivialGraphInvSemigroup : Nontrivial (GraphInvSemigroup OneLoopQuiver) :=
  ⟨⟨GraphInvSemigroup.ofVertex .pt, 0, fun h ↦ by
    have h' := congrArg (GraphInvSemigroup.theta OneLoopQuiver) h
    simp only [GraphInvSemigroup.theta_ofVertex, TensorPathSemigroup.gen_vertex,
      GraphInvSemigroup.theta_zero, ← TensorPathSemigroup.empty_eq_zero] at h'
    exact TensorPathSemigroup.pair_ne_empty _ _ h'⟩⟩

/-- In the one-loop graph inverse semigroup (bicyclic monoid with zero), `e^* * e = pt`. -/
theorem ofInvEdge_mul_ofEdge_eq_ofVertex :
    GraphInvSemigroup.ofInvEdge loopE * GraphInvSemigroup.ofEdge loopE =
      GraphInvSemigroup.ofVertex OneLoopQuiver.pt :=
  GraphInvSemigroup.ofInvEdge_mul_ofEdge_self loopE

/-- In the one-loop graph inverse semigroup, `e * e^* ≠ pt` (non-commutativity of the bicyclic
relation). -/
theorem ofEdge_mul_ofInvEdge_ne_ofVertex :
    GraphInvSemigroup.ofEdge loopE * GraphInvSemigroup.ofInvEdge loopE ≠
      GraphInvSemigroup.ofVertex OneLoopQuiver.pt := by
  intro h
  have h' := congrArg (GraphInvSemigroup.theta OneLoopQuiver) h
  rw [map_mul, GraphInvSemigroup.theta_ofEdge, GraphInvSemigroup.theta_ofInvEdge,
    GraphInvSemigroup.theta_ofVertex, TensorPathSemigroup.gen_edge,
    TensorPathSemigroup.gen_invEdge, TensorPathSemigroup.gen_vertex,
    TensorPathSemigroup.pair_mul_pair_of_comp loopE.toPath .nil .nil loopE.toPath .nil rfl,
    Path.comp_nil] at h'
  have hlen := congrArg Path.length (TensorPathSemigroup.pair_inj_same.mp h').1
  simp at hlen

/-- In `GraphInvSemigroup OneLoopQuiver`, `e * e^* ≠ e^* * e`. -/
theorem ofEdge_mul_ofInvEdge_ne_ofInvEdge_mul_ofEdge :
    GraphInvSemigroup.ofEdge loopE * GraphInvSemigroup.ofInvEdge loopE ≠
      GraphInvSemigroup.ofInvEdge loopE * GraphInvSemigroup.ofEdge loopE := by
  rw [ofInvEdge_mul_ofEdge_eq_ofVertex]
  exact ofEdge_mul_ofInvEdge_ne_ofVertex

/-- In `GraphInvSemigroup OneLoopQuiver`, `e * e^*` is a nonzero idempotent. -/
theorem ofEdge_mul_ofInvEdge_mem_idempotents_and_ne_zero :
    GraphInvSemigroup.ofEdge loopE * GraphInvSemigroup.ofInvEdge loopE ∈
        InverseSemigroup.idempotents (GraphInvSemigroup OneLoopQuiver) ∧
      GraphInvSemigroup.ofEdge loopE * GraphInvSemigroup.ofInvEdge loopE ≠ 0 := by
  refine ⟨?_, ?_⟩
  · simpa [GraphInvSemigroup.star_ofEdge] using
      InverseSemigroup.mul_star_self_mem_idempotents (GraphInvSemigroup.ofEdge loopE)
  · intro h
    have h' := congrArg (GraphInvSemigroup.theta OneLoopQuiver) h
    rw [map_mul, GraphInvSemigroup.theta_ofEdge, GraphInvSemigroup.theta_ofInvEdge,
      GraphInvSemigroup.theta_zero, TensorPathSemigroup.gen_edge,
      TensorPathSemigroup.gen_invEdge,
      TensorPathSemigroup.pair_mul_pair_of_comp loopE.toPath .nil .nil loopE.toPath .nil rfl,
      Path.comp_nil] at h'
    exact TensorPathSemigroup.pair_ne_empty _ _ h'

end OneLoopQuiver

namespace TwoVertexWitnesses

/-- Self-loop at `v₀` in `TwoVertexQuiver`. -/
abbrev loopArrow : (TwoVertexQuiver.v₀ : TwoVertexQuiver) ⟶ .v₀ := TwoVertexArrow.loop₀
/-- Forward arrow `v₀ ⟶ v₁` in `TwoVertexQuiver`. -/
abbrev forwardArrow : (TwoVertexQuiver.v₀ : TwoVertexQuiver) ⟶ .v₁ := TwoVertexArrow.to₁
/-- Return arrow `v₁ ⟶ v₀` in `TwoVertexQuiver`. -/
abbrev returnArrow : (TwoVertexQuiver.v₁ : TwoVertexQuiver) ⟶ .v₀ := TwoVertexArrow.to₀

/-- In `GraphInvSemigroup TwoVertexQuiver`, distinct vertex projections multiply to `0`. -/
theorem ofVertex_v₀_mul_ofVertex_v₁ :
    GraphInvSemigroup.ofVertex TwoVertexQuiver.v₀ *
        GraphInvSemigroup.ofVertex TwoVertexQuiver.v₁ = 0 :=
  GraphInvSemigroup.ofVertex_mul_ofVertex_ne (by decide)

/-- In `GraphInvSemigroup TwoVertexQuiver`, `to₁^* * to₀ = 0`. -/
theorem ofInvEdge_to₁_mul_ofEdge_to₀ :
    GraphInvSemigroup.ofInvEdge forwardArrow * GraphInvSemigroup.ofEdge returnArrow = 0 :=
  GraphInvSemigroup.ofInvEdge_mul_ofEdge_ne _ _ (fun h ↦ by cases (Sigma.mk.inj h).1)

/-- In `GraphInvSemigroup TwoVertexQuiver`, the 2-cycle product `to₁ * to₀` is nonzero. -/
theorem ofEdge_to₁_mul_ofEdge_to₀_ne_zero :
    GraphInvSemigroup.ofEdge forwardArrow * GraphInvSemigroup.ofEdge returnArrow ≠ 0 := by
  intro h
  have h' := congrArg (GraphInvSemigroup.theta TwoVertexQuiver) h
  rw [map_mul, GraphInvSemigroup.theta_ofEdge, GraphInvSemigroup.theta_ofEdge,
    GraphInvSemigroup.theta_zero, TensorPathSemigroup.gen_edge, TensorPathSemigroup.gen_edge,
    TensorPathSemigroup.pair_mul_pair_of_comp forwardArrow.toPath .nil returnArrow.toPath .nil
      returnArrow.toPath (Path.nil_comp _)] at h'
  exact TensorPathSemigroup.pair_ne_empty _ _ h'

private theorem not_isPrefix_toPath_v₀_v₁ {u₁ u₂ : TwoVertexQuiver}
    (e₁ : TwoVertexQuiver.v₀ ⟶ u₁) (e₂ : TwoVertexQuiver.v₀ ⟶ u₂) (hne : u₁ ≠ u₂) :
    ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨.v₀, u₁, e₁.toPath⟩ ⟨.v₀, u₂, e₂.toPath⟩ := by
  intro hp
  obtain ⟨h, z, hz⟩ := TensorPathSemigroup.totalPath_isPrefix_iff.mp hp
  have hlen := congrArg Path.length hz
  simp only [Path.length_comp, Path.length_toPath] at hlen
  have hz0 : z.length = 0 := by omega
  exact hne (z.eq_of_length_zero hz0)

/-- Orthogonal nonzero idempotents `to₁ to₁^*` and `loop₀ loop₀^*` in
`TensorPathSemigroup TwoVertexQuiver` multiply to `0`. -/
theorem pair_to₁_mul_pair_loop₀_eq_zero :
    TensorPathSemigroup.pair forwardArrow.toPath forwardArrow.toPath *
        TensorPathSemigroup.pair loopArrow.toPath loopArrow.toPath = 0 :=
  TensorPathSemigroup.pair_self_mul_pair_self_eq_zero _ _
    (not_isPrefix_toPath_v₀_v₁ forwardArrow loopArrow (by decide))
    (not_isPrefix_toPath_v₀_v₁ loopArrow forwardArrow (by decide))

/-- Nested prefix idempotents `loop₀ loop₀^*` and `(loop₀ to₁)(loop₀ to₁)^*` in
`TensorPathSemigroup TwoVertexQuiver` satisfy `e₁ * e₂ = e₂`. -/
theorem pair_loop₀_mul_pair_loop₀_to₁ :
    TensorPathSemigroup.pair loopArrow.toPath loopArrow.toPath *
        TensorPathSemigroup.pair (loopArrow.toPath.comp forwardArrow.toPath)
          (loopArrow.toPath.comp forwardArrow.toPath) =
      TensorPathSemigroup.pair (loopArrow.toPath.comp forwardArrow.toPath)
        (loopArrow.toPath.comp forwardArrow.toPath) :=
  TensorPathSemigroup.pair_self_mul_pair_self_of_comp_eq _ _ rfl forwardArrow.toPath rfl

end TwoVertexWitnesses

end Witnesses

end Papers.arxiv_2203_06674
