module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimpy Chauhan, Indivar Gupta, Rashmi Verma,
   "Characteristic properties of $\sigma$-A-nuclei of a quasigroup", arXiv:2205.00234,
   https://arxiv.org/abs/2205.00234. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00234.IsostrophyAndParastrophe
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases

/-!
# $\sigma$-A-Nuclei in Inverse Quasigroups

Formalization of Section 4 (, lines 1046–1175) of *Characteristic properties of
$\sigma$-A-nuclei of a quasigroup* (`arXiv:2205.00234`):
- Normalizer & triple API: `triple3`, `mem_normalizer_iff_conj_eq`, `inv_mem_normalizer_iff`.
- Subsection 4.1 (, lines 1052–1106): $(\alpha, \beta, \gamma)$-inverse, WIP, CI, $(r, s,
  t)$-inverse, and $m$-inverse quasigroups, conjugations, bijections,
  `Subgroup.normalizer` inclusions, and component-set identities.
- Subsection 4.2 (, lines 1110–1175): $\lambda$-inverse,
  LIP, $\rho$-inverse, RIP, IP,
  WCIP, and $\mu$-inverse quasigroups, involution proofs
  ($\lambda^2 = \varepsilon$, $\rho^2 = \varepsilon$, $J^2 = \varepsilon$), and component sets.

## Formalization Notes
- Line 1072 states that a WIP quasigroup is a $(J, \varepsilon, J)$-inverse quasigroup; under
  non-involutive $J$, `IsWIP q J` is equivalent to `IsAlphaBetaGammaInverse q J⁻¹ 1 J⁻¹`
  (`isWIP_iff_alphaBetaGammaInverse`). Lines 1073 and 1106 hold unconditionally.
- Line 1151 prints "an LIP-quasigroup is a $\rho$-inverse quasigroup" where RIP was intended.
-/

public section

namespace Papers.arxiv_2205_00234

open scoped Pointwise

/-! ### Normalizer API and Permutation Triples -/

section NormalizerAndTriples

/-- Build a 3-tuple of permutations `Fin 3 → RPerm Q` from `(a, b, c)`. -/
def triple3 {Q : Type*} (a b c : RPerm Q) : Fin 3 → RPerm Q := ![a, b, c]
theorem triple3_def {Q : Type*} (a b c : RPerm Q) : triple3 a b c = ![a, b, c] := (rfl)
@[simp] theorem triple3_0 {Q : Type*} (a b c : RPerm Q) : triple3 a b c 0 = a := (rfl)
@[simp] theorem triple3_1 {Q : Type*} (a b c : RPerm Q) : triple3 a b c 1 = b := (rfl)
@[simp] theorem triple3_2 {Q : Type*} (a b c : RPerm Q) : triple3 a b c 2 = c := (rfl)

private theorem fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

private theorem table5_comp_of_aus {Q : Type*} {q : Quasigroup Q} {p : Perm3}
    {α β γ : RPerm Q} {σ : Perm3} {u : NucleusKind} {i : Fin 3} {S : Set (RPerm Q)}
    {f : Fin 3 → RPerm Q} (haus : (⟨p, triple3 α β γ⟩ : Isostrophism Q) ∈ autostrophySubgroup q)
    (hrow : sigmaANucleusComp (isostrophe q ⟨p, f⟩) σ u i = S)
    (h0 : f 0 = α := by rfl) (h1 : f 1 = β := by rfl) (h2 : f 2 = γ := by rfl) :
    sigmaANucleusComp q σ u i = S := by
  have hf : f = triple3 α β γ := funext fun k ↦ by
    rcases fin3_cases k with rfl | rfl | rfl <;> simp [h0, h1, h2]
  rwa [hf, (mem_autostrophySubgroup q _).mp haus] at hrow

private theorem mem_conj_set_iff {G : Type*} [Group G] (a b : G) (S : Set G) (x : G) :
    x ∈ ({a⁻¹} * S * {b} : Set G) ↔ a * x * b⁻¹ ∈ S := by
  simp only [Set.mem_mul, Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ ⟨a⁻¹ * (a * x * b⁻¹), ⟨a⁻¹, rfl, a * x * b⁻¹, hx, rfl⟩, b, rfl, ?_⟩⟩
  · rintro ⟨_, ⟨_, rfl, y, hy, rfl⟩, _, rfl, rfl⟩
    simpa only [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] using hy
  · simp only [mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]

/-- Membership in `Subgroup.normalizer S` is equivalent to `{g⁻¹} * S * {g} = S`. -/
theorem mem_normalizer_iff_conj_eq {G : Type*} [Group G] (S : Set G) (g : G) :
    g ∈ Subgroup.normalizer S ↔ {g⁻¹} * S * {g} = S := by
  rw [Subgroup.mem_set_normalizer_iff, Set.ext_iff]
  exact forall_congr' fun x ↦ by rw [mem_conj_set_iff]; exact iff_comm

/-- Membership in `Subgroup.normalizer S` is invariant under group inversion. -/
theorem inv_mem_normalizer_iff {G : Type*} [Group G] (S : Set G) (g : G) :
    g⁻¹ ∈ Subgroup.normalizer S ↔ g ∈ Subgroup.normalizer S :=
  Subgroup.inv_mem_iff (Subgroup.normalizer S)

private theorem singleton_one_mul_set {G : Type*} [Group G] (S : Set G) :
    ({(1 : G)} * S : Set G) = S := by ext x; simp
private theorem set_mul_singleton_one {G : Type*} [Group G] (S : Set G) :
    (S * {(1 : G)} : Set G) = S := by ext x; simp
private theorem conj_set_step {G : Type*} [Group G] (a b c d : G) (S : Set G) :
    ({a⁻¹} * ({b⁻¹} * S * {c}) * {d} : Set G) = {(b * a)⁻¹} * S * {c * d} := by
  ext x; rw [mem_conj_set_iff, mem_conj_set_iff, mem_conj_set_iff]
  simp only [mul_assoc, mul_inv_rev]

private theorem normalizer_of_conj_cycle2 {G : Type*} [Group G] {S T : Set G} {g : G}
    (h1 : S = {g⁻¹} * T * {g}) (h2 : T = {g⁻¹} * S * {g}) : g ^ 2 ∈ Subgroup.normalizer S := by
  rw [mem_normalizer_iff_conj_eq, sq]
  calc {(g * g)⁻¹} * S * {g * g} = {g⁻¹} * ({g⁻¹} * S * {g}) * {g} :=
        (conj_set_step g g g g S).symm
    _ = S := by rw [← h2, ← h1]

private theorem normalizer_of_conj_chain3 {G : Type*} [Group G] {S T U : Set G}
    {a₁ b₁ a₂ b₂ a₃ b₃ g : G} (h1 : S = {a₁⁻¹} * T * {b₁})
    (h2 : T = {a₂⁻¹} * U * {b₂}) (h3 : U = {a₃⁻¹} * S * {b₃})
    (ha : a₃ * a₂ * a₁ = g := by simp) (hb : b₃ * b₂ * b₁ = g := by simp) :
    g ∈ Subgroup.normalizer S := by
  rw [mem_normalizer_iff_conj_eq]
  have heq : {g⁻¹} * S * {g} = {(a₃ * a₂ * a₁)⁻¹} * S * {b₃ * b₂ * b₁} := by rw [ha, hb]
  rw [heq, ← conj_set_step a₁ (a₃ * a₂) (b₃ * b₂) b₁, ← conj_set_step a₂ a₃ b₃ b₂, ← h3, ← h2]
  exact h1.symm

private theorem normalizer_of_conj_cycle3 {G : Type*} [Group G] {S T U : Set G} {g : G}
    (h1 : S = {g⁻¹} * T * {g}) (h2 : T = {g⁻¹} * U * {g}) (h3 : U = {g⁻¹} * S * {g}) :
    g ^ 3 ∈ Subgroup.normalizer S :=
  normalizer_of_conj_chain3 h1 h2 h3 (by rw [pow_succ, sq]) (by rw [pow_succ, sq])

private theorem perm12_mul_perm132 : perm12 * perm132 = perm23 := by apply perm3_ext <;> simp
private theorem perm13_mul_perm132 : perm13 * perm132 = perm12 := by apply perm3_ext <;> simp
private theorem perm23_mul_perm132 : perm23 * perm132 = perm13 := by apply perm3_ext <;> simp
private theorem perm123_mul_perm12 : perm123 * perm12 = perm23 := by apply perm3_ext <;> simp
private theorem perm123_mul_perm13 : perm123 * perm13 = perm12 := by apply perm3_ext <;> simp
private theorem perm123_mul_perm23 : perm123 * perm23 = perm13 := by apply perm3_ext <;> simp
private theorem perm132_mul_perm12 : perm132 * perm12 = perm13 := by apply perm3_ext <;> simp
private theorem perm132_mul_perm13 : perm132 * perm13 = perm23 := by apply perm3_ext <;> simp
private theorem perm132_mul_perm23 : perm132 * perm23 = perm12 := by apply perm3_ext <;> simp

private theorem mem_aus_triple3_iff {Q : Type*} (q : Quasigroup Q) (σ : Perm3)
    (α β γ : RPerm Q) (i₀ i₁ i₂ : Fin 3) (h0 : σ⁻¹.unop 0 = i₀ := by simp)
    (h1 : σ⁻¹.unop 1 = i₁ := by simp) (h2 : σ⁻¹.unop 2 = i₂ := by simp) :
    (⟨σ, triple3 α β γ⟩ : Isostrophism Q) ∈ autostrophySubgroup q ↔
      ∀ a b : Q, qmul q (α.unop (![a, b, qmul q a b] i₀))
        (β.unop (![a, b, qmul q a b] i₁)) = γ.unop (![a, b, qmul q a b] i₂) := by
  rw [mem_autostrophySubgroup_iff]
  simp only [mulRel_iff, triple3_0, triple3_1, triple3_2, h0, h1, h2]
  refine ⟨fun h a b ↦ h ![a, b, qmul q a b] rfl, fun h x hx ↦ ?_⟩
  have hvec : ![x 0, x 1, qmul q (x 0) (x 1)] = x := funext fun k ↦ by
    rcases fin3_cases k with rfl | rfl | rfl <;> first | rfl | exact hx
  simpa only [hvec] using h (x 0) (x 1)

private def setEquivOfEq {α : Type*} {S₁ S₂ : Set α} (h : S₁ = S₂) : S₁ ≃ S₂ :=
  ⟨fun x ↦ ⟨x.1, h ▸ x.2⟩, fun y ↦ ⟨y.1, h.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private def sigmaANucleusEquivOfEq {Q : Type*} (q : Quasigroup Q) (θ : Isostrophism Q)
    (σ σ' : Perm3) (u v : NucleusKind) (hθ : θ ∈ autostrophySubgroup q)
    (hσ' : θ.perm * σ * θ.perm⁻¹ = σ') (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx := by simp)
    (hv : NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx) = v := by simp) :
    sigmaANucleus q σ u ≃ sigmaANucleus q σ' v :=
  (setEquivOfEq (by rw [(mem_autostrophySubgroup q θ).mp hθ])).trans
    ((sigmaANucleusEquiv q θ σ u hfix).trans (setEquivOfEq (by rw [hσ', hv])))

private def sigmaANucleusCompEquivOfEq {Q : Type*} (q : Quasigroup Q) (θ : Isostrophism Q)
    (σ σ' : Perm3) (u v : NucleusKind) (i j : Fin 3) (hθ : θ ∈ autostrophySubgroup q)
    (hσ' : θ.perm * σ * θ.perm⁻¹ = σ') (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx := by simp)
    (hv : NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx) = v := by simp)
    (hj : θ.perm⁻¹.unop i = j := by simp) :
    sigmaANucleusComp q σ u i ≃ sigmaANucleusComp q σ' v j :=
  (setEquivOfEq (by rw [(mem_autostrophySubgroup q θ).mp hθ])).trans
    ((sigmaANucleusCompEquiv q θ σ u i hfix).trans (setEquivOfEq (by rw [hσ', hv, hj])))

private theorem sigmaANucleus_conj_aux {Q : Type*} (q : Quasigroup Q) (θ : Isostrophism Q)
    (σ σ' : Perm3) (u v : NucleusKind) (hθ : θ ∈ autostrophySubgroup q)
    (hσ' : θ.perm * σ * θ.perm⁻¹ = σ') (hfix : σ⁻¹.unop u.fixedIdx = u.fixedIdx := by simp)
    (hv : NucleusKind.ofFixedIdx (θ.perm⁻¹.unop u.fixedIdx) = v := by simp) :
    sigmaANucleus q σ u = {θ⁻¹} * sigmaANucleus q σ' v * {θ} := by
  have heq := sigmaANucleus_isostrophe_eq_of_fix q θ σ u hfix
  rwa [(mem_autostrophySubgroup q θ).mp hθ, hσ', hv] at heq

private theorem sq_rperm_eq_one_iff {Q : Type*} (f : RPerm Q) :
    f ^ 2 = 1 ↔ ∀ x : Q, f.unop (f.unop x) = x := by
  refine ⟨fun h x ↦ ?_, fun h ↦ MulOpposite.unop_injective <| by ext x; simpa [sq] using h x⟩
  simpa only [sq, rperm_mul_unop_apply, rperm_one_unop_apply] using
    congrArg (fun g : RPerm Q ↦ g.unop x) h

private theorem inv_eq_self_of_sq_eq_one {G : Type*} [Group G] {g : G} (h : g ^ 2 = 1) :
    g⁻¹ = g := inv_eq_of_mul_eq_one_right (by rwa [← sq])

end NormalizerAndTriples

/-! ### Subsection 4.1: $(\alpha, \beta, \gamma)$-Inverse Quasigroups -/

section AlphaBetaGammaInverse

variable {Q : Type*}

/-- `(Q, *)` is $(\alpha, \beta, \gamma)$-inverse: $\alpha(x * y) * \beta x = \gamma y$
(, line 1054). -/
def IsAlphaBetaGammaInverse (q : Quasigroup Q) (α β γ : RPerm Q) : Prop :=
  ∀ x y : Q, qmul q (α.unop (qmul q x y)) (β.unop x) = γ.unop y
theorem isAlphaBetaGammaInverse_def (q : Quasigroup Q) (α β γ : RPerm Q) :
    IsAlphaBetaGammaInverse q α β γ =
      ∀ x y : Q, qmul q (α.unop (qmul q x y)) (β.unop x) = γ.unop y := (rfl)
theorem isAlphaBetaGammaInverse_iff (q : Quasigroup Q) (α β γ : RPerm Q) :
    IsAlphaBetaGammaInverse q α β γ ↔
      ∀ x y : Q, qmul q (α.unop (qmul q x y)) (β.unop x) = γ.unop y := Iff.rfl
theorem isAlphaBetaGammaInverse_iff_mem_aus (q : Quasigroup Q) (α β γ : RPerm Q) :
    IsAlphaBetaGammaInverse q α β γ ↔
      (⟨perm123, triple3 α β γ⟩ : Isostrophism Q) ∈ autostrophySubgroup q := by
  simpa [isAlphaBetaGammaInverse_iff] using (mem_aus_triple3_iff q perm123 α β γ 2 0 1).symm

/-- Conjugation $\prescript{(1\,3)}{}N_l^A = \theta^{-1}\prescript{(2\,3)}{}N_r^A\theta$ (L1060). -/
theorem sigmaANucleus_perm13_left_of_abg {q : Quasigroup Q} {α β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β γ) :
    let θ : Isostrophism Q := ⟨perm123, triple3 α β γ⟩
    sigmaANucleus q perm13 .left = {θ⁻¹} * sigmaANucleus q perm23 .right * {θ} :=
  sigmaANucleus_conj_aux q _ perm13 perm23 .left .right
    ((isAlphaBetaGammaInverse_iff_mem_aus q α β γ).mp h)
    (by simp [perm123_mul_perm13, perm12_mul_perm132])

/-- Conjugation $\prescript{(2\,3)}{}N_r^A = \theta^{-1}\prescript{(1\,2)}{}N_m^A\theta$ (L1060). -/
theorem sigmaANucleus_perm23_right_of_abg {q : Quasigroup Q} {α β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β γ) :
    let θ : Isostrophism Q := ⟨perm123, triple3 α β γ⟩
    sigmaANucleus q perm23 .right = {θ⁻¹} * sigmaANucleus q perm12 .mid * {θ} :=
  sigmaANucleus_conj_aux q _ perm23 perm12 .right .mid
    ((isAlphaBetaGammaInverse_iff_mem_aus q α β γ).mp h)
    (by simp [perm123_mul_perm23, perm13_mul_perm132])

/-- Conjugation $\prescript{(1\,2)}{}N_m^A = \theta^{-1}\prescript{(1\,3)}{}N_l^A\theta$ (L1060). -/
theorem sigmaANucleus_perm12_mid_of_abg {q : Quasigroup Q} {α β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β γ) :
    let θ : Isostrophism Q := ⟨perm123, triple3 α β γ⟩
    sigmaANucleus q perm12 .mid = {θ⁻¹} * sigmaANucleus q perm13 .left * {θ} :=
  sigmaANucleus_conj_aux q _ perm12 perm13 .mid .left
    ((isAlphaBetaGammaInverse_iff_mem_aus q α β γ).mp h)
    (by simp [perm123_mul_perm12, perm23_mul_perm132])

/-- Bijection $\prescript{(1\,3)}{}N_l^A \simeq \prescript{(2\,3)}{}N_r^A$ (line 1061). -/
def sigmaANucleusLeftRightEquivOfABG {q : Quasigroup Q} {α β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β γ) :
    sigmaANucleus q perm13 .left ≃ sigmaANucleus q perm23 .right :=
  sigmaANucleusEquivOfEq q ⟨perm123, triple3 α β γ⟩ perm13 perm23 .left .right
    ((isAlphaBetaGammaInverse_iff_mem_aus q α β γ).mp h)
    (by simp [perm123_mul_perm13, perm12_mul_perm132])
/-- Bijection $\prescript{(2\,3)}{}N_r^A \simeq \prescript{(1\,2)}{}N_m^A$ (line 1061). -/
def sigmaANucleusRightMidEquivOfABG {q : Quasigroup Q} {α β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β γ) :
    sigmaANucleus q perm23 .right ≃ sigmaANucleus q perm12 .mid :=
  sigmaANucleusEquivOfEq q ⟨perm123, triple3 α β γ⟩ perm23 perm12 .right .mid
    ((isAlphaBetaGammaInverse_iff_mem_aus q α β γ).mp h)
    (by simp [perm123_mul_perm23, perm13_mul_perm132])
/-- Bijection $\prescript{(1\,2)}{}N_m^A \simeq \prescript{(1\,3)}{}N_l^A$ (line 1061). -/
def sigmaANucleusMidLeftEquivOfABG {q : Quasigroup Q} {α β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β γ) :
    sigmaANucleus q perm12 .mid ≃ sigmaANucleus q perm13 .left :=
  sigmaANucleusEquivOfEq q ⟨perm123, triple3 α β γ⟩ perm12 perm13 .mid .left
    ((isAlphaBetaGammaInverse_iff_mem_aus q α β γ).mp h)
    (by simp [perm123_mul_perm12, perm23_mul_perm132])
theorem sigmaANucleus_equiv_of_abg {q : Quasigroup Q} {α β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β γ) :
    Nonempty (sigmaANucleus q perm13 .left ≃ sigmaANucleus q perm23 .right) ∧
    Nonempty (sigmaANucleus q perm23 .right ≃ sigmaANucleus q perm12 .mid) ∧
    Nonempty (sigmaANucleus q perm12 .mid ≃ sigmaANucleus q perm13 .left) :=
  ⟨⟨sigmaANucleusLeftRightEquivOfABG h⟩, ⟨sigmaANucleusRightMidEquivOfABG h⟩,
    ⟨sigmaANucleusMidLeftEquivOfABG h⟩⟩

/-- Cube formula `((1 2 3), (α, β, γ))^3 = (1, (βγα, γαβ, αβγ))` (line 1064). -/
theorem isostrophism_perm123_cube (α β γ : RPerm Q) :
    (⟨perm123, triple3 α β γ⟩ : Isostrophism Q) ^ 3 =
      ⟨1, triple3 (β * γ * α) (γ * α * β) (α * β * γ)⟩ := by
  rw [pow_succ, sq]
  ext i <;> [simp only [Isostrophism.mul_perm, perm123_mul_perm123, perm132_mul_perm123];
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [mul_assoc]]

/-- Normalizer inclusion for $(\beta\gamma\alpha, \gamma\alpha\beta, \alpha\beta\gamma)$ (L1065). -/
theorem abg_cube_mem_normalizer {q : Quasigroup Q} {α β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β γ) :
    (⟨1, triple3 (β * γ * α) (γ * α * β) (α * β * γ)⟩ : Isostrophism Q) ∈
      Subgroup.normalizer (sigmaANucleus q perm13 .left) ⊓
        Subgroup.normalizer (sigmaANucleus q perm23 .right) ⊓
        Subgroup.normalizer (sigmaANucleus q perm12 .mid) := by
  have h1 := sigmaANucleus_perm13_left_of_abg h
  have h2 := sigmaANucleus_perm23_right_of_abg h
  have h3 := sigmaANucleus_perm12_mid_of_abg h
  rw [← isostrophism_perm123_cube]
  exact ⟨⟨normalizer_of_conj_cycle3 h1 h2 h3, normalizer_of_conj_cycle3 h2 h3 h1⟩,
    normalizer_of_conj_cycle3 h3 h1 h2⟩

/-- All 6 component-set identities in an $(\alpha, \beta, \gamma)$-inverse quasigroup (L1099). -/
theorem abg_comp_eqs {q : Quasigroup Q} {α β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β γ) :
    sigmaANucleusComp q perm13 .left 0 = {γ⁻¹} * sigmaANucleusComp q perm23 .right 2 * {α} ∧
    sigmaANucleusComp q perm13 .left 2 = {α⁻¹} * sigmaANucleusComp q perm23 .right 1 * {γ} ∧
    sigmaANucleusComp q perm23 .right 1 = {γ⁻¹} * sigmaANucleusComp q perm12 .mid 0 * {β} ∧
    sigmaANucleusComp q perm23 .right 2 = {β⁻¹} * sigmaANucleusComp q perm12 .mid 1 * {γ} ∧
    sigmaANucleusComp q perm12 .mid 0 = {β⁻¹} * sigmaANucleusComp q perm13 .left 2 * {α} ∧
    sigmaANucleusComp q perm12 .mid 1 = {α⁻¹} * sigmaANucleusComp q perm13 .left 0 * {β} := by
  have hm := (isAlphaBetaGammaInverse_iff_mem_aus q α β γ).mp h
  exact ⟨table5_comp_of_aus hm (table5_row_13_l_0 q α β γ).2.2.2.2.1,
    table5_comp_of_aus hm (table5_row_13_l_2 q α β γ).2.2.2.2.1,
    table5_comp_of_aus hm (table5_row_23_r_1 q α β γ).2.2.2.2.1,
    table5_comp_of_aus hm (table5_row_23_r_2 q α β γ).2.2.2.2.1,
    table5_comp_of_aus hm (table5_row_12_m_0 q α β γ).2.2.2.2.1,
    table5_comp_of_aus hm (table5_row_12_m_1 q α β γ).2.2.2.2.1⟩

/-- In a $(1, \beta, \gamma)$-inverse quasigroup, $\beta\gamma$ normalizes left components. -/
theorem abg_one_left_mem_normalizer {q : Quasigroup Q} {β γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q 1 β γ) :
    β * γ ∈ Subgroup.normalizer (sigmaANucleusComp q perm13 .left 0) ⊓
      Subgroup.normalizer (sigmaANucleusComp q perm13 .left 2) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abg_comp_eqs h
  exact ⟨normalizer_of_conj_chain3 c1 c4 c6, normalizer_of_conj_chain3 c2 c3 c5⟩

/-- In an $(\alpha, 1, \gamma)$-inverse quasigroup, $\gamma\alpha$ normalizes middle components. -/
theorem abg_one_mid_mem_normalizer {q : Quasigroup Q} {α γ : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α 1 γ) :
    γ * α ∈ Subgroup.normalizer (sigmaANucleusComp q perm12 .mid 0) ⊓
      Subgroup.normalizer (sigmaANucleusComp q perm12 .mid 1) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abg_comp_eqs h
  exact ⟨normalizer_of_conj_chain3 c5 c2 c3, normalizer_of_conj_chain3 c6 c1 c4⟩

/-- In an $(\alpha, \beta, 1)$-inverse quasigroup, $\alpha\beta$ normalizes right components. -/
theorem abg_one_right_mem_normalizer {q : Quasigroup Q} {α β : RPerm Q}
    (h : IsAlphaBetaGammaInverse q α β 1) :
    α * β ∈ Subgroup.normalizer (sigmaANucleusComp q perm23 .right 1) ⊓
      Subgroup.normalizer (sigmaANucleusComp q perm23 .right 2) := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := abg_comp_eqs h
  exact ⟨normalizer_of_conj_chain3 c3 c5 c2, normalizer_of_conj_chain3 c4 c6 c1⟩

/-- `(Q, *)` has WIP wrt `J` when $x * J(y * x) = J y$ (, line 1069). -/
def IsWIP (q : Quasigroup Q) (J : RPerm Q) : Prop :=
  ∀ x y : Q, qmul q x (J.unop (qmul q y x)) = J.unop y
theorem isWIP_def (q : Quasigroup Q) (J : RPerm Q) :
    IsWIP q J = ∀ x y : Q, qmul q x (J.unop (qmul q y x)) = J.unop y := (rfl)
theorem isWIP_iff (q : Quasigroup Q) (J : RPerm Q) :
    IsWIP q J ↔ ∀ x y : Q, qmul q x (J.unop (qmul q y x)) = J.unop y := Iff.rfl
theorem isWIP_iff_mem_aus (q : Quasigroup Q) (J : RPerm Q) :
    IsWIP q J ↔ (⟨perm132, triple3 1 J J⟩ : Isostrophism Q) ∈ autostrophySubgroup q := by
  rw [isWIP_iff, mem_aus_triple3_iff q perm132 1 J J 1 2 0]
  exact ⟨fun h a b ↦ by simpa using h b a, fun h x y ↦ by simpa using h y x⟩

/-- Sharp repair of L1072: WIP wrt `J` iff $(J^{-1}, \varepsilon, J^{-1})$-inverse. -/
theorem isWIP_iff_alphaBetaGammaInverse (q : Quasigroup Q) (J : RPerm Q) :
    IsWIP q J ↔ IsAlphaBetaGammaInverse q J⁻¹ 1 J⁻¹ := by
  have hinv : (⟨perm132, triple3 1 J J⟩ : Isostrophism Q)⁻¹ = ⟨perm123, triple3 J⁻¹ 1 J⁻¹⟩ := by
    ext i <;> [simp; (rcases fin3_cases i with rfl | rfl | rfl <;> simp)]
  rw [isWIP_iff_mem_aus, isAlphaBetaGammaInverse_iff_mem_aus, ← hinv, Subgroup.inv_mem_iff]

/-- In a WIP-quasigroup wrt `J`, `(1, (J^2, J^2, J^2))` normalizes all 3 nuclei (line 1073). -/
theorem wip_sq_mem_normalizer {q : Quasigroup Q} {J : RPerm Q} (h : IsWIP q J) :
    (⟨1, triple3 (J ^ 2) (J ^ 2) (J ^ 2)⟩ : Isostrophism Q) ∈
      Subgroup.normalizer (sigmaANucleus q perm13 .left) ⊓
        Subgroup.normalizer (sigmaANucleus q perm23 .right) ⊓
        Subgroup.normalizer (sigmaANucleus q perm12 .mid) := by
  have hc := abg_cube_mem_normalizer ((isWIP_iff_alphaBetaGammaInverse q J).mp h)
  have hinv : (⟨1, triple3 (J ^ 2) (J ^ 2) (J ^ 2)⟩ : Isostrophism Q)⁻¹ =
      ⟨1, triple3 (1 * J⁻¹ * J⁻¹) (J⁻¹ * J⁻¹ * 1) (J⁻¹ * 1 * J⁻¹)⟩ := by
    ext i <;> [simp; (rcases fin3_cases i with rfl | rfl | rfl <;> simp [sq, mul_inv_rev])]
  rwa [← hinv, Subgroup.inv_mem_iff] at hc

/-- In a WIP-quasigroup wrt `J`, `J^2` normalizes both middle `(1 2)`-components (line 1106). -/
theorem wip_sq_mem_normalizer_mid_comp {q : Quasigroup Q} {J : RPerm Q} (h : IsWIP q J) :
    J ^ 2 ∈ Subgroup.normalizer (sigmaANucleusComp q perm12 .mid 0) ⊓
      Subgroup.normalizer (sigmaANucleusComp q perm12 .mid 1) := by
  have hn := abg_one_mid_mem_normalizer ((isWIP_iff_alphaBetaGammaInverse q J).mp h)
  have hinv : (J ^ 2)⁻¹ = J⁻¹ * J⁻¹ := by rw [sq, mul_inv_rev]
  rwa [← hinv, Subgroup.inv_mem_iff] at hn

/-- `(Q, *)` has CI wrt `J` when $(x * y) * J x = y$ (, line 1077). -/
def IsCI (q : Quasigroup Q) (J : RPerm Q) : Prop :=
  ∀ x y : Q, qmul q (qmul q x y) (J.unop x) = y
theorem isCI_def (q : Quasigroup Q) (J : RPerm Q) :
    IsCI q J = ∀ x y : Q, qmul q (qmul q x y) (J.unop x) = y := (rfl)
theorem isCI_iff (q : Quasigroup Q) (J : RPerm Q) :
    IsCI q J ↔ ∀ x y : Q, qmul q (qmul q x y) (J.unop x) = y := Iff.rfl
theorem isCI_iff_alphaBetaGammaInverse (q : Quasigroup Q) (J : RPerm Q) :
    IsCI q J ↔ IsAlphaBetaGammaInverse q 1 J 1 := by
  simp only [isCI_iff, isAlphaBetaGammaInverse_iff, rperm_one_unop_apply]
theorem isCI_iff_mem_aus (q : Quasigroup Q) (J : RPerm Q) :
    IsCI q J ↔ (⟨perm123, triple3 1 J 1⟩ : Isostrophism Q) ∈ autostrophySubgroup q :=
  (isCI_iff_alphaBetaGammaInverse q J).trans (isAlphaBetaGammaInverse_iff_mem_aus q 1 J 1)

/-- In a CI-quasigroup wrt `J`, `(1, (J, J, J))` normalizes all 3 nuclei (line 1081). -/
theorem ci_mem_normalizer {q : Quasigroup Q} {J : RPerm Q} (h : IsCI q J) :
    (⟨1, triple3 J J J⟩ : Isostrophism Q) ∈
      Subgroup.normalizer (sigmaANucleus q perm13 .left) ⊓
        Subgroup.normalizer (sigmaANucleus q perm23 .right) ⊓
        Subgroup.normalizer (sigmaANucleus q perm12 .mid) := by
  simpa only [one_mul, mul_one] using
    abg_cube_mem_normalizer ((isCI_iff_alphaBetaGammaInverse q J).mp h)

/-- In a CI-quasigroup wrt `J`, `J` normalizes both left `(1 3)`-components (line 1106). -/
theorem ci_mem_normalizer_left_comp {q : Quasigroup Q} {J : RPerm Q} (h : IsCI q J) :
    J ∈ Subgroup.normalizer (sigmaANucleusComp q perm13 .left 0) ⊓
      Subgroup.normalizer (sigmaANucleusComp q perm13 .left 2) := by
  simpa only [mul_one] using abg_one_left_mem_normalizer ((isCI_iff_alphaBetaGammaInverse q J).mp h)

/-- In a CI-quasigroup wrt `J`, `J` normalizes both right `(2 3)`-components (line 1106). -/
theorem ci_mem_normalizer_right_comp {q : Quasigroup Q} {J : RPerm Q} (h : IsCI q J) :
    J ∈ Subgroup.normalizer (sigmaANucleusComp q perm23 .right 1) ⊓
      Subgroup.normalizer (sigmaANucleusComp q perm23 .right 2) := by
  simpa only [one_mul] using
    abg_one_right_mem_normalizer ((isCI_iff_alphaBetaGammaInverse q J).mp h)

/-- `(Q, *)` is $(r, s, t)$-inverse wrt `J` when $J^r(x * y) * J^s x = J^t y$
(, line 1085). -/
def IsRSTInverse (q : Quasigroup Q) (J : RPerm Q) (r s t : ℤ) : Prop :=
  ∀ x y : Q, qmul q ((J ^ r).unop (qmul q x y)) ((J ^ s).unop x) = (J ^ t).unop y
theorem isRSTInverse_def (q : Quasigroup Q) (J : RPerm Q) (r s t : ℤ) :
    IsRSTInverse q J r s t =
      ∀ x y : Q, qmul q ((J ^ r).unop (qmul q x y)) ((J ^ s).unop x) = (J ^ t).unop y := (rfl)
theorem isRSTInverse_iff (q : Quasigroup Q) (J : RPerm Q) (r s t : ℤ) :
    IsRSTInverse q J r s t ↔
      ∀ x y : Q, qmul q ((J ^ r).unop (qmul q x y)) ((J ^ s).unop x) = (J ^ t).unop y := Iff.rfl
theorem isRSTInverse_iff_alphaBetaGammaInverse (q : Quasigroup Q) (J : RPerm Q) (r s t : ℤ) :
    IsRSTInverse q J r s t ↔ IsAlphaBetaGammaInverse q (J ^ r) (J ^ s) (J ^ t) := Iff.rfl
theorem isRSTInverse_iff_mem_aus (q : Quasigroup Q) (J : RPerm Q) (r s t : ℤ) :
    IsRSTInverse q J r s t ↔
      (⟨perm123, triple3 (J ^ r) (J ^ s) (J ^ t)⟩ : Isostrophism Q) ∈ autostrophySubgroup q :=
  isAlphaBetaGammaInverse_iff_mem_aus q (J ^ r) (J ^ s) (J ^ t)

/-- In an $(r, s, t)$-inverse quasigroup, `J^(r+s+t)` normalizes all 3 nuclei (line 1088). -/
theorem rstInverse_pow_mem_normalizer {q : Quasigroup Q} {J : RPerm Q} {r s t : ℤ}
    (h : IsRSTInverse q J r s t) :
    (⟨1, triple3 (J ^ (r + s + t)) (J ^ (r + s + t)) (J ^ (r + s + t))⟩ : Isostrophism Q) ∈
      Subgroup.normalizer (sigmaANucleus q perm13 .left) ⊓
        Subgroup.normalizer (sigmaANucleus q perm23 .right) ⊓
        Subgroup.normalizer (sigmaANucleus q perm12 .mid) := by
  have hc := abg_cube_mem_normalizer ((isRSTInverse_iff_alphaBetaGammaInverse q J r s t).mp h)
  have hp (a b c : ℤ) (e : a + b + c = r + s + t) :
      J ^ a * J ^ b * J ^ c = J ^ (r + s + t) := by rw [← zpow_add, ← zpow_add, e]
  rwa [hp s t r (by omega), hp t r s (by omega), hp r s t rfl] at hc

/-- `(Q, *)` is $m$-inverse wrt `J` when $J^m(x * y) * J^{m+1} x = J^m y$
(, line 1093). -/
def IsMInverse (q : Quasigroup Q) (J : RPerm Q) (m : ℤ) : Prop :=
  ∀ x y : Q, qmul q ((J ^ m).unop (qmul q x y)) ((J ^ (m + 1)).unop x) = (J ^ m).unop y
theorem isMInverse_def (q : Quasigroup Q) (J : RPerm Q) (m : ℤ) :
    IsMInverse q J m = ∀ x y : Q,
      qmul q ((J ^ m).unop (qmul q x y)) ((J ^ (m + 1)).unop x) = (J ^ m).unop y := (rfl)
theorem isMInverse_iff (q : Quasigroup Q) (J : RPerm Q) (m : ℤ) :
    IsMInverse q J m ↔ ∀ x y : Q,
      qmul q ((J ^ m).unop (qmul q x y)) ((J ^ (m + 1)).unop x) = (J ^ m).unop y := Iff.rfl
theorem isMInverse_iff_rstInverse (q : Quasigroup Q) (J : RPerm Q) (m : ℤ) :
    IsMInverse q J m ↔ IsRSTInverse q J m (m + 1) m := Iff.rfl
theorem isMInverse_iff_alphaBetaGammaInverse (q : Quasigroup Q) (J : RPerm Q) (m : ℤ) :
    IsMInverse q J m ↔ IsAlphaBetaGammaInverse q (J ^ m) (J ^ (m + 1)) (J ^ m) := Iff.rfl
theorem isMInverse_iff_mem_aus (q : Quasigroup Q) (J : RPerm Q) (m : ℤ) :
    IsMInverse q J m ↔
      (⟨perm123, triple3 (J ^ m) (J ^ (m + 1)) (J ^ m)⟩ : Isostrophism Q) ∈
        autostrophySubgroup q :=
  isAlphaBetaGammaInverse_iff_mem_aus q (J ^ m) (J ^ (m + 1)) (J ^ m)

/-- In an $m$-inverse quasigroup, `J^(3*m+1)` normalizes all 3 nuclei (line 1096). -/
theorem mInverse_pow_mem_normalizer {q : Quasigroup Q} {J : RPerm Q} {m : ℤ}
    (h : IsMInverse q J m) :
    (⟨1, triple3 (J ^ (3 * m + 1)) (J ^ (3 * m + 1)) (J ^ (3 * m + 1))⟩ : Isostrophism Q) ∈
      Subgroup.normalizer (sigmaANucleus q perm13 .left) ⊓
        Subgroup.normalizer (sigmaANucleus q perm23 .right) ⊓
        Subgroup.normalizer (sigmaANucleus q perm12 .mid) := by
  have hrst := rstInverse_pow_mem_normalizer ((isMInverse_iff_rstInverse q J m).mp h)
  have hexp : m + (m + 1) + m = 3 * m + 1 := by omega
  rwa [hexp] at hrst

end AlphaBetaGammaInverse

/-! ### Subsection 4.2: $\lambda$, $\rho$, and $\mu$-Inverse Quasigroups -/

section LambdaRhoMuInverse

variable {Q : Type*}

/-! #### $\lambda$-Inverse and Left-Inverse-Property (LIP) Quasigroups -/

/-- `(Q, *)` is $\lambda$-inverse when $\lambda_1 x * \lambda_2 (x * y) = \lambda_3 y$
(, line 1114). -/
def IsLambdaInverse (q : Quasigroup Q) (lam₁ lam₂ lam₃ : RPerm Q) : Prop :=
  ∀ x y : Q, qmul q (lam₁.unop x) (lam₂.unop (qmul q x y)) = lam₃.unop y
theorem isLambdaInverse_def (q : Quasigroup Q) (lam₁ lam₂ lam₃ : RPerm Q) :
    IsLambdaInverse q lam₁ lam₂ lam₃ =
      ∀ x y : Q, qmul q (lam₁.unop x) (lam₂.unop (qmul q x y)) = lam₃.unop y := (rfl)
theorem isLambdaInverse_iff (q : Quasigroup Q) (lam₁ lam₂ lam₃ : RPerm Q) :
    IsLambdaInverse q lam₁ lam₂ lam₃ ↔
      ∀ x y : Q, qmul q (lam₁.unop x) (lam₂.unop (qmul q x y)) = lam₃.unop y := Iff.rfl
theorem isLambdaInverse_iff_mem_aus (q : Quasigroup Q) (lam₁ lam₂ lam₃ : RPerm Q) :
    IsLambdaInverse q lam₁ lam₂ lam₃ ↔
      (⟨perm23, triple3 lam₁ lam₂ lam₃⟩ : Isostrophism Q) ∈ autostrophySubgroup q := by
  simpa [isLambdaInverse_iff] using (mem_aus_triple3_iff q perm23 lam₁ lam₂ lam₃ 0 2 1).symm

/-- $\sigma$-A-nucleus conjugations in a $\lambda$-inverse quasigroup (line 1118). -/
theorem lambda_conj {q : Quasigroup Q} {lam₁ lam₂ lam₃ : RPerm Q}
    (h : IsLambdaInverse q lam₁ lam₂ lam₃) :
    let θ : Isostrophism Q := ⟨perm23, triple3 lam₁ lam₂ lam₃⟩
    sigmaANucleus q perm13 .left = {θ⁻¹} * sigmaANucleus q perm12 .mid * {θ} ∧
    sigmaANucleus q perm23 .right = {θ⁻¹} * sigmaANucleus q perm23 .right * {θ} ∧
    sigmaANucleus q perm12 .mid = {θ⁻¹} * sigmaANucleus q perm13 .left * {θ} := by
  have hm := (isLambdaInverse_iff_mem_aus q lam₁ lam₂ lam₃).mp h
  exact ⟨sigmaANucleus_conj_aux q _ perm13 perm12 .left .mid hm
      (by simp [perm23_mul_perm13, perm132_mul_perm23]),
    sigmaANucleus_conj_aux q _ perm23 perm23 .right .right hm (by simp [perm23_mul_self]),
    sigmaANucleus_conj_aux q _ perm12 perm13 .mid .left hm
      (by simp [perm23_mul_perm12, perm123_mul_perm23])⟩

/-- Bijection $\prescript{(1\,3)}{}N_l^A \simeq \prescript{(1\,2)}{}N_m^A$ (line 1119). -/
def sigmaANucleusLeftMidEquivOfLambda {q : Quasigroup Q} {lam₁ lam₂ lam₃ : RPerm Q}
    (h : IsLambdaInverse q lam₁ lam₂ lam₃) :
    sigmaANucleus q perm13 .left ≃ sigmaANucleus q perm12 .mid :=
  sigmaANucleusEquivOfEq q ⟨perm23, triple3 lam₁ lam₂ lam₃⟩ perm13 perm12 .left .mid
    ((isLambdaInverse_iff_mem_aus q lam₁ lam₂ lam₃).mp h)
    (by simp [perm23_mul_perm13, perm132_mul_perm23])
theorem sigmaANucleus_equiv_of_lambda {q : Quasigroup Q} {lam₁ lam₂ lam₃ : RPerm Q}
    (h : IsLambdaInverse q lam₁ lam₂ lam₃) :
    Nonempty (sigmaANucleus q perm13 .left ≃ sigmaANucleus q perm12 .mid) :=
  ⟨sigmaANucleusLeftMidEquivOfLambda h⟩

/-- Normalizer inclusions for $\theta$ and $\theta^2$ in a $\lambda$-inverse quasigroup (L1122). -/
theorem lambda_mem_normalizer {q : Quasigroup Q} {lam₁ lam₂ lam₃ : RPerm Q}
    (h : IsLambdaInverse q lam₁ lam₂ lam₃) :
    let θ : Isostrophism Q := ⟨perm23, triple3 lam₁ lam₂ lam₃⟩
    θ ∈ Subgroup.normalizer (sigmaANucleus q perm23 .right) ∧
    θ ^ 2 ∈ Subgroup.normalizer (sigmaANucleus q perm13 .left) ⊓
      Subgroup.normalizer (sigmaANucleus q perm12 .mid) := by
  obtain ⟨h1, h2, h3⟩ := lambda_conj h
  exact ⟨(mem_normalizer_iff_conj_eq _ _).mpr h2.symm,
    ⟨normalizer_of_conj_cycle2 h1 h3, normalizer_of_conj_cycle2 h3 h1⟩⟩

/-- All 6 component-set identities in a $\lambda$-inverse quasigroup (line 1124). -/
theorem lambda_comp_eqs {q : Quasigroup Q} {lam₁ lam₂ lam₃ : RPerm Q}
    (h : IsLambdaInverse q lam₁ lam₂ lam₃) :
    sigmaANucleusComp q perm13 .left 0 = {lam₃⁻¹} * sigmaANucleusComp q perm12 .mid 0 * {lam₁} ∧
    sigmaANucleusComp q perm13 .left 2 = {lam₁⁻¹} * sigmaANucleusComp q perm12 .mid 1 * {lam₃} ∧
    sigmaANucleusComp q perm23 .right 1 = {lam₃⁻¹} * sigmaANucleusComp q perm23 .right 2 * {lam₂} ∧
    sigmaANucleusComp q perm23 .right 2 = {lam₂⁻¹} * sigmaANucleusComp q perm23 .right 1 * {lam₃} ∧
    sigmaANucleusComp q perm12 .mid 0 = {lam₂⁻¹} * sigmaANucleusComp q perm13 .left 0 * {lam₁} ∧
    sigmaANucleusComp q perm12 .mid 1 = {lam₁⁻¹} * sigmaANucleusComp q perm13 .left 2 * {lam₂} := by
  have hm := (isLambdaInverse_iff_mem_aus q lam₁ lam₂ lam₃).mp h
  exact ⟨table5_comp_of_aus hm (table5_row_13_l_0 q lam₁ lam₂ lam₃).2.2.2.1,
    table5_comp_of_aus hm (table5_row_13_l_2 q lam₁ lam₂ lam₃).2.2.2.1,
    table5_comp_of_aus hm (table5_row_23_r_1 q lam₁ lam₂ lam₃).2.2.2.1,
    table5_comp_of_aus hm (table5_row_23_r_2 q lam₁ lam₂ lam₃).2.2.2.1,
    table5_comp_of_aus hm (table5_row_12_m_0 q lam₁ lam₂ lam₃).2.2.2.1,
    table5_comp_of_aus hm (table5_row_12_m_1 q lam₁ lam₂ lam₃).2.2.2.1⟩

/-- `(Q, *)` has LIP wrt `lam` when $\lambda x * (x * y) = y$ (, line 1128). -/
def IsLIP (q : Quasigroup Q) (lam : RPerm Q) : Prop :=
  ∀ x y : Q, qmul q (lam.unop x) (qmul q x y) = y
theorem isLIP_def (q : Quasigroup Q) (lam : RPerm Q) :
    IsLIP q lam = ∀ x y : Q, qmul q (lam.unop x) (qmul q x y) = y := (rfl)
theorem isLIP_iff (q : Quasigroup Q) (lam : RPerm Q) :
    IsLIP q lam ↔ ∀ x y : Q, qmul q (lam.unop x) (qmul q x y) = y := Iff.rfl
theorem isLIP_iff_lambdaInverse (q : Quasigroup Q) (lam : RPerm Q) :
    IsLIP q lam ↔ IsLambdaInverse q lam 1 1 := by
  simp only [isLIP_iff, isLambdaInverse_iff, rperm_one_unop_apply]
theorem isLIP_iff_mem_aus (q : Quasigroup Q) (lam : RPerm Q) :
    IsLIP q lam ↔ (⟨perm23, triple3 lam 1 1⟩ : Isostrophism Q) ∈ autostrophySubgroup q :=
  (isLIP_iff_lambdaInverse q lam).trans (isLambdaInverse_iff_mem_aus q lam 1 1)

/-- In an LIP-quasigroup with respect to `lam`, $\lambda^2 = \varepsilon$ (line 1131). -/
theorem sq_eq_one_of_isLIP {q : Quasigroup Q} {lam : RPerm Q} (h : IsLIP q lam) : lam ^ 2 = 1 :=
  (sq_rperm_eq_one_iff lam).mpr fun x ↦
    qmul_right_cancel q (by have h1 := h (lam.unop x) (qmul q x x); rwa [h x x] at h1)

/-- Component identities in an LIP-quasigroup (line 1131). -/
theorem lip_comp_eqs {q : Quasigroup Q} {lam : RPerm Q} (h : IsLIP q lam) :
    sigmaANucleusComp q perm13 .left 0 = sigmaANucleusComp q perm12 .mid 0 * {lam} ∧
    sigmaANucleusComp q perm13 .left 2 = {lam} * sigmaANucleusComp q perm12 .mid 1 ∧
    sigmaANucleusComp q perm23 .right 1 = sigmaANucleusComp q perm23 .right 2 := by
  obtain ⟨c1, c2, c3, _⟩ := lambda_comp_eqs ((isLIP_iff_lambdaInverse q lam).mp h)
  simp only [inv_one, singleton_one_mul_set, set_mul_singleton_one,
    inv_eq_self_of_sq_eq_one (sq_eq_one_of_isLIP h)] at c1 c2 c3
  exact ⟨c1, c2, c3⟩

/-! #### $\rho$-Inverse and Right-Inverse-Property (RIP) Quasigroups -/

/-- `(Q, *)` is $\rho$-inverse when $\rho_1(x * y) * \rho_2 y = \rho_3 x$
(, line 1136). -/
def IsRhoInverse (q : Quasigroup Q) (ρ₁ ρ₂ ρ₃ : RPerm Q) : Prop :=
  ∀ x y : Q, qmul q (ρ₁.unop (qmul q x y)) (ρ₂.unop y) = ρ₃.unop x
theorem isRhoInverse_def (q : Quasigroup Q) (ρ₁ ρ₂ ρ₃ : RPerm Q) :
    IsRhoInverse q ρ₁ ρ₂ ρ₃ =
      ∀ x y : Q, qmul q (ρ₁.unop (qmul q x y)) (ρ₂.unop y) = ρ₃.unop x := (rfl)
theorem isRhoInverse_iff (q : Quasigroup Q) (ρ₁ ρ₂ ρ₃ : RPerm Q) :
    IsRhoInverse q ρ₁ ρ₂ ρ₃ ↔
      ∀ x y : Q, qmul q (ρ₁.unop (qmul q x y)) (ρ₂.unop y) = ρ₃.unop x := Iff.rfl
theorem isRhoInverse_iff_mem_aus (q : Quasigroup Q) (ρ₁ ρ₂ ρ₃ : RPerm Q) :
    IsRhoInverse q ρ₁ ρ₂ ρ₃ ↔
      (⟨perm13, triple3 ρ₁ ρ₂ ρ₃⟩ : Isostrophism Q) ∈ autostrophySubgroup q := by
  simpa [isRhoInverse_iff] using (mem_aus_triple3_iff q perm13 ρ₁ ρ₂ ρ₃ 2 1 0).symm

/-- $\sigma$-A-nucleus conjugations in a $\rho$-inverse quasigroup (line 1140). -/
theorem rho_conj {q : Quasigroup Q} {ρ₁ ρ₂ ρ₃ : RPerm Q} (h : IsRhoInverse q ρ₁ ρ₂ ρ₃) :
    let θ : Isostrophism Q := ⟨perm13, triple3 ρ₁ ρ₂ ρ₃⟩
    sigmaANucleus q perm13 .left = {θ⁻¹} * sigmaANucleus q perm13 .left * {θ} ∧
    sigmaANucleus q perm23 .right = {θ⁻¹} * sigmaANucleus q perm12 .mid * {θ} ∧
    sigmaANucleus q perm12 .mid = {θ⁻¹} * sigmaANucleus q perm23 .right * {θ} := by
  have hm := (isRhoInverse_iff_mem_aus q ρ₁ ρ₂ ρ₃).mp h
  exact ⟨sigmaANucleus_conj_aux q _ perm13 perm13 .left .left hm (by simp [perm13_mul_self]),
    sigmaANucleus_conj_aux q _ perm23 perm12 .right .mid hm
      (by simp [perm13_mul_perm23, perm123_mul_perm13]),
    sigmaANucleus_conj_aux q _ perm12 perm23 .mid .right hm
      (by simp [perm13_mul_perm12, perm132_mul_perm13])⟩

/-- Bijection $\prescript{(2\,3)}{}N_r^A \simeq \prescript{(1\,2)}{}N_m^A$ (line 1141). -/
def sigmaANucleusRightMidEquivOfRho {q : Quasigroup Q} {ρ₁ ρ₂ ρ₃ : RPerm Q}
    (h : IsRhoInverse q ρ₁ ρ₂ ρ₃) :
    sigmaANucleus q perm23 .right ≃ sigmaANucleus q perm12 .mid :=
  sigmaANucleusEquivOfEq q ⟨perm13, triple3 ρ₁ ρ₂ ρ₃⟩ perm23 perm12 .right .mid
    ((isRhoInverse_iff_mem_aus q ρ₁ ρ₂ ρ₃).mp h)
    (by simp [perm13_mul_perm23, perm123_mul_perm13])
theorem sigmaANucleus_equiv_of_rho {q : Quasigroup Q} {ρ₁ ρ₂ ρ₃ : RPerm Q}
    (h : IsRhoInverse q ρ₁ ρ₂ ρ₃) :
    Nonempty (sigmaANucleus q perm23 .right ≃ sigmaANucleus q perm12 .mid) :=
  ⟨sigmaANucleusRightMidEquivOfRho h⟩

/-- Normalizer inclusions for $\theta$ and $\theta^2$ in a $\rho$-inverse quasigroup (L1142). -/
theorem rho_mem_normalizer {q : Quasigroup Q} {ρ₁ ρ₂ ρ₃ : RPerm Q}
    (h : IsRhoInverse q ρ₁ ρ₂ ρ₃) :
    let θ : Isostrophism Q := ⟨perm13, triple3 ρ₁ ρ₂ ρ₃⟩
    θ ∈ Subgroup.normalizer (sigmaANucleus q perm13 .left) ∧
    θ ^ 2 ∈ Subgroup.normalizer (sigmaANucleus q perm23 .right) ⊓
      Subgroup.normalizer (sigmaANucleus q perm12 .mid) := by
  obtain ⟨h1, h2, h3⟩ := rho_conj h
  exact ⟨(mem_normalizer_iff_conj_eq _ _).mpr h1.symm,
    ⟨normalizer_of_conj_cycle2 h2 h3, normalizer_of_conj_cycle2 h3 h2⟩⟩

/-- All 6 component-set identities in a $\rho$-inverse quasigroup (line 1144). -/
theorem rho_comp_eqs {q : Quasigroup Q} {ρ₁ ρ₂ ρ₃ : RPerm Q} (h : IsRhoInverse q ρ₁ ρ₂ ρ₃) :
    sigmaANucleusComp q perm13 .left 0 = {ρ₃⁻¹} * sigmaANucleusComp q perm13 .left 2 * {ρ₁} ∧
    sigmaANucleusComp q perm13 .left 2 = {ρ₁⁻¹} * sigmaANucleusComp q perm13 .left 0 * {ρ₃} ∧
    sigmaANucleusComp q perm23 .right 1 = {ρ₃⁻¹} * sigmaANucleusComp q perm12 .mid 1 * {ρ₂} ∧
    sigmaANucleusComp q perm23 .right 2 = {ρ₂⁻¹} * sigmaANucleusComp q perm12 .mid 0 * {ρ₃} ∧
    sigmaANucleusComp q perm12 .mid 0 = {ρ₂⁻¹} * sigmaANucleusComp q perm23 .right 2 * {ρ₁} ∧
    sigmaANucleusComp q perm12 .mid 1 = {ρ₁⁻¹} * sigmaANucleusComp q perm23 .right 1 * {ρ₂} := by
  have hm := (isRhoInverse_iff_mem_aus q ρ₁ ρ₂ ρ₃).mp h
  exact ⟨table5_comp_of_aus hm (table5_row_13_l_0 q ρ₁ ρ₂ ρ₃).2.2.1,
    table5_comp_of_aus hm (table5_row_13_l_2 q ρ₁ ρ₂ ρ₃).2.2.1,
    table5_comp_of_aus hm (table5_row_23_r_1 q ρ₁ ρ₂ ρ₃).2.2.1,
    table5_comp_of_aus hm (table5_row_23_r_2 q ρ₁ ρ₂ ρ₃).2.2.1,
    table5_comp_of_aus hm (table5_row_12_m_0 q ρ₁ ρ₂ ρ₃).2.2.1,
    table5_comp_of_aus hm (table5_row_12_m_1 q ρ₁ ρ₂ ρ₃).2.2.1⟩

/-- `(Q, *)` has RIP wrt `rho` when $(x * y) * \rho y = x$ (, line 1148). -/
def IsRIP (q : Quasigroup Q) (rho : RPerm Q) : Prop :=
  ∀ x y : Q, qmul q (qmul q x y) (rho.unop y) = x
theorem isRIP_def (q : Quasigroup Q) (rho : RPerm Q) :
    IsRIP q rho = ∀ x y : Q, qmul q (qmul q x y) (rho.unop y) = x := (rfl)
theorem isRIP_iff (q : Quasigroup Q) (rho : RPerm Q) :
    IsRIP q rho ↔ ∀ x y : Q, qmul q (qmul q x y) (rho.unop y) = x := Iff.rfl
theorem isRIP_iff_rhoInverse (q : Quasigroup Q) (rho : RPerm Q) :
    IsRIP q rho ↔ IsRhoInverse q 1 rho 1 := by
  simp only [isRIP_iff, isRhoInverse_iff, rperm_one_unop_apply]
theorem isRIP_iff_mem_aus (q : Quasigroup Q) (rho : RPerm Q) :
    IsRIP q rho ↔ (⟨perm13, triple3 1 rho 1⟩ : Isostrophism Q) ∈ autostrophySubgroup q :=
  (isRIP_iff_rhoInverse q rho).trans (isRhoInverse_iff_mem_aus q 1 rho 1)

/-- In an RIP-quasigroup with respect to `rho`, $\rho^2 = \varepsilon$ (line 1151). -/
theorem sq_eq_one_of_isRIP {q : Quasigroup Q} {rho : RPerm Q} (h : IsRIP q rho) : rho ^ 2 = 1 :=
  (sq_rperm_eq_one_iff rho).mpr fun y ↦
    qmul_left_cancel q (by have h1 := h (qmul q y y) (rho.unop y); rwa [h y y] at h1)

/-- Component identities in an RIP-quasigroup (line 1152). -/
theorem rip_comp_eqs {q : Quasigroup Q} {rho : RPerm Q} (h : IsRIP q rho) :
    sigmaANucleusComp q perm13 .left 0 = sigmaANucleusComp q perm13 .left 2 ∧
    sigmaANucleusComp q perm23 .right 1 = sigmaANucleusComp q perm12 .mid 1 * {rho} ∧
    sigmaANucleusComp q perm12 .mid 0 = {rho} * sigmaANucleusComp q perm23 .right 2 := by
  obtain ⟨c1, _, c3, _, c5, _⟩ := rho_comp_eqs ((isRIP_iff_rhoInverse q rho).mp h)
  simp only [inv_one, singleton_one_mul_set, set_mul_singleton_one,
    inv_eq_self_of_sq_eq_one (sq_eq_one_of_isRIP h)] at c1 c3 c5
  exact ⟨c1, c3, c5⟩

/-! #### Inverse-Property (IP) and WCIP Quasigroups -/

/-- `(Q, *)` has IP wrt `(lam, rho)` when it is both LIP and RIP (line 1154). -/
def IsIP (q : Quasigroup Q) (lam rho : RPerm Q) : Prop := IsLIP q lam ∧ IsRIP q rho
theorem isIP_def (q : Quasigroup Q) (lam rho : RPerm Q) :
    IsIP q lam rho = (IsLIP q lam ∧ IsRIP q rho) := (rfl)
theorem isIP_iff (q : Quasigroup Q) (lam rho : RPerm Q) :
    IsIP q lam rho ↔ IsLIP q lam ∧ IsRIP q rho := Iff.rfl

/-- In an IP-quasigroup wrt `(lam, rho)`, `lam^2 = 1` and `rho^2 = 1` (line 1154). -/
theorem sq_eq_one_of_isIP {q : Quasigroup Q} {lam rho : RPerm Q} (h : IsIP q lam rho) :
    lam ^ 2 = 1 ∧ rho ^ 2 = 1 := ⟨sq_eq_one_of_isLIP h.1, sq_eq_one_of_isRIP h.2⟩

/-- Component identities in an IP-quasigroup (line 1154). -/
theorem ip_comp_eqs {q : Quasigroup Q} {lam rho : RPerm Q} (h : IsIP q lam rho) :
    sigmaANucleusComp q perm13 .left 0 = sigmaANucleusComp q perm13 .left 2 ∧
    sigmaANucleusComp q perm23 .right 1 = sigmaANucleusComp q perm23 .right 2 ∧
    sigmaANucleusComp q perm12 .mid 0 =
      {rho⁻¹} * sigmaANucleusComp q perm12 .mid 1 * {rho} := by
  obtain ⟨_, _, hr⟩ := lip_comp_eqs h.1
  obtain ⟨hl, hr2, hm0⟩ := rip_comp_eqs h.2
  have hinv : rho⁻¹ = rho := inv_eq_self_of_sq_eq_one (sq_eq_one_of_isRIP h.2)
  exact ⟨hl, hr, by rw [hm0, ← hr, hr2, hinv, mul_assoc]⟩

/-- Bijection $\prescript{(1\,2)}{1}N_m^A \simeq \prescript{(1\,2)}{2}N_m^A$ (line 1154). -/
def sigmaANucleusCompMidEquivOfIP {q : Quasigroup Q} {lam rho : RPerm Q} (h : IsIP q lam rho) :
    sigmaANucleusComp q perm12 .mid 0 ≃ sigmaANucleusComp q perm12 .mid 1 :=
  have hrip := (isRIP_iff_mem_aus q rho).mp h.2
  have hlip := (isLIP_iff_mem_aus q lam).mp h.1
  (sigmaANucleusCompEquivOfEq q ⟨perm13, triple3 1 rho 1⟩ perm12 perm23 .mid .right 0 2 hrip
      (by simp [perm13_mul_perm12, perm132_mul_perm13])).trans
    ((sigmaANucleusCompEquivOfEq q ⟨perm23, triple3 lam 1 1⟩ perm23 perm23 .right .right 2 1 hlip
        (by simp [perm23_mul_self])).trans
      (sigmaANucleusCompEquivOfEq q ⟨perm13, triple3 1 rho 1⟩ perm23 perm12 .right .mid 1 1 hrip
        (by simp [perm13_mul_perm23, perm123_mul_perm13])))
theorem ip_comp_mid_equiv {q : Quasigroup Q} {lam rho : RPerm Q} (h : IsIP q lam rho) :
    Nonempty (sigmaANucleusComp q perm12 .mid 0 ≃ sigmaANucleusComp q perm12 .mid 1) :=
  ⟨sigmaANucleusCompMidEquivOfIP h⟩

/-- `(Q, *)` has WCIP wrt `J` when $J(x * y) * y = J x$ (, line 1158). -/
def IsWCIP (q : Quasigroup Q) (J : RPerm Q) : Prop :=
  ∀ x y : Q, qmul q (J.unop (qmul q x y)) y = J.unop x
theorem isWCIP_def (q : Quasigroup Q) (J : RPerm Q) :
    IsWCIP q J = ∀ x y : Q, qmul q (J.unop (qmul q x y)) y = J.unop x := (rfl)
theorem isWCIP_iff (q : Quasigroup Q) (J : RPerm Q) :
    IsWCIP q J ↔ ∀ x y : Q, qmul q (J.unop (qmul q x y)) y = J.unop x := Iff.rfl
theorem isWCIP_iff_rhoInverse (q : Quasigroup Q) (J : RPerm Q) :
    IsWCIP q J ↔ IsRhoInverse q J 1 J := by
  simp only [isWCIP_iff, isRhoInverse_iff, rperm_one_unop_apply]
theorem isWCIP_iff_mem_aus (q : Quasigroup Q) (J : RPerm Q) :
    IsWCIP q J ↔ (⟨perm13, triple3 J 1 J⟩ : Isostrophism Q) ∈ autostrophySubgroup q :=
  (isWCIP_iff_rhoInverse q J).trans (isRhoInverse_iff_mem_aus q J 1 J)

/-- In a WCIP-quasigroup wrt `J`, $J^2 = \varepsilon$ (line 1161, elementary proof). -/
theorem sq_eq_one_of_isWCIP {q : Quasigroup Q} {J : RPerm Q} (h : IsWCIP q J) : J ^ 2 = 1 :=
  (sq_rperm_eq_one_iff J).mpr fun x ↦ by
    have hxy := qmul_mul_ldiv_cancel q x (J.unop x)
    have h1 := h x (q.ldiv x (J.unop x))
    rw [hxy] at h1
    exact qmul_right_cancel q (h1.trans hxy.symm)

/-- Component identities in a WCIP-quasigroup (line 1161). -/
theorem wcip_comp_eqs {q : Quasigroup Q} {J : RPerm Q} (h : IsWCIP q J) :
    sigmaANucleusComp q perm13 .left 0 = {J} * sigmaANucleusComp q perm13 .left 2 * {J} ∧
    sigmaANucleusComp q perm23 .right 1 = {J} * sigmaANucleusComp q perm12 .mid 1 ∧
    sigmaANucleusComp q perm12 .mid 0 = sigmaANucleusComp q perm23 .right 2 * {J} := by
  obtain ⟨c1, _, c3, _, c5, _⟩ := rho_comp_eqs ((isWCIP_iff_rhoInverse q J).mp h)
  simp only [inv_one, singleton_one_mul_set, set_mul_singleton_one,
    inv_eq_self_of_sq_eq_one (sq_eq_one_of_isWCIP h)] at c1 c3 c5
  exact ⟨c1, c3, c5⟩

/-- Bijection $\prescript{(1\,3)}{1}N_l^A \simeq \prescript{(1\,3)}{3}N_l^A$ (line 1161). -/
def sigmaANucleusCompLeftEquivOfWCIP {q : Quasigroup Q} {J : RPerm Q} (h : IsWCIP q J) :
    sigmaANucleusComp q perm13 .left 0 ≃ sigmaANucleusComp q perm13 .left 2 :=
  sigmaANucleusCompEquivOfEq q ⟨perm13, triple3 J 1 J⟩ perm13 perm13 .left .left 0 2
    ((isWCIP_iff_mem_aus q J).mp h) (by simp [perm13_mul_self])
theorem wcip_comp_left_equiv {q : Quasigroup Q} {J : RPerm Q} (h : IsWCIP q J) :
    Nonempty (sigmaANucleusComp q perm13 .left 0 ≃ sigmaANucleusComp q perm13 .left 2) :=
  ⟨sigmaANucleusCompLeftEquivOfWCIP h⟩

/-! #### $\mu$-Inverse Quasigroups -/

/-- `(Q, *)` is $\mu$-inverse when $\mu_1 y * \mu_2 x = \mu_3(x * y)$
(, line 1166). -/
def IsMuInverse (q : Quasigroup Q) (μ₁ μ₂ μ₃ : RPerm Q) : Prop :=
  ∀ x y : Q, qmul q (μ₁.unop y) (μ₂.unop x) = μ₃.unop (qmul q x y)
theorem isMuInverse_def (q : Quasigroup Q) (μ₁ μ₂ μ₃ : RPerm Q) :
    IsMuInverse q μ₁ μ₂ μ₃ =
      ∀ x y : Q, qmul q (μ₁.unop y) (μ₂.unop x) = μ₃.unop (qmul q x y) := (rfl)
theorem isMuInverse_iff (q : Quasigroup Q) (μ₁ μ₂ μ₃ : RPerm Q) :
    IsMuInverse q μ₁ μ₂ μ₃ ↔
      ∀ x y : Q, qmul q (μ₁.unop y) (μ₂.unop x) = μ₃.unop (qmul q x y) := Iff.rfl
theorem isMuInverse_iff_mem_aus (q : Quasigroup Q) (μ₁ μ₂ μ₃ : RPerm Q) :
    IsMuInverse q μ₁ μ₂ μ₃ ↔
      (⟨perm12, triple3 μ₁ μ₂ μ₃⟩ : Isostrophism Q) ∈ autostrophySubgroup q := by
  simpa [isMuInverse_iff] using (mem_aus_triple3_iff q perm12 μ₁ μ₂ μ₃ 1 0 2).symm

/-- $\sigma$-A-nucleus conjugations in a $\mu$-inverse quasigroup (line 1170). -/
theorem mu_conj {q : Quasigroup Q} {μ₁ μ₂ μ₃ : RPerm Q} (h : IsMuInverse q μ₁ μ₂ μ₃) :
    let θ : Isostrophism Q := ⟨perm12, triple3 μ₁ μ₂ μ₃⟩
    sigmaANucleus q perm13 .left = {θ⁻¹} * sigmaANucleus q perm23 .right * {θ} ∧
    sigmaANucleus q perm23 .right = {θ⁻¹} * sigmaANucleus q perm13 .left * {θ} ∧
    sigmaANucleus q perm12 .mid = {θ⁻¹} * sigmaANucleus q perm12 .mid * {θ} := by
  have hm := (isMuInverse_iff_mem_aus q μ₁ μ₂ μ₃).mp h
  exact ⟨sigmaANucleus_conj_aux q _ perm13 perm23 .left .right hm
      (by simp [perm12_mul_perm13, perm123_mul_perm12]),
    sigmaANucleus_conj_aux q _ perm23 perm13 .right .left hm
      (by simp [perm12_mul_perm23, perm132_mul_perm12]),
    sigmaANucleus_conj_aux q _ perm12 perm12 .mid .mid hm (by simp [perm12_mul_self])⟩

/-- Bijection $\prescript{(1\,3)}{}N_l^A \simeq \prescript{(2\,3)}{}N_r^A$ (line 1171). -/
def sigmaANucleusLeftRightEquivOfMu {q : Quasigroup Q} {μ₁ μ₂ μ₃ : RPerm Q}
    (h : IsMuInverse q μ₁ μ₂ μ₃) :
    sigmaANucleus q perm13 .left ≃ sigmaANucleus q perm23 .right :=
  sigmaANucleusEquivOfEq q ⟨perm12, triple3 μ₁ μ₂ μ₃⟩ perm13 perm23 .left .right
    ((isMuInverse_iff_mem_aus q μ₁ μ₂ μ₃).mp h)
    (by simp [perm12_mul_perm13, perm123_mul_perm12])
theorem sigmaANucleus_equiv_of_mu {q : Quasigroup Q} {μ₁ μ₂ μ₃ : RPerm Q}
    (h : IsMuInverse q μ₁ μ₂ μ₃) :
    Nonempty (sigmaANucleus q perm13 .left ≃ sigmaANucleus q perm23 .right) :=
  ⟨sigmaANucleusLeftRightEquivOfMu h⟩

/-- Normalizer inclusions for $\theta^2$ and $\theta$ in a $\mu$-inverse quasigroup (L1172). -/
theorem mu_mem_normalizer {q : Quasigroup Q} {μ₁ μ₂ μ₃ : RPerm Q} (h : IsMuInverse q μ₁ μ₂ μ₃) :
    let θ : Isostrophism Q := ⟨perm12, triple3 μ₁ μ₂ μ₃⟩
    θ ^ 2 ∈ Subgroup.normalizer (sigmaANucleus q perm13 .left) ⊓
      Subgroup.normalizer (sigmaANucleus q perm23 .right) ∧
    θ ∈ Subgroup.normalizer (sigmaANucleus q perm12 .mid) := by
  obtain ⟨h1, h2, h3⟩ := mu_conj h
  exact ⟨⟨normalizer_of_conj_cycle2 h1 h2, normalizer_of_conj_cycle2 h2 h1⟩,
    (mem_normalizer_iff_conj_eq _ _).mpr h3.symm⟩

/-- All 6 component-set identities in a $\mu$-inverse quasigroup (line 1174). -/
theorem mu_comp_eqs {q : Quasigroup Q} {μ₁ μ₂ μ₃ : RPerm Q} (h : IsMuInverse q μ₁ μ₂ μ₃) :
    sigmaANucleusComp q perm13 .left 0 = {μ₃⁻¹} * sigmaANucleusComp q perm23 .right 1 * {μ₁} ∧
    sigmaANucleusComp q perm13 .left 2 = {μ₁⁻¹} * sigmaANucleusComp q perm23 .right 2 * {μ₃} ∧
    sigmaANucleusComp q perm23 .right 1 = {μ₃⁻¹} * sigmaANucleusComp q perm13 .left 0 * {μ₂} ∧
    sigmaANucleusComp q perm23 .right 2 = {μ₂⁻¹} * sigmaANucleusComp q perm13 .left 2 * {μ₃} ∧
    sigmaANucleusComp q perm12 .mid 0 = {μ₂⁻¹} * sigmaANucleusComp q perm12 .mid 1 * {μ₁} ∧
    sigmaANucleusComp q perm12 .mid 1 = {μ₁⁻¹} * sigmaANucleusComp q perm12 .mid 0 * {μ₂} := by
  have hm := (isMuInverse_iff_mem_aus q μ₁ μ₂ μ₃).mp h
  exact ⟨table5_comp_of_aus hm (table5_row_13_l_0 q μ₁ μ₂ μ₃).2.1,
    table5_comp_of_aus hm (table5_row_13_l_2 q μ₁ μ₂ μ₃).2.1,
    table5_comp_of_aus hm (table5_row_23_r_1 q μ₁ μ₂ μ₃).2.1,
    table5_comp_of_aus hm (table5_row_23_r_2 q μ₁ μ₂ μ₃).2.1,
    table5_comp_of_aus hm (table5_row_12_m_0 q μ₁ μ₂ μ₃).2.1,
    table5_comp_of_aus hm (table5_row_12_m_1 q μ₁ μ₂ μ₃).2.1⟩

end LambdaRhoMuInverse

end Papers.arxiv_2205_00234

end
