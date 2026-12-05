module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ori Roth, "Python Type Hints are Turing
   Complete", arXiv:2208.14755, https://arxiv.org/abs/2208.14755. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14755.RealTimeTable

/-!
# Real-Time Simulation Correctness & Step Bounds (Section 3, Cases I–IV)

This module proves completeness, forced-step soundness, exact real-time deduction bounds
(`≤ 8` subtyping deductions per TM transition), and acceptance/rejection equivalences for
Ori Roth's real-time subtyping machines (`section:real`, lines 384–473 of `arXiv:2208.14755`),
for both the Table 1 wildcard encoding (`Any`) and the wildcard-free encoding (lines 470–472).

## Main results

* `rt_caseI_steps`, `rt_caseII_steps`, `rt_caseIII_steps`, `rt_caseIV_steps`: exact
  3-, 8-, 7-, and 8-step subtyping derivations for Cases I–IV and their `L ↔ R` duals.
* `rt_step_sound`: forced-step inversion showing every algorithmic derivation from
  `rtEncodeQuery c` either halts at `M.halt` or strictly follows `M.orientedStep c` in
  `k ∈ {3, 7, 8}` deductions.
* `rt_acceptsIn_steps`, `rt_algSubAnySteps_acceptsIn`, `rt_step_bounds_of_acceptsIn`,
  `rt_realtime_bound`: exact real-time bounds `3 * t + 3 ≤ n ≤ 8 * t + 3`.
* `rt_accepts_iff_algSubAny`, `rt_accepts_iff_algSubBot`, `rt_accepts_iff_declSub`:
  soundness and completeness across gradual `Any`, bottom-type algorithmic, and full
  declarative nominal subtyping with transitivity.
* `rt_rejectsIn_not_algSubAny_of`: rejection soundness.
* `rt_pure_acceptsIn_steps`, `rt_pure_accepts_iff_algSubPure`,
  `rt_pure_accepts_iff_declSubPure`: soundness, completeness, and `≤ 11 * t + 3 * |w| + 1`
  complexity preservation for the wildcard-free encoding (lines 470–472).
-/

public section

namespace Papers.arxiv_2208_14755

universe u v

section Simulation

variable {Q : Type u} {Γ : Type v} [DecidableEq Q]
variable {mode : HaltMode} {M : RothTM Q Γ} {qs : List Q} {syms : List Γ}

/-! ## Forward Real-Time Simulation: Cases I–IV & Acceptance (Completeness) -/

/-- **Case I** (Section 3, lines 396–410, and its `L ↔ R` dual): non-blank cell `a`,
transition continues in the same direction `d`. Uses **3** subtyping deductions
(`(i) + Super`, then `Var × 2`). -/
theorem rt_caseI_steps (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {q q' : Q} {a b : Γ} {d : Turing.Dir} {back rest : List Γ} {n : ℕ}
    (hne : q ≠ M.halt) (hδ : M.delta q (some a) = some (q', b, d))
    (hnext : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (.app (.state q' d) (encodeHalf (b :: back))) (encodeHalf rest)) :
    AlgSubAnySteps (rtClassTableOfMode mode M qs syms) (n + 3)
      (.app (.state q d) (encodeHalf back)) (encodeHalf (a :: rest)) := by
  have hv := fun c => (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms c .contravariant).mpr rfl
  exact .super (rt_hasParent_rule1 hqs hsyms hne hδ)
    (.varContra (hv (.sym a)) (.varContra (hv .buf) hnext))

/-- **Case II** (Section 3, lines 412–427, and its `L ↔ R` dual): non-blank cell `a`,
transition reverses direction to `dirFlip d`. Uses **8** subtyping deductions
(`(ii) + Super`, `Var`, `(vi) + Super`, `Var × 2`, `(v) + Super`, `Var × 2`). -/
theorem rt_caseII_steps (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {q q' : Q} {a b : Γ} {d : Turing.Dir} {back rest : List Γ} {n : ℕ}
    (hne : q ≠ M.halt) (hδ : M.delta q (some a) = some (q', b, dirFlip d))
    (hnext : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (.app (.state q' (dirFlip d)) (encodeHalf (b :: rest))) (encodeHalf back)) :
    AlgSubAnySteps (rtClassTableOfMode mode M qs syms) (n + 8)
      (.app (.state q d) (encodeHalf back)) (encodeHalf (a :: rest)) := by
  have hv := fun c => (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms c .contravariant).mpr rfl
  exact .super (rt_hasParent_rule2 hqs hsyms hne hδ)
    (.varContra (hv (.sym a))
      (.super (rt_hasParent_rule6 hqs q' d)
        (.varContra (hv (.stateOppDD q' d))
          (.varContra (hv .buf)
            (.super (rt_hasParent_rule5 hqs hsyms q' (dirFlip d) b)
              (.varContra (hv (.sym b))
                (.varContra (hv .buf) hnext)))))))

/-- **Case III** (Section 3, lines 429–444, and its `L ↔ R` dual): blank cell `#`,
transition continues in the same direction `d`. Uses **7** subtyping deductions
(`(iii) + Super`, `Var`, `(vii) + Super`, `Var`, `(ix) + Super`, `Var × 2`). -/
theorem rt_caseIII_steps (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {q q' : Q} {b : Γ} {d : Turing.Dir} {back : List Γ} {n : ℕ}
    (hne : q ≠ M.halt) (hδ : M.delta q none = some (q', b, d))
    (hnext : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (.app (.state q' d) (encodeHalf (b :: back))) (encodeHalf [])) :
    AlgSubAnySteps (rtClassTableOfMode mode M qs syms) (n + 7)
      (.app (.state q d) (encodeHalf back)) (encodeHalf []) := by
  have hv := fun c => (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms c .contravariant).mpr rfl
  have hr9 := rt_hasParent_rule9 (mode := mode) (M := M) (syms := syms) hqs q' (dirFlip d)
  rw [dirFlip_flip] at hr9
  exact .super (rt_hasParent_rule3 hqs hne hδ)
    (.varContra (hv .blank)
      (.super (rt_hasParent_rule7 hqs q' d)
        (.varContra (hv (.stateBlankSame q' d))
          (.super hr9
            (.varContra (hv (.stateFlip q' (dirFlip d)))
              (.varContra (hv .buf) hnext))))))

/-- **Case IV** (Section 3, lines 446–461, and its `L ↔ R` dual): blank cell `#`,
transition reverses direction to `dirFlip d`. Uses **8** subtyping deductions
(`(iv) + Super`, `Var`, `(viii) + Super`, `Var × 2`, `(v) + Super`, `Var × 2`). -/
theorem rt_caseIV_steps (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {q q' : Q} {b : Γ} {d : Turing.Dir} {back : List Γ} {n : ℕ}
    (hne : q ≠ M.halt) (hδ : M.delta q none = some (q', b, dirFlip d))
    (hnext : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (.app (.state q' (dirFlip d)) (encodeHalf [b])) (encodeHalf back)) :
    AlgSubAnySteps (rtClassTableOfMode mode M qs syms) (n + 8)
      (.app (.state q d) (encodeHalf back)) (encodeHalf []) := by
  have hv := fun c => (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms c .contravariant).mpr rfl
  exact .super (rt_hasParent_rule4 hqs hne hδ)
    (.varContra (hv .blank)
      (.super (rt_hasParent_rule8 hqs q' d)
        (.varContra (hv (.stateBlankOpp q' d))
          (.varContra (hv .buf)
            (.super (rt_hasParent_rule5 hqs hsyms q' (dirFlip d) b)
              (.varContra (hv (.sym b))
                (.varContra (hv .buf) hnext)))))))

/-- **Acceptance via Rule (x)** (Section 3, line 465): when in halting state `q_h`,
the query resolves in **3** deductions (`(x) + Super`, `Var × 2`, then `anyL`). -/
theorem rt_accept_wildcard_steps (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (d : Turing.Dir) (back front : List Γ) :
    AlgSubAnySteps (rtClassTableOfMode .wildcard M qs syms) 3
      (.app (.state M.halt d) (encodeHalf back)) (encodeHalf front) := by
  have hv := fun c =>
    (rtClassTableOfMode_hasVariance_iff .wildcard M hqs hsyms c .contravariant).mpr rfl
  cases front with
  | nil =>
    exact .super (rt_hasParent_rule10_blank hqs d)
      (.varContra (hv .blank) (.varContra (hv .buf) (.anyL _)))
  | cons a rest =>
    exact .super (rt_hasParent_rule10_sym hqs hsyms d a)
      (.varContra (hv (.sym a)) (.varContra (hv .buf) (.anyL _)))

/-- Generic single-step real-time simulation dispatcher for any step-indexed relation closed
under `Super` and contravariant `Var` (instantiated by `AlgSubAnySteps`, `AlgSubBot`, and
`AlgSubPureSteps`). -/
private theorem rt_step_dispatch
    {R : ℕ → Ty (RTClass Q Γ) → Ty (RTClass Q Γ) → Prop}
    (hsuper : ∀ {c P X T n}, (rtClassTableOfMode mode M qs syms).HasParent c P →
      R n (P.subst X) T → R (n + 1) (.app c X) T)
    (hcontra : ∀ {c S T n}, (rtClassTableOfMode mode M qs syms).HasVariance c .contravariant →
      R n T S → R (n + 1) (.app c S) (.app c T))
    (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {c c' : RothTM.OrientedCfg Q Γ} {n : ℕ}
    (hstep : M.orientedStep c = some c')
    (hnext : R n (rtEncodeQuery c').1 (rtEncodeQuery c').2) :
    ∃ k, (k = 3 ∨ k = 7 ∨ k = 8) ∧ R (n + k) (rtEncodeQuery c).1 (rtEncodeQuery c).2 := by
  have hv := fun x => (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms x .contravariant).mpr rfl
  rcases RothTM.orientedStep_cases hstep with
    ⟨q, q', a, b, d, back, rest, rfl, rfl, hne, hδ⟩ |
    ⟨q, q', a, b, d, back, rest, rfl, rfl, hne, hδ⟩ |
    ⟨q, q', b, d, back, rfl, rfl, hne, hδ⟩ |
    ⟨q, q', b, d, back, rfl, rfl, hne, hδ⟩
  · exact ⟨3, Or.inl rfl, hsuper (rt_hasParent_rule1 hqs hsyms hne hδ)
      (hcontra (hv (.sym a)) (hcontra (hv .buf) hnext))⟩
  · exact ⟨8, Or.inr (Or.inr rfl), hsuper (rt_hasParent_rule2 hqs hsyms hne hδ)
      (hcontra (hv (.sym a)) (hsuper (rt_hasParent_rule6 hqs q' d)
        (hcontra (hv (.stateOppDD q' d)) (hcontra (hv .buf)
          (hsuper (rt_hasParent_rule5 hqs hsyms q' (dirFlip d) b)
            (hcontra (hv (.sym b)) (hcontra (hv .buf) hnext)))))))⟩
  · have hr9 := rt_hasParent_rule9 (mode := mode) (M := M) (syms := syms) hqs q' (dirFlip d)
    rw [dirFlip_flip] at hr9
    exact ⟨7, Or.inr (Or.inl rfl), hsuper (rt_hasParent_rule3 hqs hne hδ)
      (hcontra (hv .blank) (hsuper (rt_hasParent_rule7 hqs q' d)
        (hcontra (hv (.stateBlankSame q' d))
          (hsuper hr9 (hcontra (hv (.stateFlip q' (dirFlip d)))
            (hcontra (hv .buf) hnext))))))⟩
  · exact ⟨8, Or.inr (Or.inr rfl), hsuper (rt_hasParent_rule4 hqs hne hδ)
      (hcontra (hv .blank) (hsuper (rt_hasParent_rule8 hqs q' d)
        (hcontra (hv (.stateBlankOpp q' d)) (hcontra (hv .buf)
          (hsuper (rt_hasParent_rule5 hqs hsyms q' (dirFlip d) b)
            (hcontra (hv (.sym b)) (hcontra (hv .buf) hnext)))))))⟩

/-- Unified single-step real-time completeness for `AlgSubAnySteps`: each TM transition
is simulated in `k ∈ {3, 7, 8}` (`≤ 8`) subtyping deductions. -/
theorem rt_step_complete (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {c c' : RothTM.OrientedCfg Q Γ} {n : ℕ}
    (hstep : M.orientedStep c = some c')
    (hnext : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (rtEncodeQuery c').1 (rtEncodeQuery c').2) :
    ∃ k, (k = 3 ∨ k = 7 ∨ k = 8) ∧
      AlgSubAnySteps (rtClassTableOfMode mode M qs syms) (n + k)
        (rtEncodeQuery c).1 (rtEncodeQuery c).2 :=
  rt_step_dispatch (R := AlgSubAnySteps (rtClassTableOfMode mode M qs syms))
    (fun hp h => .super hp h) (fun hv h => .varContra hv h) hqs hsyms hstep hnext

/-- Forward simulation in bottom-type algorithmic subtyping `AlgSubBot` (using only `super`,
`varContra`, and `bot`, never `anyR`), feeding into `DeclSub`. -/
private theorem rt_step_bot (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {c c' : RothTM.OrientedCfg Q Γ}
    (hstep : M.orientedStep c = some c')
    (hnext : AlgSubBot (rtClassTableOfMode mode M qs syms)
      (rtEncodeQuery c').1 (rtEncodeQuery c').2) :
    AlgSubBot (rtClassTableOfMode mode M qs syms)
      (rtEncodeQuery c).1 (rtEncodeQuery c).2 := by
  have h := rt_step_dispatch (R := fun _ S T => AlgSubBot (rtClassTableOfMode mode M qs syms) S T)
    (fun hp hsub => by
      rcases (algSubBot_iff ..).mp hsub with ⟨m, hm⟩
      exact (algSubBot_iff ..).mpr ⟨m + 1, .super hp hm⟩)
    (fun hv hsub => by
      rcases (algSubBot_iff ..).mp hsub with ⟨m, hm⟩
      exact (algSubBot_iff ..).mpr ⟨m, .varContra hv hm⟩)
    hqs hsyms hstep (n := 0) hnext
  exact h.choose_spec.2

private theorem rt_accept_wildcard_bot (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (d : Turing.Dir) (back front : List Γ) :
    AlgSubBot (rtClassTableOfMode .wildcard M qs syms)
      (.app (.state M.halt d) (encodeHalf back)) (encodeHalf front) := by
  rw [algSubBot_iff]
  have hv := fun c =>
    (rtClassTableOfMode_hasVariance_iff .wildcard M hqs hsyms c .contravariant).mpr rfl
  cases front with
  | nil =>
    exact ⟨1, .super (rt_hasParent_rule10_blank hqs d)
      (.varContra (hv .blank) (.varContra (hv .buf) (.bot _)))⟩
  | cons a rest =>
    exact ⟨1, .super (rt_hasParent_rule10_sym hqs hsyms d a)
      (.varContra (hv (.sym a)) (.varContra (hv .buf) (.bot _)))⟩

/-- Pure wildcard-free step forwarding for Cases I–IV (identical 3/7/8 deduction counts). -/
theorem rt_pure_step_complete (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {c c' : RothTM.OrientedCfg Q Γ} {n : ℕ}
    (hstep : M.orientedStep c = some c')
    (hnext : AlgSubPureSteps (rtClassTableOfMode .pure M qs syms) n
      (rtEncodeQuery c').1 (rtEncodeQuery c').2) :
    ∃ k, (k = 3 ∨ k = 7 ∨ k = 8) ∧
      AlgSubPureSteps (rtClassTableOfMode .pure M qs syms) (n + k)
        (rtEncodeQuery c).1 (rtEncodeQuery c).2 :=
  rt_step_dispatch (R := AlgSubPureSteps (rtClassTableOfMode .pure M qs syms))
    (fun hp h => .super hp h) (fun hv h => .varContra hv h) hqs hsyms hstep hnext

/-- Wildcard-free acceptance from halting state `q_h`: scans `front` to the blank end
`L_# N Z` in `3 * front.length + 1` pure subtyping deductions (Section 3, lines 470–472). -/
theorem rt_accept_pure_steps (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (d : Turing.Dir) (back front : List Γ) :
    AlgSubPureSteps (rtClassTableOfMode .pure M qs syms) (3 * front.length + 1)
      (.app (.state M.halt d) (encodeHalf back)) (encodeHalf front) := by
  have hv := fun x =>
    (rtClassTableOfMode_hasVariance_iff .pure M hqs hsyms x .contravariant).mpr rfl
  induction front with
  | nil =>
    exact .super (rt_hasParent_rule10_pure_blank hqs d) (.refl _)
  | cons a rest ih =>
    have hstep : AlgSubPureSteps (rtClassTableOfMode .pure M qs syms)
        ((3 * rest.length + 1) + 3)
        (.app (.state M.halt d) (encodeHalf back)) (encodeHalf (a :: rest)) :=
      .super (rt_hasParent_rule10_pure_sym hqs hsyms d a)
        (.varContra (hv (.sym a)) (.varContra (hv .buf) ih))
    simpa [List.length_cons, Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using hstep

/-! ## Soundness (Forced-Step Inversion) -/

private theorem inv_sink_app (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {c d : RTClass Q Γ} {n : ℕ} {X Y : Ty (RTClass Q Γ)}
    (hsink : ∀ P, ¬ (rtClassTableOfMode mode M qs syms).HasParent c P)
    (hne : c ≠ d ∨ X ≠ Y)
    (h : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n (.app c X) (.app d Y)) :
    c = d ∧ ∃ m, n = m + 1 ∧ AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m Y X := by
  cases h with
  | refl _ =>
    rcases hne with hc | hx
    · exact False.elim (hc rfl)
    · exact False.elim (hx rfl)
  | varCov hv _ =>
    have := (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms c .covariant).mp hv
    cases this
  | varInv hv _ _ =>
    have := (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms c .invariant).mp hv
    cases this
  | super hp _ => exact False.elim (hsink _ hp)
  | varContra _ hsub => exact ⟨rfl, _, rfl, hsub⟩

private theorem inv_buf_app_buf (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {n : ℕ} {X Y : Ty (RTClass Q Γ)} (hne : X ≠ Y)
    (h : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n (.app .buf X) (.app .buf Y)) :
    ∃ m, n = m + 1 ∧ AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m Y X := by
  cases h with
  | refl _ => exact False.elim (hne rfl)
  | varCov hv _ =>
    have := (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms .buf .covariant).mp hv
    cases this
  | varInv hv _ _ =>
    have := (rtClassTableOfMode_hasVariance_iff mode M hqs hsyms .buf .invariant).mp hv
    cases this
  | varContra _ hsub => exact ⟨_, rfl, hsub⟩
  | super hp hsub =>
    rw [rtClassTableOfMode_hasParent_iff mode M hqs, mem_bufParents_iff] at hp
    rcases hp with ⟨q, _, d, rfl | rfl | rfl | rfl⟩
    · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
        (rt_isSink_class hqs (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, d, rfl⟩)))))
        (Or.inl (by intro h; cases h)) hsub
      cases hc
    · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
        (rt_isSink_class hqs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, d, rfl⟩))))))
        (Or.inl (by intro h; cases h)) hsub
      cases hc
    · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
        (rt_isSink_class hqs
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, d, rfl⟩)))))))
        (Or.inl (by intro h; cases h)) hsub
      cases hc
    · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
        (rt_isSink_class hqs
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, d, rfl⟩)))))))
        (Or.inl (by intro h; cases h)) hsub
      cases hc

private theorem inv_buf_to_nonbuf (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {n : ℕ} {c : RTClass Q Γ} {X Y : Ty (RTClass Q Γ)} (hc : c ≠ .buf)
    (hne :
      (∀ q d, c = .stateOppDD q d → .app .buf (.app (.stateDD q (dirFlip d)) X) ≠ Y) ∧
      (∀ q d, c = .stateBlankSame q d →
        .app (.stateFlip q (dirFlip d)) (.app .buf (.app .blank (.app .buf X))) ≠ Y) ∧
      (∀ q d, c = .stateBlankOpp q d →
        .app .buf (.app (.stateDD q (dirFlip d)) (.app .blank (.app .buf X))) ≠ Y) ∧
      (∀ q d, c = .stateFlip q d → .app .buf (.app (.state q (dirFlip d)) X) ≠ Y))
    (h : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n (.app .buf X) (.app c Y)) :
    ∃ m q d, n = m + 2 ∧
      ((c = .stateOppDD q d ∧ AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        Y (.app .buf (.app (.stateDD q (dirFlip d)) X))) ∨
      (c = .stateBlankSame q d ∧ AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        Y (.app (.stateFlip q (dirFlip d)) (.app .buf (.app .blank (.app .buf X))))) ∨
      (c = .stateBlankOpp q d ∧ AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        Y (.app .buf (.app (.stateDD q (dirFlip d)) (.app .blank (.app .buf X))))) ∨
      (c = .stateFlip q d ∧ AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        Y (.app .buf (.app (.state q (dirFlip d)) X)))) := by
  cases h with
  | refl _ => exact False.elim (hc rfl)
  | varCov _ _ => exact False.elim (hc rfl)
  | varContra _ _ => exact False.elim (hc rfl)
  | varInv _ _ _ => exact False.elim (hc rfl)
  | super hp hsub =>
    rw [rtClassTableOfMode_hasParent_iff mode M hqs, mem_bufParents_iff] at hp
    rcases hp with ⟨q₀, _, d₀, rfl | rfl | rfl | rfl⟩
    · have hne' : RTClass.stateOppDD (Γ := Γ) q₀ d₀ ≠ c ∨
          Ty.app .buf (.app (.stateDD q₀ (dirFlip d₀)) X) ≠ Y := by
        by_cases hEq : RTClass.stateOppDD (Γ := Γ) q₀ d₀ = c
        · exact Or.inr (hne.1 q₀ d₀ hEq.symm)
        · exact Or.inl hEq
      obtain ⟨hce, m, rfl, hsub'⟩ := inv_sink_app hqs hsyms
        (rt_isSink_class hqs (Or.inr (Or.inr (Or.inr (Or.inl ⟨q₀, d₀, rfl⟩))))) hne' hsub
      exact ⟨m, q₀, d₀, rfl, Or.inl ⟨hce.symm, hsub'⟩⟩
    · have hne' : RTClass.stateBlankSame (Γ := Γ) q₀ d₀ ≠ c ∨
          Ty.app (.stateFlip q₀ (dirFlip d₀)) (.app .buf (.app .blank (.app .buf X))) ≠ Y := by
        by_cases hEq : RTClass.stateBlankSame (Γ := Γ) q₀ d₀ = c
        · exact Or.inr (hne.2.1 q₀ d₀ hEq.symm)
        · exact Or.inl hEq
      obtain ⟨hce, m, rfl, hsub'⟩ := inv_sink_app hqs hsyms
        (rt_isSink_class hqs (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q₀, d₀, rfl⟩))))))
        hne' hsub
      exact ⟨m, q₀, d₀, rfl, Or.inr (Or.inl ⟨hce.symm, hsub'⟩)⟩
    · have hne' : RTClass.stateBlankOpp (Γ := Γ) q₀ d₀ ≠ c ∨
          Ty.app .buf (.app (.stateDD q₀ (dirFlip d₀)) (.app .blank (.app .buf X))) ≠ Y := by
        by_cases hEq : RTClass.stateBlankOpp (Γ := Γ) q₀ d₀ = c
        · exact Or.inr (hne.2.2.1 q₀ d₀ hEq.symm)
        · exact Or.inl hEq
      obtain ⟨hce, m, rfl, hsub'⟩ := inv_sink_app hqs hsyms
        (rt_isSink_class hqs
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q₀, d₀, rfl⟩))))))) hne' hsub
      exact ⟨m, q₀, d₀, rfl, Or.inr (Or.inr (Or.inl ⟨hce.symm, hsub'⟩))⟩
    · have hne' : RTClass.stateFlip (Γ := Γ) q₀ d₀ ≠ c ∨
          Ty.app .buf (.app (.state q₀ (dirFlip d₀)) X) ≠ Y := by
        by_cases hEq : RTClass.stateFlip (Γ := Γ) q₀ d₀ = c
        · exact Or.inr (hne.2.2.2 q₀ d₀ hEq.symm)
        · exact Or.inl hEq
      obtain ⟨hce, m, rfl, hsub'⟩ := inv_sink_app hqs hsyms
        (rt_isSink_class hqs
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q₀, d₀, rfl⟩))))))) hne' hsub
      exact ⟨m, q₀, d₀, rfl, Or.inr (Or.inr (Or.inr ⟨hce.symm, hsub'⟩))⟩

private theorem inv_buf_to_oppDD (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {n : ℕ} {q : Q} {d : Turing.Dir} {X Y : Ty (RTClass Q Γ)}
    (hne : .app .buf (.app (.stateDD q (dirFlip d)) X) ≠ Y)
    (h : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (.app .buf X) (.app (.stateOppDD q d) Y)) :
    ∃ m, n = m + 2 ∧
      AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        Y (.app .buf (.app (.stateDD q (dirFlip d)) X)) := by
  obtain ⟨m, q₀, d₀, rfl, hcase⟩ := inv_buf_to_nonbuf hqs hsyms (by intro h; cases h)
    ⟨fun _ _ he => (by cases he; exact hne), fun _ _ he => (by cases he),
      fun _ _ he => (by cases he), fun _ _ he => (by cases he)⟩ h
  rcases hcase with ⟨he, hsub⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
  exact ⟨m, rfl, hsub⟩

private theorem inv_buf_to_blankSame (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {n : ℕ} {q : Q} {d : Turing.Dir} {X Y : Ty (RTClass Q Γ)}
    (hne : .app (.stateFlip q (dirFlip d)) (.app .buf (.app .blank (.app .buf X))) ≠ Y)
    (h : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (.app .buf X) (.app (.stateBlankSame q d) Y)) :
    ∃ m, n = m + 2 ∧
      AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        Y (.app (.stateFlip q (dirFlip d)) (.app .buf (.app .blank (.app .buf X)))) := by
  obtain ⟨m, q₀, d₀, rfl, hcase⟩ := inv_buf_to_nonbuf hqs hsyms (by intro h; cases h)
    ⟨fun _ _ he => (by cases he), fun _ _ he => (by cases he; exact hne),
      fun _ _ he => (by cases he), fun _ _ he => (by cases he)⟩ h
  rcases hcase with ⟨he, _⟩ | ⟨he, hsub⟩ | ⟨he, _⟩ | ⟨he, _⟩ <;> cases he
  exact ⟨m, rfl, hsub⟩

private theorem inv_buf_to_blankOpp (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {n : ℕ} {q : Q} {d : Turing.Dir} {X Y : Ty (RTClass Q Γ)}
    (hne : .app .buf (.app (.stateDD q (dirFlip d)) (.app .blank (.app .buf X))) ≠ Y)
    (h : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (.app .buf X) (.app (.stateBlankOpp q d) Y)) :
    ∃ m, n = m + 2 ∧
      AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        Y (.app .buf (.app (.stateDD q (dirFlip d)) (.app .blank (.app .buf X)))) := by
  obtain ⟨m, q₀, d₀, rfl, hcase⟩ := inv_buf_to_nonbuf hqs hsyms (by intro h; cases h)
    ⟨fun _ _ he => (by cases he), fun _ _ he => (by cases he),
      fun _ _ he => (by cases he; exact hne), fun _ _ he => (by cases he)⟩ h
  rcases hcase with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, hsub⟩ | ⟨he, _⟩ <;> cases he
  exact ⟨m, rfl, hsub⟩

private theorem inv_buf_to_flip (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {n : ℕ} {q : Q} {d : Turing.Dir} {X Y : Ty (RTClass Q Γ)}
    (hne : .app .buf (.app (.state q (dirFlip d)) X) ≠ Y)
    (h : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (.app .buf X) (.app (.stateFlip q d) Y)) :
    ∃ m, n = m + 2 ∧
      AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        Y (.app .buf (.app (.state q (dirFlip d)) X)) := by
  obtain ⟨m, q₀, d₀, rfl, hcase⟩ := inv_buf_to_nonbuf hqs hsyms (by intro h; cases h)
    ⟨fun _ _ he => (by cases he), fun _ _ he => (by cases he),
      fun _ _ he => (by cases he), fun _ _ he => (by cases he; exact hne)⟩ h
  rcases hcase with ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, hsub⟩ <;> cases he
  exact ⟨m, rfl, hsub⟩

private theorem inv_stateDD_to_sym (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {n : ℕ} {q : Q} {d : Turing.Dir} {b : Γ} {X : Ty (RTClass Q Γ)} {back : List Γ}
    (h : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (.app (.stateDD q d) X) (.app (.sym b) (.app .buf (encodeHalf back)))) :
    ∃ m, n = m + 3 ∧
      AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        (.app (.state q d) (.app (.sym b) (.app .buf X))) (encodeHalf back) := by
  cases h with
  | super hp hsub =>
    rw [rtClassTableOfMode_hasParent_iff mode M hqs] at hp
    rcases List.mem_map.mp hp with ⟨a, _, rfl⟩
    have hne : RTClass.sym (Q := Q) a ≠ .sym b ∨
        Ty.app .buf (.app (.state q d) (.app (.sym a) (.app .buf X))) ≠
        .app .buf (encodeHalf back) := by
      right
      intro heq
      injection heq with _ heq'
      exact encodeHalf_ne_state back q d _ heq'.symm
    obtain ⟨hc, m₁, rfl, hsub₁⟩ := inv_sink_app hqs hsyms
      (rt_isSink_class hqs (Or.inl ⟨a, rfl⟩)) hne hsub
    cases hc
    obtain ⟨m₂, rfl, hsub₂⟩ := inv_buf_app_buf hqs hsyms
      (encodeHalf_ne_state back q d _) hsub₁
    exact ⟨m₂, rfl, hsub₂⟩

/-- **Forced-step soundness inversion**: any algorithmic derivation from `rtEncodeQuery c`
either starts at `M.halt` (costing exactly `3` steps in wildcard mode) or strictly
simulates `M.orientedStep c = some c'` in `k ∈ {3, 7, 8}` deductions and continues from `c'`. -/
theorem rt_step_sound (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {c : RothTM.OrientedCfg Q Γ} {n : ℕ}
    (h : AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
      (rtEncodeQuery c).1 (rtEncodeQuery c).2) :
    (c.state = M.halt ∧ (mode = .wildcard → n = 3)) ∨
    ∃ c' k m, M.orientedStep c = some c' ∧ (k = 3 ∨ k = 7 ∨ k = 8) ∧ n = m + k ∧
      AlgSubAnySteps (rtClassTableOfMode mode M qs syms) m
        (rtEncodeQuery c').1 (rtEncodeQuery c').2 := by
  rcases c with ⟨q, d, back, front⟩
  by_cases hq : q = M.halt
  · left
    refine ⟨hq, ?_⟩
    intro hmode
    subst hq; subst hmode
    cases front with
    | nil =>
      cases h with
      | super hp hsub =>
        rw [rtClassTableOfMode_hasParent_iff .wildcard M hqs] at hp
        dsimp only at hp
        rw [mem_stateParents_halt_wildcard] at hp
        rcases hp with rfl | ⟨a, _, rfl⟩
        · obtain ⟨_, m₁, rfl, hsub₁⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inr (Or.inl rfl)))
            (Or.inr (by intro h; cases h)) hsub
          obtain ⟨m₂, rfl, hsub₂⟩ := inv_buf_app_buf hqs hsyms (by intro h; cases h) hsub₁
          cases hsub₂
          rfl
        · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inl ⟨a, rfl⟩))
            (Or.inl (by intro h; cases h)) hsub
          cases hc
    | cons a rest =>
      cases h with
      | super hp hsub =>
        rw [rtClassTableOfMode_hasParent_iff .wildcard M hqs] at hp
        dsimp only at hp
        rw [mem_stateParents_halt_wildcard] at hp
        rcases hp with rfl | ⟨a', _, rfl⟩
        · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inr (Or.inl rfl)))
            (Or.inl (by intro h; cases h)) hsub
          cases hc
        · obtain ⟨hc, m₁, rfl, hsub₁⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inl ⟨a', rfl⟩))
            (Or.inr (by intro h; injection h with _ h'; exact encodeHalf_ne_any rest h'.symm)) hsub
          cases hc
          obtain ⟨m₂, rfl, hsub₂⟩ := inv_buf_app_buf hqs hsyms (encodeHalf_ne_any rest) hsub₁
          generalize hT : encodeHalf rest = T at hsub₂
          cases hsub₂ with
          | anyL => rfl
          | refl => exact False.elim (encodeHalf_ne_any rest hT)
          | anyR => exact False.elim (encodeHalf_ne_any rest hT)
  · right
    cases front with
    | nil =>
      cases h with
      | super hp hsub =>
        rw [rtClassTableOfMode_hasParent_iff mode M hqs] at hp
        dsimp only at hp
        rw [mem_stateParents_ne_halt hq] at hp
        rcases hp with ⟨q', b, hδ, rfl⟩ | ⟨q', b, hδ, rfl⟩ |
          ⟨a, _, q', b, _, rfl⟩ | ⟨a, _, q', b, _, rfl⟩
        · obtain ⟨_, m₁, rfl, hsub₁⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inr (Or.inl rfl)))
            (Or.inr (by intro h; cases h)) hsub
          obtain ⟨m₂, rfl, hsub₂⟩ := inv_buf_to_blankSame hqs hsyms
            (by intro h; cases h) hsub₁
          obtain ⟨m₃, rfl, hsub₃⟩ := inv_buf_to_flip hqs hsyms
            (by intro h; cases h) hsub₂
          rw [dirFlip_flip] at hsub₃
          obtain ⟨m₄, rfl, hsub₄⟩ := inv_buf_app_buf hqs hsyms
            (by intro h; cases h) hsub₃
          exact ⟨⟨q', d, b :: back, []⟩, 7, m₄, M.orientedStep_nil_same hδ,
            Or.inr (Or.inl rfl), by omega, hsub₄⟩
        · obtain ⟨_, m₁, rfl, hsub₁⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inr (Or.inl rfl)))
            (Or.inr (by intro h; cases h)) hsub
          obtain ⟨m₂, rfl, hsub₂⟩ := inv_buf_to_blankOpp hqs hsyms
            (by intro h; cases h) hsub₁
          obtain ⟨m₃, rfl, hsub₃⟩ := inv_buf_app_buf hqs hsyms
            (by intro h; cases h) hsub₂
          obtain ⟨m₄, rfl, hsub₄⟩ := inv_stateDD_to_sym hqs hsyms hsub₃
          exact ⟨⟨q', dirFlip d, [b], back⟩, 8, m₄, M.orientedStep_nil_opp hδ,
            Or.inr (Or.inr rfl), by omega, hsub₄⟩
        · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inl ⟨a, rfl⟩))
            (Or.inl (by intro h; cases h)) hsub
          cases hc
        · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inl ⟨a, rfl⟩))
            (Or.inl (by intro h; cases h)) hsub
          cases hc
    | cons a rest =>
      cases h with
      | super hp hsub =>
        rw [rtClassTableOfMode_hasParent_iff mode M hqs] at hp
        dsimp only at hp
        rw [mem_stateParents_ne_halt hq] at hp
        rcases hp with ⟨q', b, _, rfl⟩ | ⟨q', b, _, rfl⟩ |
          ⟨a', _, q', b, hδ, rfl⟩ | ⟨a', _, q', b, hδ, rfl⟩
        · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inr (Or.inl rfl)))
            (Or.inl (by intro h; cases h)) hsub
          cases hc
        · have ⟨hc, _⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inr (Or.inl rfl)))
            (Or.inl (by intro h; cases h)) hsub
          cases hc
        · obtain ⟨hc, m₁, rfl, hsub₁⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inl ⟨a', rfl⟩))
            (Or.inr (by
              intro h; injection h with _ h'
              exact encodeHalf_ne_state rest q' d _ h'.symm)) hsub
          cases hc
          obtain ⟨m₂, rfl, hsub₂⟩ := inv_buf_app_buf hqs hsyms
            (encodeHalf_ne_state rest q' d _) hsub₁
          exact ⟨⟨q', d, b :: back, rest⟩, 3, m₂, M.orientedStep_cons_same hδ,
            Or.inl rfl, by omega, hsub₂⟩
        · obtain ⟨hc, m₁, rfl, hsub₁⟩ := inv_sink_app hqs hsyms
            (rt_isSink_class hqs (Or.inl ⟨a', rfl⟩))
            (Or.inr (by intro h; cases h)) hsub
          cases hc
          obtain ⟨m₂, rfl, hsub₂⟩ := inv_buf_to_oppDD hqs hsyms
            (by intro h; cases h) hsub₁
          obtain ⟨m₃, rfl, hsub₃⟩ := inv_buf_app_buf hqs hsyms
            (by intro h; cases h) hsub₂
          obtain ⟨m₄, rfl, hsub₄⟩ := inv_stateDD_to_sym hqs hsyms hsub₃
          exact ⟨⟨q', dirFlip d, b :: rest, back⟩, 8, m₄, M.orientedStep_cons_opp hδ,
            Or.inr (Or.inr rfl), by omega, hsub₄⟩

/-! ## Headline Real-Time Simulation Theorems (Section 3) -/

private theorem rt_oriented_complete (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {t : ℕ} {c c_end : RothTM.OrientedCfg Q Γ}
    (hsteps : M.OrientedStepsIn t c c_end) (hhalt : c_end.state = M.halt) :
    ∃ n, 3 * t + 3 ≤ n ∧ n ≤ 8 * t + 3 ∧
      AlgSubAnySteps (rtClassTableOf M qs syms) n
        (rtEncodeQuery c).1 (rtEncodeQuery c).2 := by
  induction hsteps with
  | zero c₀ =>
    rcases c₀ with ⟨q₀, d₀, back₀, front₀⟩
    dsimp only at hhalt
    subst hhalt
    exact ⟨3, le_rfl, le_rfl, rt_accept_wildcard_steps hqs hsyms d₀ back₀ front₀⟩
  | succ hstep _ ih =>
    obtain ⟨n, hlo, hhi, hsub⟩ := ih hhalt
    obtain ⟨k, hk, hsub'⟩ := rt_step_complete (mode := .wildcard) hqs hsyms hstep hsub
    refine ⟨n + k, ?_, ?_, hsub'⟩ <;> rcases hk with rfl | rfl | rfl <;> omega

private theorem rt_oriented_complete_bot (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {t : ℕ} {c c_end : RothTM.OrientedCfg Q Γ}
    (hsteps : M.OrientedStepsIn t c c_end) (hhalt : c_end.state = M.halt) :
    AlgSubBot (rtClassTableOf M qs syms)
      (rtEncodeQuery c).1 (rtEncodeQuery c).2 := by
  induction hsteps with
  | zero c₀ =>
    rcases c₀ with ⟨q₀, d₀, back₀, front₀⟩
    dsimp only at hhalt
    subst hhalt
    exact rt_accept_wildcard_bot hqs hsyms d₀ back₀ front₀
  | succ hstep _ ih =>
    exact rt_step_bot hqs hsyms hstep (ih hhalt)

private theorem rt_oriented_sound (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms) :
    ∀ n : ℕ, ∀ c : RothTM.OrientedCfg Q Γ,
      AlgSubAnySteps (rtClassTableOfMode mode M qs syms) n
        (rtEncodeQuery c).1 (rtEncodeQuery c).2 →
      ∃ t c_end, M.OrientedStepsIn t c c_end ∧ c_end.state = M.halt ∧
        (mode = .wildcard → 3 * t + 3 ≤ n ∧ n ≤ 8 * t + 3) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hsub
    rcases rt_step_sound hqs hsyms hsub with ⟨hhalt, h3⟩ | ⟨c', k, m, hstep, hk, rfl, hsub'⟩
    · refine ⟨0, c, .zero c, hhalt, ?_⟩
      intro hmode
      have := h3 hmode
      omega
    · have hmlt : m < m + k := by rcases hk with rfl | rfl | rfl <;> omega
      obtain ⟨t, c_end, hsteps, hhalt, hbounds⟩ := ih m hmlt c' hsub'
      refine ⟨t + 1, c_end, .succ hstep hsteps, hhalt, ?_⟩
      intro hmode
      obtain ⟨hlo, hhi⟩ := hbounds hmode
      rcases hk with rfl | rfl | rfl <;> omega

/-- **Real-Time Completeness (Section 3, lines 384–469)**:
If `M` accepts input `w` in `t` steps, then `rtInitialQuery M w` is derivable under `Δ_M`
in `n` gradual algorithmic subtyping deductions with `3 * t + 3 ≤ n ≤ 8 * t + 3`
(at most **8** deductions per TM transition). -/
theorem rt_acceptsIn_steps (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {w : List Γ} {t : ℕ} (hacc : M.AcceptsIn t w) :
    ∃ n, 3 * t + 3 ≤ n ∧ n ≤ 8 * t + 3 ∧
      AlgSubAnySteps (rtClassTableOf M qs syms) n
        (rtInitialQuery M w).1 (rtInitialQuery M w).2 := by
  obtain ⟨c_end, hsteps, hhalt⟩ := (M.acceptsIn_iff_oriented t w).mp hacc
  exact rt_oriented_complete hqs hsyms hsteps hhalt

/-- **Real-Time Soundness (Section 3, lines 384–469)**:
If `rtInitialQuery M w` has a gradual algorithmic subtyping derivation of length `n` under
`Δ_M`, then `M` accepts `w` in some `t` steps satisfying `3 * t + 3 ≤ n ≤ 8 * t + 3`. -/
theorem rt_algSubAnySteps_acceptsIn (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {w : List Γ} {n : ℕ}
    (hsub : AlgSubAnySteps (rtClassTableOf M qs syms) n
      (rtInitialQuery M w).1 (rtInitialQuery M w).2) :
    ∃ t, M.AcceptsIn t w ∧ 3 * t + 3 ≤ n ∧ n ≤ 8 * t + 3 := by
  obtain ⟨t, c_end, hsteps, hhalt, hbounds⟩ :=
    rt_oriented_sound (mode := .wildcard) hqs hsyms n (RothTM.OrientedCfg.init M w) hsub
  obtain ⟨hlo, hhi⟩ := hbounds rfl
  exact ⟨t, (M.acceptsIn_iff_oriented t w).mpr ⟨c_end, hsteps, hhalt⟩, hlo, hhi⟩

/-- **Exact Real-Time Bounds on Every Derivation**: if `M` accepts `w` in `t` steps, then
every algorithmic subtyping derivation of `rtInitialQuery M w` has length `n` satisfying
`3 * t + 3 ≤ n ≤ 8 * t + 3`. -/
theorem rt_step_bounds_of_acceptsIn (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {w : List Γ} {t n : ℕ} (hacc : M.AcceptsIn t w)
    (hsub : AlgSubAnySteps (rtClassTableOf M qs syms) n
      (rtInitialQuery M w).1 (rtInitialQuery M w).2) :
    3 * t + 3 ≤ n ∧ n ≤ 8 * t + 3 := by
  obtain ⟨t', hacc', hlo, hhi⟩ := rt_algSubAnySteps_acceptsIn hqs hsyms hsub
  have ht : t = t' := M.acceptsIn_unique hacc hacc'
  subst ht
  exact ⟨hlo, hhi⟩

/-- **Soundness & Completeness (Gradual `Any` Subtyping)**:
`M` accepts `w` if and only if `rtInitialQuery M w` holds under `AlgSubAny (rtClassTableOf ...)`. -/
theorem rt_accepts_iff_algSubAny_of (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms) (w : List Γ) :
    M.Accepts w ↔
      AlgSubAny (rtClassTableOf M qs syms) (rtInitialQuery M w).1 (rtInitialQuery M w).2 := by
  rw [RothTM.accepts_iff, algSubAny_iff]
  constructor
  · rintro ⟨t, hacc⟩
    obtain ⟨n, _, _, hsub⟩ := rt_acceptsIn_steps hqs hsyms hacc
    exact ⟨n, hsub⟩
  · rintro ⟨n, hsub⟩
    obtain ⟨t, hacc, _, _⟩ := rt_algSubAnySteps_acceptsIn hqs hsyms hsub
    exact ⟨t, hacc⟩

/-- **Soundness & Completeness (Bottom-Type Algorithmic Subtyping)**:
`M` accepts `w` if and only if `rtInitialQuery M w` holds under `AlgSubBot (rtClassTableOf ...)`. -/
theorem rt_accepts_iff_algSubBot_of (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms) (w : List Γ) :
    M.Accepts w ↔
      AlgSubBot (rtClassTableOf M qs syms) (rtInitialQuery M w).1 (rtInitialQuery M w).2 := by
  constructor
  · intro hacc
    rcases (RothTM.accepts_iff ..).mp hacc with ⟨t, hacc⟩
    obtain ⟨c_end, hsteps, hhalt⟩ := (M.acceptsIn_iff_oriented t w).mp hacc
    exact rt_oriented_complete_bot hqs hsyms hsteps hhalt
  · intro hbot
    exact (rt_accepts_iff_algSubAny_of hqs hsyms w).mpr (algSubBot_to_algSubAny hbot)

/-- **Soundness & Completeness (Full Declarative Nominal Subtyping with Transitivity)**:
`M` accepts `w` if and only if `rtInitialQuery M w` holds under `DeclSub (rtClassTableOf ...)`. -/
theorem rt_accepts_iff_declSub_of (hqs_nd : qs.Nodup) (hqs : ∀ q, q ∈ qs)
    (hsyms_nd : syms.Nodup) (hsyms : ∀ a, a ∈ syms) (w : List Γ) :
    M.Accepts w ↔
      DeclSub (rtClassTableOf M qs syms) (rtInitialQuery M w).1 (rtInitialQuery M w).2 := by
  have hvalid := rtClassTableOfMode_isPythonValid .wildcard M hqs_nd hqs hsyms_nd hsyms
  have hnoinv := rtClassTableOfMode_noInvariant .wildcard M qs syms
  rw [rtClassTableOf_eq_mode, declSub_iff_algSubBot hvalid hnoinv]
  exact rt_accepts_iff_algSubBot_of hqs hsyms w

/-- **Rejection Soundness (Section 3, lines 463–464)**:
If `M` rejects `w` in `t` steps, then `rtInitialQuery M w` is underivable under `AlgSubAny`. -/
theorem rt_rejectsIn_not_algSubAny_of (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {w : List Γ} {t : ℕ} (hrej : M.RejectsIn t w) :
    ¬ AlgSubAny (rtClassTableOf M qs syms) (rtInitialQuery M w).1 (rtInitialQuery M w).2 := by
  rw [← rt_accepts_iff_algSubAny_of hqs hsyms w]
  exact M.not_accepts_of_rejectsIn hrej

/-! ## Wildcard-Free Variant (`HaltMode.pure`, Section 3, lines 470–472) -/

omit [DecidableEq Q] in
private theorem orientedStep_tape_len_le {c c' : RothTM.OrientedCfg Q Γ}
    (hstep : M.orientedStep c = some c') :
    c'.back.length + c'.front.length ≤ c.back.length + c.front.length + 1 := by
  rcases RothTM.orientedStep_cases hstep with
    ⟨_, _, _, _, _, _, _, rfl, rfl, _, _⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl, _, _⟩ |
    ⟨_, _, _, _, _, rfl, rfl, _, _⟩ |
    ⟨_, _, _, _, _, rfl, rfl, _, _⟩ <;>
  · simp only [List.length_cons, List.length_nil]; omega

private theorem rt_pure_oriented_complete (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {t : ℕ} {c c_end : RothTM.OrientedCfg Q Γ}
    (hsteps : M.OrientedStepsIn t c c_end) (hhalt : c_end.state = M.halt) :
    ∃ n ≤ 11 * t + 3 * (c.back.length + c.front.length) + 1,
      AlgSubPureSteps (rtPureClassTableOf M qs syms) n
        (rtEncodeQuery c).1 (rtEncodeQuery c).2 := by
  induction hsteps with
  | zero c₀ =>
    rcases c₀ with ⟨q₀, d₀, back₀, front₀⟩
    dsimp only at hhalt
    subst hhalt
    refine ⟨3 * front₀.length + 1, by dsimp only; omega,
      rt_accept_pure_steps hqs hsyms d₀ back₀ front₀⟩
  | @succ t' c₁ c₂ c₃ hstep _ ih =>
    obtain ⟨n, hnbd, hsub⟩ := ih hhalt
    obtain ⟨k, hk, hsub'⟩ := rt_pure_step_complete hqs hsyms hstep hsub
    have hlen := orientedStep_tape_len_le hstep
    refine ⟨n + k, ?_, hsub'⟩
    rcases hk with rfl | rfl | rfl <;> omega

/-- **Wildcard-Free Completeness & Complexity Preservation (Section 3, lines 470–472)**:
Removing `?` (`Any`) preserves asymptotic complexity: if `M` accepts `w` in `t` steps,
the wildcard-free subtyping query succeeds in at most `11 * t + 3 * |w| + 1` pure
subtyping deductions. -/
theorem rt_pure_acceptsIn_steps (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    {w : List Γ} {t : ℕ} (hacc : M.AcceptsIn t w) :
    ∃ n ≤ 11 * t + 3 * w.length + 1,
      AlgSubPureSteps (rtPureClassTableOf M qs syms) n
        (rtInitialQuery M w).1 (rtInitialQuery M w).2 := by
  obtain ⟨c_end, hsteps, hhalt⟩ := (M.acceptsIn_iff_oriented t w).mp hacc
  rw [rtInitialQuery_eq_encodeQuery]
  simpa [RothTM.OrientedCfg.init_back, RothTM.OrientedCfg.init_front] using
    rt_pure_oriented_complete hqs hsyms hsteps hhalt

/-- **Wildcard-Free Soundness & Completeness (`AlgSubPure`)**:
`M` accepts `w` if and only if `rtInitialQuery M w` holds under pure wildcard-free
algorithmic nominal subtyping `AlgSubPure (rtPureClassTableOf ...)`. -/
theorem rt_pure_accepts_iff_algSubPure_of (hqs : ∀ q, q ∈ qs) (hsyms : ∀ a, a ∈ syms)
    (w : List Γ) :
    M.Accepts w ↔
      AlgSubPure (rtPureClassTableOf M qs syms) (rtInitialQuery M w).1 (rtInitialQuery M w).2 := by
  rw [RothTM.accepts_iff, algSubPure_iff]
  constructor
  · rintro ⟨t, hacc⟩
    obtain ⟨n, _, hsub⟩ := rt_pure_acceptsIn_steps hqs hsyms hacc
    exact ⟨n, hsub⟩
  · rintro ⟨n, hsub⟩
    have hany := algSubPureSteps_to_algSubAnySteps hsub
    obtain ⟨t, c_end, hsteps, hhalt, _⟩ :=
      rt_oriented_sound (mode := .pure) hqs hsyms n (RothTM.OrientedCfg.init M w) hany
    exact ⟨t, (M.acceptsIn_iff_oriented t w).mpr ⟨c_end, hsteps, hhalt⟩⟩

/-- **Wildcard-Free Soundness & Completeness (`DeclSubPure` with Transitivity)**:
`M` accepts `w` if and only if `rtInitialQuery M w` holds under full declarative pure
nominal subtyping `DeclSubPure (rtPureClassTableOf ...)`. -/
theorem rt_pure_accepts_iff_declSubPure_of (hqs_nd : qs.Nodup) (hqs : ∀ q, q ∈ qs)
    (hsyms_nd : syms.Nodup) (hsyms : ∀ a, a ∈ syms) (w : List Γ) :
    M.Accepts w ↔
      DeclSubPure (rtPureClassTableOf M qs syms)
        (rtInitialQuery M w).1 (rtInitialQuery M w).2 := by
  have hvalid := rtClassTableOfMode_isPythonValid .pure M hqs_nd hqs hsyms_nd hsyms
  have hnoinv := rtClassTableOfMode_noInvariant .pure M qs syms
  have hwfΔ := rtPureClassTableOf_isWildcardFree M qs syms
  obtain ⟨hS, hT⟩ := rtInitialQuery_isWildcardFree M w
  rw [rtPureClassTableOf_eq_mode, declSubPure_iff_algSubPure hvalid hnoinv hwfΔ hS hT]
  exact rt_pure_accepts_iff_algSubPure_of hqs hsyms w

/-! ## Canonical `Fintype` Wrappers (`rtClassTable` and `rtPureClassTable`) -/

section Canonical

variable [Fintype Q] [Fintype Γ]

/-- Canonical real-time equivalence for `AlgSubAny (rtClassTable M)`. -/
theorem rt_accepts_iff_algSubAny (M : RothTM Q Γ) (w : List Γ) :
    M.Accepts w ↔ AlgSubAny (rtClassTable M) (rtInitialQuery M w).1 (rtInitialQuery M w).2 :=
  rt_accepts_iff_algSubAny_of
    (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) w

/-- Canonical real-time equivalence for `AlgSubBot (rtClassTable M)`. -/
theorem rt_accepts_iff_algSubBot (M : RothTM Q Γ) (w : List Γ) :
    M.Accepts w ↔ AlgSubBot (rtClassTable M) (rtInitialQuery M w).1 (rtInitialQuery M w).2 :=
  rt_accepts_iff_algSubBot_of
    (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) w

/-- Canonical real-time equivalence for declarative `DeclSub (rtClassTable M)` with
explicit transitivity. -/
theorem rt_accepts_iff_declSub (M : RothTM Q Γ) (w : List Γ) :
    M.Accepts w ↔ DeclSub (rtClassTable M) (rtInitialQuery M w).1 (rtInitialQuery M w).2 :=
  rt_accepts_iff_declSub_of
    (Finset.nodup_toList _) (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (Finset.nodup_toList _) (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) w

/-- Canonical real-time deduction bound: `M` accepts `w` in `t` steps implies a derivation
of `rtInitialQuery M w` in `n` deductions with `3 * t + 3 ≤ n ≤ 8 * t + 3`. -/
theorem rt_realtime_bound (M : RothTM Q Γ) {w : List Γ} {t : ℕ} (hacc : M.AcceptsIn t w) :
    ∃ n, 3 * t + 3 ≤ n ∧ n ≤ 8 * t + 3 ∧
      AlgSubAnySteps (rtClassTable M) n (rtInitialQuery M w).1 (rtInitialQuery M w).2 :=
  rt_acceptsIn_steps
    (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) hacc

/-- Canonical wildcard-free equivalence for `AlgSubPure (rtPureClassTable M)`. -/
theorem rt_pure_accepts_iff_algSubPure (M : RothTM Q Γ) (w : List Γ) :
    M.Accepts w ↔
      AlgSubPure (rtPureClassTable M) (rtInitialQuery M w).1 (rtInitialQuery M w).2 :=
  rt_pure_accepts_iff_algSubPure_of
    (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) w

/-- Canonical wildcard-free equivalence for declarative `DeclSubPure (rtPureClassTable M)`. -/
theorem rt_pure_accepts_iff_declSubPure (M : RothTM Q Γ) (w : List Γ) :
    M.Accepts w ↔
      DeclSubPure (rtPureClassTable M) (rtInitialQuery M w).1 (rtInitialQuery M w).2 :=
  rt_pure_accepts_iff_declSubPure_of
    (Finset.nodup_toList _) (fun q => Finset.mem_toList.mpr (Finset.mem_univ q))
    (Finset.nodup_toList _) (fun a => Finset.mem_toList.mpr (Finset.mem_univ a)) w

end Canonical

end Simulation

end Papers.arxiv_2208_14755
