import Mathlib

open scoped BigOperators

/-- The hub is none. In each petal the vertex with index 1 is opposite the hub. -/
def JahariAlikhaniSquareFriendship.graph (n : ℕ) :
    SimpleGraph (Option (Fin n × Fin 3)) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some (_, j) => j ≠ 1
    | some (_, j), none => j ≠ 1
    | some (i, j), some (k, l) =>
        i = k ∧ ((j = 1 ∧ l ≠ 1) ∨ (l = 1 ∧ j ≠ 1))
  symm.symm := by
    rintro (_ | ⟨i, j⟩) (_ | ⟨k, l⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.elim Or.inr Or.inl⟩
  loopless.irrefl := by
    rintro (_ | ⟨i, j⟩) h
    · exact h
    · exact h.2.elim (fun hj => hj.2 hj.1) (fun hj => hj.2 hj.1)

/-- Evaluate the domination polynomial by counting all dominating vertex subsets. -/
noncomputable def JahariAlikhaniSquareFriendship.dominationEval (n : ℕ) (x : ℝ) : ℝ := by
  classical
  let dominatingSets := Finset.univ.powerset.filter
    (fun S : Finset (Option (Fin n × Fin 3)) =>
      ∀ v, v ∈ S ∨ ∃ w ∈ S, (JahariAlikhaniSquareFriendship.graph n).Adj v w)
  exact ∑ S ∈ dominatingSets, x ^ S.card

/-- Jahari and Alikhani, arXiv:1501.05856v1, Conjecture 1. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, Odd n → ∀ x : ℝ, x ≠ 0 →
    JahariAlikhaniSquareFriendship.dominationEval n x ≠ 0
