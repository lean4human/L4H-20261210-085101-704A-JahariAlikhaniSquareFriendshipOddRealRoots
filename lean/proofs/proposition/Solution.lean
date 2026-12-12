-- trureturing-ref: 940169d0e189a9874fb5205ef4506118131a970f
import Target
import D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots

open D5.S3.Combinatorics.Graph.Domination.SquareFriendshipRoots

private theorem SquareFriendshipBridge.graph (n : ℕ) :
    JahariAlikhaniSquareFriendship.graph n = squareFriendship n := by
  ext u v
  rcases u with _ | ⟨i, a⟩ <;> rcases v with _ | ⟨j, b⟩ <;> rfl

private theorem SquareFriendshipBridge.eval (n : ℕ) (x : ℝ) :
    JahariAlikhaniSquareFriendship.dominationEval n x =
      (dominationPolynomial (squareFriendship n)).eval x := by
  classical
  unfold JahariAlikhaniSquareFriendship.dominationEval dominationPolynomial dominatingSets
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, Finset.mem_univ,
    true_and, Dominates,
    SquareFriendshipBridge.graph]
  constructor
  · intro h v
    rcases h v with hv | ⟨w, hw, hadj⟩
    · exact ⟨v, hv, Or.inl rfl⟩
    · exact ⟨w, hw, Or.inr hadj⟩
  · intro h v
    rcases h v with ⟨w, hw, rfl | hadj⟩
    · exact Or.inl hw
    · exact Or.inr ⟨w, hw, hadj⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn x hx
  rw [SquareFriendshipBridge.eval]
  exact mt (odd_real_root_iff_zero n hn x).1.mp hx
