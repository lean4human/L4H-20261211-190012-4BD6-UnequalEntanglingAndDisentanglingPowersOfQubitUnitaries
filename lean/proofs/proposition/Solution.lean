import Target
import Assembly

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  exact ⟨3, le_rfl, FourBD6Gate.U, FourBD6Gate.adjoint_mul,
    FourBD6Gate.mul_adjoint, FourBD6Gate.unequal_powers⟩
