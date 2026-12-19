import Cuts
import Gate

open scoped BigOperators Matrix

namespace FourBD6Reverse

theorem adjoint_table (ψ : Basis → ℂ) (p : Fin 3 → Qubit)
    (hp : ∀ x : Basis, ψ x = ∏ i, p i (x i)) :
    Table (FourBD6Gate.Uᴴ *ᵥ ψ) (p 0) (p 1) (p 2) := by
  have hψ (a b c : Fin 2) : ψ (word a b c) = p 0 a * p 1 b * p 2 c := by
    rw [hp, Fin.prod_univ_three]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [FourBD6Gate.adjoint_apply]
  · change 1 * ψ (word 0 0 0) = _
    rw [one_mul, hψ]
  · change 1 * ψ (word 1 1 1) = _
    rw [one_mul, hψ]
  · change 1 * ψ (word 0 1 0) = _
    rw [one_mul, hψ]
  · change 1 * ψ (word 0 1 1) = _
    rw [one_mul, hψ]
  · change (-1) * ψ (word 1 1 0) = _
    rw [neg_one_mul, hψ]
  · change 1 * ψ (word 0 0 1) = _
    rw [one_mul, hψ]
  · change 1 * ψ (word 1 0 0) = _
    rw [one_mul, hψ]
  · change 1 * ψ (word 1 0 1) = _
    rw [one_mul, hψ]

theorem adjoint_exists_cut (ψ : Basis → ℂ) (hn : ∑ x, Complex.normSq (ψ x) = 1)
    (hp : ∃ p : Fin 3 → Qubit, ∀ x : Basis, ψ x = ∏ i, p i (x i)) :
    ∃ i : Fin 3, ∃ q : Qubit, (∑ x, Complex.normSq (q x)) = 1 ∧
      2/3 ≤ FourBD6Overlap.cutProbability i q (FourBD6Gate.Uᴴ *ᵥ ψ) := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨u,hu,hψ⟩ := normalize_product ψ hn p hp
  exact exists_cut_of_table (adjoint_table ψ u hψ) (hu 0) (hu 1) (hu 2)

end FourBD6Reverse
