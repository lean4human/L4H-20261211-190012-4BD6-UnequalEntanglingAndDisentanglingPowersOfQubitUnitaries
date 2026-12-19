import Gate
import GHZ

open Matrix

namespace FourBD6Gate

noncomputable def half : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)

noncomputable def inputFactor : Fin 3 → Fin 2 → ℂ :=
  ![![1, 0], ![1, 0], ![half, half]]

noncomputable def input (x : Basis) : ℂ :=
  ∏ i, inputFactor i (x i)

private theorem half_normSq : Complex.normSq half = 1 / 2 := by
  simp only [half, Complex.normSq_ofReal]
  simpa [pow_two] using Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)

private theorem product_input_code (k : Fin 8) :
    input (code.symm k) = if k = 0 ∨ k = 1 then half else 0 := by
  fin_cases k <;>
    simp [input, inputFactor, code, decode, Fin.prod_univ_three]

theorem input_norm : (∑ x, Complex.normSq (input x)) = 1 := by
  rw [← code.symm.sum_comp (fun x => Complex.normSq (input x))]
  simp [product_input_code, Fin.sum_univ_succ, half_normSq]
  norm_num

private theorem zero_code : code.symm 0 = FourBD6.zeros := by
  funext i
  fin_cases i <;> rfl

private theorem one_code : code.symm 7 = FourBD6.ones := by
  funext i
  fin_cases i <;> rfl

private theorem ghz_code (k : Fin 8) :
    FourBD6.ghz (code.symm k) = if k = 0 ∨ k = 7 then half else 0 := by
  by_cases h : k = 0 ∨ k = 7
  · rcases h with rfl | rfl
    · rw [zero_code, FourBD6.ghz_zeros]
      simp [half]
    · rw [one_code, FourBD6.ghz_ones]
      simp [half]
  · rw [ite_eq_right h]
    exact FourBD6.ghz_of_ne
      (fun he => h (Or.inl (code.symm.injective (he.trans zero_code.symm))))
      (fun he => h (Or.inr (code.symm.injective (he.trans one_code.symm))))

theorem input_to_ghz : U *ᵥ input = FourBD6.ghz := by
  funext y
  obtain ⟨k, rfl⟩ := code.symm.surjective y
  rw [forward_apply, ghz_code, Equiv.apply_symm_apply, product_input_code]
  fin_cases k <;> simp [perm, sign]

end FourBD6Gate
