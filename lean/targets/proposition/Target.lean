import Mathlib

def wishpool_target_prop : Prop :=
  ∃ N : ℕ, 3 ≤ N ∧
    let Basis := Fin N → Fin 2
    let FullySeparable := {ψ : Basis → ℂ //
      (∑ x, Complex.normSq (ψ x) = 1) ∧
        ∃ p : Fin N → Fin 2 → ℂ, ∀ x, ψ x = ∏ i, p i (x i)}
    let Biseparable := {φ : Basis → ℂ //
      (∑ x, Complex.normSq (φ x) = 1) ∧
        ∃ A : Finset (Fin N), A.Nonempty ∧ Aᶜ.Nonempty ∧
          ∃ a : (A → Fin 2) → ℂ, ∃ b : ((Aᶜ : Finset (Fin N)) → Fin 2) → ℂ,
            ∀ x, φ x = a (fun i => x i) * b (fun i => x i)}
    let G : (Basis → ℂ) → ℝ := fun ψ =>
      1 - (⨆ φ : Biseparable, Complex.normSq (dotProduct (star φ.1) ψ))
    let E : Matrix Basis Basis ℂ → ℝ := fun U =>
      ⨆ ψ : FullySeparable, G (U.mulVec ψ.1)
    ∃ U : Matrix Basis Basis ℂ,
      U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
        E U ≠ E U.conjTranspose
