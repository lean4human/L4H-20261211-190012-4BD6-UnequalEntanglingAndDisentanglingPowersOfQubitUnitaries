import Forward
import Reverse

open Matrix

namespace FourBD6Gate

def FullySeparable := {ψ : Basis → ℂ //
  (∑ x, Complex.normSq (ψ x) = 1) ∧
    ∃ p : Fin 3 → Fin 2 → ℂ, ∀ x, ψ x = ∏ i, p i (x i)}

noncomputable def geometric (ψ : Basis → ℂ) : ℝ :=
  1 - ⨆ φ : FourBD6Overlap.Biseparable, Complex.normSq (dotProduct (star φ.1) ψ)

noncomputable def power (V : Matrix Basis Basis ℂ) : ℝ :=
  ⨆ ψ : FullySeparable, geometric (V *ᵥ ψ.1)

private noncomputable def productInput : FullySeparable :=
  ⟨input, input_norm, inputFactor, fun _ => rfl⟩

private theorem geometric_le_one (ψ : Basis → ℂ)
    (hψ : (∑ x, Complex.normSq (ψ x)) = 1) : geometric ψ ≤ 1 := by
  have hb : BddAbove (Set.range (fun φ : FourBD6Overlap.Biseparable =>
      Complex.normSq (dotProduct (star φ.1) ψ))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨φ, rfl⟩
    exact FourBD6Overlap.overlap_sq_le_one φ.property.1 hψ
  obtain ⟨φ⟩ := FourBD6.ghz_biseparable_nonempty
  have hnn : 0 ≤ ⨆ φ : FourBD6Overlap.Biseparable,
      Complex.normSq (dotProduct (star φ.1) ψ) :=
    (Complex.normSq_nonneg _).trans (le_ciSup hb φ)
  unfold geometric
  linarith

private theorem forward_normSq (ψ : Basis → ℂ) :
    (∑ x, Complex.normSq ((U *ᵥ ψ) x)) = ∑ x, Complex.normSq (ψ x) := by
  rw [← adjoint_normSq (U *ᵥ ψ), Matrix.mulVec_mulVec, adjoint_mul, Matrix.one_mulVec]

theorem forward_lower : 1 / 2 ≤ power U := by
  have hb : BddAbove (Set.range (fun φ : FullySeparable => geometric (U *ᵥ φ.1))) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨φ, rfl⟩
    apply geometric_le_one
    rw [forward_normSq]
    exact φ.property.1
  have h := le_ciSup hb productInput
  change geometric (U *ᵥ input) ≤ power U at h
  rw [input_to_ghz] at h
  exact FourBD6.ghz_geometric_entanglement_lower.trans h

theorem adjoint_upper : power Uᴴ ≤ 1 / 3 := by
  let : Nonempty FullySeparable := ⟨productInput⟩
  unfold power
  apply ciSup_le
  intro ψ
  obtain ⟨i, q, hq, hcut⟩ := FourBD6Reverse.adjoint_exists_cut ψ.1 ψ.property.1 ψ.property.2
  have hn : (∑ x, Complex.normSq ((Uᴴ *ᵥ ψ.1) x)) = 1 :=
    (adjoint_normSq ψ.1).trans ψ.property.1
  have hs := hcut.trans (FourBD6Overlap.cutProbability_le_iSup i q (Uᴴ *ᵥ ψ.1) hq hn)
  unfold geometric
  linarith

theorem unequal_powers : power U ≠ power Uᴴ := by
  intro he
  have h1 := forward_lower
  have h2 := adjoint_upper
  rw [he] at h1
  linarith

end FourBD6Gate
