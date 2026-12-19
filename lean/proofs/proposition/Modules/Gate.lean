import Mathlib

open Matrix
open scoped BigOperators

namespace FourBD6Gate

abbrev Basis := Fin 3 → Fin 2

def encode (x : Basis) : Fin 8 :=
  ⟨4*(x 0).val + 2*(x 1).val + (x 2).val, by
    have h₀ := (x 0).isLt
    have h₁ := (x 1).isLt
    have h₂ := (x 2).isLt
    omega⟩

def decode (v : Fin 8) : Basis :=
  ![⟨v.val/4, by omega⟩, ⟨v.val/2%2, by omega⟩, ⟨v.val%2, by omega⟩]

def code : Basis ≃ Fin 8 where
  toFun := encode
  invFun := decode
  left_inv x := by
    funext i
    apply Fin.ext
    have h₀ := (x 0).isLt
    have h₁ := (x 1).isLt
    have h₂ := (x 2).isLt
    fin_cases i <;> simp [decode, encode] <;> omega
  right_inv v := by
    fin_cases v <;> rfl

def perm : Equiv.Perm (Fin 8) where
  toFun := ![0,7,2,3,6,1,4,5]
  invFun := ![0,5,2,3,6,7,4,1]
  left_inv v := by fin_cases v <;> rfl
  right_inv v := by fin_cases v <;> rfl

def sign (i : Fin 8) : ℂ := if i=4 then -1 else 1

private theorem star_sign (i : Fin 8) : star (sign i) = sign i := by
  by_cases h : i=4 <;> simp [sign,h]

private theorem sign_mul_sign (i : Fin 8) : sign i * sign i = 1 := by
  by_cases h : i=4 <;> simp [sign,h]

private theorem normSq_sign (i : Fin 8) : Complex.normSq (sign i) = 1 := by
  by_cases h : i=4 <;> simp [sign,h]

def U : Matrix Basis Basis ℂ :=
  Matrix.of fun y x => if code y = perm (code x) then sign (code x) else 0

theorem U_apply (y x : Basis) :
    U y x = if code y = perm (code x) then sign (code x) else 0 := rfl

theorem forward_apply (ψ : Basis → ℂ) (y : Basis) :
    (U *ᵥ ψ) y = sign (perm.symm (code y)) * ψ (code.symm (perm.symm (code y))) := by
  let x := code.symm (perm.symm (code y))
  have htest (z : Basis) : code y = perm (code z) ↔ z = x := by
    constructor
    · intro hz
      apply code.injective
      simpa [x] using congrArg perm.symm hz.symm
    · rintro rfl
      simp [x]
  simp only [Matrix.mulVec, dotProduct, U_apply, htest, ite_mul, zero_mul]
  simp [Finset.sum_ite_eq', x]

theorem adjoint_apply (ψ : Basis → ℂ) (x : Basis) :
    (Uᴴ *ᵥ ψ) x = sign (code x) * ψ (code.symm (perm (code x))) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U_apply,
    apply_ite, star_sign, star_zero, ite_mul, zero_mul]
  have htest (y : Basis) : code y = perm (code x) ↔ y = code.symm (perm (code x)) :=
    code.eq_symm_apply.symm
  simp only [htest, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem adjoint_mul : Uᴴ * U = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, adjoint_apply, forward_apply, Matrix.one_mulVec]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← mul_assoc, sign_mul_sign, one_mul]

theorem mul_adjoint : U * Uᴴ = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext x
  rw [← Matrix.mulVec_mulVec, forward_apply, adjoint_apply, Matrix.one_mulVec]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, ← mul_assoc, sign_mul_sign, one_mul]

theorem adjoint_normSq (ψ : Basis → ℂ) :
    (∑ x : Basis, Complex.normSq ((Uᴴ *ᵥ ψ) x)) = ∑ x : Basis, Complex.normSq (ψ x) := by
  simp only [adjoint_apply, Complex.normSq_mul, normSq_sign, one_mul]
  let e : Basis ≃ Basis := (code.trans perm).trans code.symm
  exact Equiv.sum_comp e (fun x => Complex.normSq (ψ x))

end FourBD6Gate
