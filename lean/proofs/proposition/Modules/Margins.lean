import Mathlib

open scoped BigOperators
namespace FourBD6Reverse

abbrev Basis := Fin 3 → Fin 2
abbrev Qubit := Fin 2 → ℂ

def word (a b c : Fin 2) : Basis := ![a,b,c]

def energy (v : Qubit) : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)

def bias (v : Qubit) : ℝ := Complex.normSq (v 0) - Complex.normSq (v 1)

structure Table (ψ : Basis → ℂ) (a b c : Qubit) : Prop where
  e000 : ψ (word 0 0 0) = a 0 * b 0 * c 0
  e001 : ψ (word 0 0 1) = a 1 * b 1 * c 1
  e010 : ψ (word 0 1 0) = a 0 * b 1 * c 0
  e011 : ψ (word 0 1 1) = a 0 * b 1 * c 1
  e100 : ψ (word 1 0 0) = -(a 1 * b 1 * c 0)
  e101 : ψ (word 1 0 1) = a 0 * b 0 * c 1
  e110 : ψ (word 1 1 0) = a 1 * b 0 * c 0
  e111 : ψ (word 1 1 1) = a 1 * b 0 * c 1

def middleMass (ψ : Basis → ℂ) (i : Fin 2) : ℝ :=
  ∑ x : Fin 2, ∑ y : Fin 2, Complex.normSq (ψ (word x i y))

def thirdProjection (ψ : Basis → ℂ) (v : Qubit) : ℝ :=
  ∑ x : Fin 2, ∑ y : Fin 2,
    Complex.normSq (star (v 0) * ψ (word x y 0) + star (v 1) * ψ (word x y 1))

theorem middle_mass_zero {ψ : Basis → ℂ} {a b c : Qubit} (h : Table ψ a b c)
    (ha : energy a = 1) (hb : energy b = 1) (hc : energy c = 1) :
    middleMass ψ 0 = (1 + bias a * bias b) / 2 := by
  simp only [middleMass, Fin.sum_univ_two, h.e000, h.e001, h.e100, h.e101,
    Complex.normSq_mul, Complex.normSq_neg, energy, bias] at *
  linear_combination
    (Complex.normSq (a 0) * Complex.normSq (b 0) +
      Complex.normSq (a 1) * Complex.normSq (b 1)) * hc +
    (Complex.normSq (b 0) + Complex.normSq (b 1)) * ha / 2 + hb / 2

private theorem normSq_plane_pair (x y : ℂ) (p q : ℝ) :
    Complex.normSq ((p : ℂ) * x + (q : ℂ) * y) +
      Complex.normSq (-(p : ℂ) * y + (q : ℂ) * x) =
      (p^2+q^2) * (Complex.normSq x + Complex.normSq y) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
  ring

private theorem mul_star_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  exact Complex.normSq_eq_conj_mul_self.symm

theorem third_projection_formula {ψ : Basis → ℂ} {a b c : Qubit} (h : Table ψ a b c)
    (ha : energy a = 1) (hb : energy b = 1) (hc : energy c = 1) :
    thirdProjection ψ c =
      1 - Complex.normSq (c 0) * Complex.normSq (c 1) * (1 + bias a * bias b) := by
  let p := Complex.normSq (c 0)
  let q := Complex.normSq (c 1)
  have hpq : p + q = 1 := hc
  have hpqC : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
  have hc0 : star (c 0) * c 0 = (p : ℂ) := mul_star_normSq _
  have hc1 : star (c 1) * c 1 = (q : ℂ) := mul_star_normSq _
  have mul₀ (z : ℂ) : star (c 0) * (z*c 0) = (p : ℂ)*z := by
    rw [← hc0]; ring
  have mul₁ (z : ℂ) : star (c 1) * (z*c 1) = (q : ℂ)*z := by
    rw [← hc1]; ring
  have mulNeg (z : ℂ) : star (c 0) * -(z*c 0) = -(p : ℂ)*z := by
    rw [mul_neg, mul₀, neg_mul]
  have same (z : ℂ) : (p : ℂ)*z + (q : ℂ)*z = z := by rw [← add_mul, hpqC, one_mul]
  have e :
      thirdProjection ψ c =
        (p^2+q^2) * (Complex.normSq (a 0 * b 0) + Complex.normSq (a 1 * b 1)) +
          Complex.normSq (a 0 * b 1) + Complex.normSq (a 1 * b 0) := by
    simp only [thirdProjection, Fin.sum_univ_two, h.e000,h.e001,h.e010,h.e011,
      h.e100,h.e101,h.e110,h.e111, mul₀,mul₁,mulNeg,same]
    rw [add_add_add_comm, ← add_assoc, normSq_plane_pair]
  rw [e]
  have hmatch : Complex.normSq (a 0 * b 0) + Complex.normSq (a 1 * b 1) =
      (1 + bias a * bias b) / 2 := by
    simp only [Complex.normSq_mul, bias, energy] at *
    linear_combination (Complex.normSq (b 0) + Complex.normSq (b 1))*ha/2+hb/2
  have hall : Complex.normSq (a 0 * b 0) + Complex.normSq (a 1 * b 1) +
      Complex.normSq (a 0 * b 1) + Complex.normSq (a 1 * b 0) = 1 := by
    simp only [Complex.normSq_mul, energy] at *
    linear_combination (Complex.normSq (b 0) + Complex.normSq (b 1))*ha+hb
  change _ = 1 - p*q*(1+bias a*bias b)
  have hsq : p^2+q^2 = 1 - 2*p*q := by linear_combination (p+q+1)*hpq
  rw [hsq]
  linear_combination hall - 2*p*q*hmatch

theorem projection_dichotomy {ψ : Basis → ℂ} {a b c : Qubit} (h : Table ψ a b c)
    (ha : energy a = 1) (hb : energy b = 1) (hc : energy c = 1) :
    2/3 ≤ middleMass ψ 0 ∨ 2/3 ≤ thirdProjection ψ c := by
  by_cases hd : 1/3 ≤ bias a * bias b
  · left
    rw [middle_mass_zero h ha hb hc]
    linarith
  · right
    rw [third_projection_formula h ha hb hc]
    have hpq : Complex.normSq (c 0) * Complex.normSq (c 1) ≤ 1/4 := by
      unfold energy at hc
      nlinarith [sq_nonneg (Complex.normSq (c 0) - Complex.normSq (c 1)),
        congrArg (· ^ 2) hc]
    have hprod : Complex.normSq (c 0) * Complex.normSq (c 1) *
        (1 + bias a * bias b) ≤ 1/3 := calc
      _ ≤ (Complex.normSq (c 0) * Complex.normSq (c 1)) * (4/3) :=
        mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      _ ≤ 1/4 * (4/3) := mul_le_mul_of_nonneg_right hpq (by norm_num)
      _ = _ := by norm_num
    linarith

end FourBD6Reverse
