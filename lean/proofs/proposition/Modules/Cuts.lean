import Margins
import Overlaps

open scoped BigOperators
namespace FourBD6Reverse

open FourBD6Overlap (Rest assemble project cutProbability)

private def middleRest : Rest 1 ≃ Fin 2 × Fin 2 where
  toFun r := (r ⟨0,by decide⟩, r ⟨2,by decide⟩)
  invFun p := fun j => if j.val = 0 then p.1 else p.2
  left_inv r := by
    funext j
    have hj : j.val ≠ 1 := by
      simpa only [Finset.mem_compl, Finset.mem_singleton] using j.property
    have he := (show ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 by decide) j.val hj
    rcases he with h|h
    · have heq : j = ⟨0,by decide⟩ := Subtype.ext h
      subst j
      rfl
    · have heq : j = ⟨2,by decide⟩ := Subtype.ext h
      subst j
      rfl
  right_inv p := rfl

private def thirdRest : Rest 2 ≃ Fin 2 × Fin 2 where
  toFun r := (r ⟨0,by decide⟩, r ⟨1,by decide⟩)
  invFun p := fun j => if j.val = 0 then p.1 else p.2
  left_inv r := by
    funext j
    have hj : j.val ≠ 2 := by
      simpa only [Finset.mem_compl, Finset.mem_singleton] using j.property
    have he := (show ∀ k : Fin 3, k ≠ 2 → k = 0 ∨ k = 1 by decide) j.val hj
    rcases he with h|h
    · have heq : j = ⟨0,by decide⟩ := Subtype.ext h
      subst j
      rfl
    · have heq : j = ⟨1,by decide⟩ := Subtype.ext h
      subst j
      rfl
  right_inv p := rfl

private theorem assemble_middle (a x b : Fin 2) :
    assemble 1 x (middleRest.symm (a,b)) = word a x b := by
  funext j
  fin_cases j <;> rfl

private theorem assemble_third (a b x : Fin 2) :
    assemble 2 x (thirdRest.symm (a,b)) = word a b x := by
  funext j
  fin_cases j <;> rfl

private def zeroVector : Qubit := ![1,0]

theorem middle_cut_zero (ψ : Basis → ℂ) :
    cutProbability 1 zeroVector ψ = middleMass ψ 0 := by
  unfold cutProbability middleMass
  rw [← Fintype.sum_prod_type (fun z : Fin 2 × Fin 2 =>
    Complex.normSq (ψ (word z.1 0 z.2)))]
  apply Fintype.sum_equiv middleRest
  intro r
  have h (x : Fin 2) : assemble 1 x r =
      word (middleRest r).1 x (middleRest r).2 := by
    rw [← assemble_middle, Equiv.symm_apply_apply]
  simp [project, Fin.sum_univ_two, zeroVector, h]

theorem third_cut (ψ : Basis → ℂ) (v : Qubit) :
    cutProbability 2 v ψ = thirdProjection ψ v := by
  unfold cutProbability thirdProjection
  rw [← Fintype.sum_prod_type (fun z : Fin 2 × Fin 2 =>
    Complex.normSq (star (v 0) * ψ (word z.1 z.2 0) +
      star (v 1) * ψ (word z.1 z.2 1)))]
  apply Fintype.sum_equiv thirdRest
  intro r
  have h (x : Fin 2) : assemble 2 x r =
      word (thirdRest r).1 (thirdRest r).2 x := by
    rw [← assemble_third, Equiv.symm_apply_apply]
  simp [project, Fin.sum_univ_two, h]

theorem exists_cut_of_table {ψ : Basis → ℂ} {a b c : Qubit} (ht : Table ψ a b c)
    (ha : energy a = 1) (hb : energy b = 1) (hc : energy c = 1) :
    ∃ i : Fin 3, ∃ q : Qubit, (∑ x, Complex.normSq (q x)) = 1 ∧
      2/3 ≤ cutProbability i q ψ := by
  rcases projection_dichotomy ht ha hb hc with hm | hs
  · exact ⟨1,zeroVector,by norm_num [zeroVector, Fin.sum_univ_two], middle_cut_zero ψ ▸ hm⟩
  · exact ⟨2,c,by simpa [Fin.sum_univ_two, energy] using hc, third_cut ψ c ▸ hs⟩

theorem normalize_product (ψ : Basis → ℂ)
    (hn : ∑ x, Complex.normSq (ψ x) = 1) (p : Fin 3 → Qubit)
    (hp : ∀ x : Basis, ψ x = ∏ i, p i (x i)) :
    ∃ u : Fin 3 → Qubit, (∀ i, energy (u i) = 1) ∧
      ∀ x : Basis, ψ x = ∏ i, u i (x i) := by
  have he : (∏ i, energy (p i)) = 1 := by
    have hsum : (∑ x : Basis, ∏ i, Complex.normSq (p i (x i))) = 1 := by
      simpa only [hp, map_prod] using hn
    rw [← Fintype.prod_sum (fun i j => Complex.normSq (p i j))] at hsum
    simpa only [Fin.sum_univ_two, energy] using hsum
  have hepos (i : Fin 3) : 0 < energy (p i) := by
    have hh : 0 ≤ energy (p i) :=
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    by_contra! h
    have hz : (∏ j, energy (p j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (le_antisymm h hh)
    rw [he] at hz
    exact one_ne_zero hz
  let d (i : Fin 3) : ℝ := Real.sqrt (energy (p i))
  have hd (i : Fin 3) : d i ^ 2 = energy (p i) := Real.sq_sqrt (hepos i).le
  let u (i : Fin 3) (j : Fin 2) : ℂ := p i j / (d i : ℂ)
  refine ⟨u,?_,?_⟩
  · intro i
    have hn : Complex.normSq (d i : ℂ) = energy (p i) := by
      rw [Complex.normSq_ofReal, ← pow_two, hd]
    simp only [u, energy, map_div₀, hn, ← add_div]
    change energy (p i) / energy (p i) = 1
    exact div_self (hepos i).ne'
  · have hs : (∏ i, d i) ^ 2 = 1 := by
      rw [← Finset.prod_pow]
      simp only [hd,he]
    have hnonneg : 0 ≤ ∏ i, d i := Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
    have hprod : (∏ i, d i) = 1 := by nlinarith
    have hprodC : (∏ i, (d i : ℂ)) = 1 := by exact_mod_cast hprod
    intro x
    rw [hp]
    simp [u, Finset.prod_div_distrib, hprodC]

end FourBD6Reverse
