import Mathlib

open scoped BigOperators InnerProductSpace

namespace FourBD6Overlap

abbrev Basis := Fin 3 → Fin 2
abbrev Rest (i : Fin 3) := ((({i} : Finset (Fin 3))ᶜ : Finset (Fin 3)) → Fin 2)

abbrev Biseparable := {φ : Basis → ℂ //
  (∑ x, Complex.normSq (φ x) = 1) ∧
    ∃ A : Finset (Fin 3), A.Nonempty ∧ Aᶜ.Nonempty ∧
      ∃ a : (A → Fin 2) → ℂ, ∃ b : ((Aᶜ : Finset (Fin 3)) → Fin 2) → ℂ,
        ∀ x, φ x = a (fun i => x i) * b (fun i => x i)}

def assemble (i : Fin 3) (x : Fin 2) (rest : Rest i) : Basis :=
  fun j => if h : j = i then x else rest ⟨j, by simpa using h⟩

@[simp] theorem assemble_same (i : Fin 3) (x : Fin 2) (r : Rest i) :
    assemble i x r i = x := by simp [assemble]

@[simp] theorem assemble_rest (i : Fin 3) (x : Fin 2) (r : Rest i)
    (j : (({i} : Finset (Fin 3))ᶜ : Finset (Fin 3))) :
    assemble i x r j = r j := by
  have hj : (j : Fin 3) ≠ i := by
    simpa only [Finset.mem_compl, Finset.mem_singleton] using j.property
  simp [assemble, hj]

def basisSplit (i : Fin 3) : Basis ≃ Fin 2 × Rest i where
  toFun ψ := (ψ i, fun j => ψ j)
  invFun p := assemble i p.1 p.2
  left_inv ψ := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [assemble, h]
  right_inv p := by
    apply Prod.ext
    · exact assemble_same i p.1 p.2
    · funext j
      exact assemble_rest i p.1 p.2 j

def project (i : Fin 3) (q : Fin 2 → ℂ) (ψ : Basis → ℂ) (rest : Rest i) : ℂ :=
  ∑ x : Fin 2, star (q x) * ψ (assemble i x rest)

def cutProbability (i : Fin 3) (q : Fin 2 → ℂ) (ψ : Basis → ℂ) : ℝ :=
  ∑ rest : Rest i, Complex.normSq (project i q ψ rest)

private def productState (i : Fin 3) (q : Fin 2 → ℂ) (r : Rest i → ℂ) :
    Basis → ℂ := fun x => q (x i) * r (fun j => x j)

private theorem normalized_productState (i : Fin 3) (q : Fin 2 → ℂ) (r : Rest i → ℂ)
    (hq : ∑ x, Complex.normSq (q x) = 1) (hr : ∑ x, Complex.normSq (r x) = 1) :
    ∑ x, Complex.normSq (productState i q r x) = 1 := by
  calc
    _ = ∑ p : Fin 2 × Rest i, Complex.normSq (q p.1 * r p.2) :=
      Fintype.sum_equiv (basisSplit i) _ _ (fun _ => rfl)
    _ = 1 := by
      simp only [Fintype.sum_prod_type, map_mul, ← Finset.mul_sum, hr, mul_one, hq]

private theorem productState_biseparable (i : Fin 3) (q : Fin 2 → ℂ) (r : Rest i → ℂ)
    (hq : ∑ x, Complex.normSq (q x) = 1) (hr : ∑ x, Complex.normSq (r x) = 1) :
    ∃ φ : Biseparable, φ.1 = productState i q r := by
  have hcomp : (({i} : Finset (Fin 3))ᶜ).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    decide
  exact ⟨⟨productState i q r, normalized_productState i q r hq hr,
    {i}, Finset.singleton_nonempty i, hcomp,
    fun x => q (x ⟨i, Finset.mem_singleton_self i⟩), r, fun _ => rfl⟩, rfl⟩

private theorem overlap_productState (i : Fin 3) (q : Fin 2 → ℂ)
    (r : Rest i → ℂ) (ψ : Basis → ℂ) :
    dotProduct (star (productState i q r)) ψ = ∑ z, star (r z) * project i q ψ z := by
  unfold dotProduct
  calc
    _ = ∑ p : Fin 2 × Rest i, star (q p.1 * r p.2) * ψ (assemble i p.1 p.2) := by
      apply Fintype.sum_equiv (basisSplit i)
      intro x
      change star (productState i q r x) * ψ x =
        star (q (x i) * r (fun j => x j)) * ψ ((basisSplit i).symm ((basisSplit i) x))
      rw [Equiv.symm_apply_apply]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      rw [project, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [star_mul, mul_assoc]

private theorem dotProduct_self_eq_normSq_sum {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    dotProduct (star v) v = (↑(∑ j, Complex.normSq (v j)) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact Complex.normSq_eq_conj_mul_self.symm

/-- Projection onto a unit vector of one qubit realizes its full probability
as the squared overlap of a normalized state separable across that cut. -/
theorem exists_biseparable_overlap_eq_cutProbability (i : Fin 3) (q : Fin 2 → ℂ)
    (ψ : Basis → ℂ) (hq : ∑ x, Complex.normSq (q x) = 1) :
    ∃ φ : Biseparable, Complex.normSq (dotProduct (star φ.1) ψ) = cutProbability i q ψ := by
  classical
  let p := cutProbability i q ψ
  let f := project i q ψ
  have hp₀ : 0 ≤ p := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  by_cases hz : p = 0
  · let z₀ : Rest i := fun _ => 0
    let r : Rest i → ℂ := fun z => if z = z₀ then 1 else 0
    have hr : (∑ x, Complex.normSq (r x)) = 1 := by simp [r, apply_ite]
    obtain ⟨φ, hφ⟩ := productState_biseparable i q r hq hr
    have hfz (z : Rest i) : f z = 0 := by
      apply Complex.normSq_eq_zero.mp
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hz z
        (Finset.mem_univ z)
    refine ⟨φ, ?_⟩
    rw [hφ, overlap_productState]
    change Complex.normSq (∑ z, star (r z) * f z) = p
    simp [hfz, hz]
  · let t : ℝ := Real.sqrt p
    let r : Rest i → ℂ := fun z => f z / (t : ℂ)
    have ht : 0 < t := Real.sqrt_pos.mpr (lt_of_le_of_ne hp₀ (Ne.symm hz))
    have htSq : t^2 = p := Real.sq_sqrt hp₀
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hr : (∑ z, Complex.normSq (r z)) = 1 := by
      simp only [r, Complex.normSq_div, ← Finset.sum_div, Complex.normSq_ofReal, ← pow_two]
      change p / t^2 = 1
      rw [htSq, div_self hz]
    obtain ⟨φ, hφ⟩ := productState_biseparable i q r hq hr
    have hoverlap : (∑ z, star (r z) * f z) = (t : ℂ) := by
      calc
        _ = (∑ z, star (f z) * f z) / (t : ℂ) := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro z _
          change star (f z / (t : ℂ)) * f z = _
          simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
          ring
        _ = (p : ℂ) / (t : ℂ) := dotProduct_self_eq_normSq_sum f ▸ rfl
        _ = (t : ℂ) := by
          apply (div_eq_iff htC).mpr
          exact_mod_cast (htSq.symm.trans (pow_two t))
    refine ⟨φ, ?_⟩
    rw [hφ, overlap_productState]
    change Complex.normSq (∑ z, star (r z) * f z) = p
    rw [hoverlap, Complex.normSq_ofReal, ← pow_two, htSq]

/-- Cauchy–Schwarz in the frozen amplitude convention. -/
theorem overlap_sq_le_one {ι : Type*} [Fintype ι] {φ ψ : ι → ℂ}
    (hφ : ∑ x, Complex.normSq (φ x) = 1) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    Complex.normSq (dotProduct (star φ) ψ) ≤ 1 := by
  let a : EuclideanSpace ℂ ι := WithLp.toLp 2 φ
  let b : EuclideanSpace ℂ ι := WithLp.toLp 2 ψ
  have ha : ‖a‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp_rw [← Complex.normSq_eq_norm_sq]
    change Real.sqrt (∑ x, Complex.normSq (φ x)) = 1
    rw [hφ, Real.sqrt_one]
  have hb : ‖b‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp_rw [← Complex.normSq_eq_norm_sq]
    change Real.sqrt (∑ x, Complex.normSq (ψ x)) = 1
    rw [hψ, Real.sqrt_one]
  have h := norm_inner_le_norm (𝕜 := ℂ) a b
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, ha, hb, one_mul] at h
  change ‖dotProduct (star φ) ψ‖ ≤ 1 at h
  rw [Complex.normSq_eq_norm_sq]
  simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr h

theorem cutProbability_le_iSup (i : Fin 3) (q : Fin 2 → ℂ) (ψ : Basis → ℂ)
    (hq : ∑ x, Complex.normSq (q x) = 1) (hψ : ∑ x, Complex.normSq (ψ x) = 1) :
    cutProbability i q ψ ≤ ⨆ φ : Biseparable, Complex.normSq (dotProduct (star φ.1) ψ) := by
  obtain ⟨φ, hφ⟩ := exists_biseparable_overlap_eq_cutProbability i q ψ hq
  rw [← hφ]
  exact le_ciSup ⟨1, Set.forall_mem_range.mpr fun z => overlap_sq_le_one z.2.1 hψ⟩ φ

end FourBD6Overlap
