import Overlaps

namespace FourBD6

abbrev GHZBasis := Fin 3 → Fin 2

def zeros : GHZBasis := fun _ => 0
def ones : GHZBasis := fun _ => 1

theorem zeros_ne_ones : zeros ≠ ones := by
  intro h
  have hbit : (0 : Fin 2) = 1 := congrFun h 0
  omega

noncomputable def ghz (x : GHZBasis) : ℂ := by
  classical
  exact if x = zeros ∨ x = ones then ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) else 0

theorem ghz_zeros : ghz zeros = ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) := by
  simp only [ghz, true_or, ite_true]

theorem ghz_ones : ghz ones = ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) := by
  simp only [ghz, or_true, ite_true]

theorem ghz_of_ne {x : GHZBasis} (h₀ : x ≠ zeros) (h₁ : x ≠ ones) : ghz x = 0 := by
  simp only [ghz, h₀, h₁, or_self, ite_false]

private theorem two_coordinate_norm_le {ι : Type*} [Fintype ι]
    (f : ι → ℂ) {x y : ι} (hxy : x ≠ y) :
    Complex.normSq (f x) + Complex.normSq (f y) ≤ ∑ i, Complex.normSq (f i) := by
  classical
  calc
    _ = ∑ i ∈ ({x, y} : Finset ι), Complex.normSq (f i) := by simp [hxy]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Complex.normSq_nonneg _)

private theorem two_complex_cauchy (x₀ x₁ y₀ y₁ : ℂ) :
    Complex.normSq (x₀ * y₀ + x₁ * y₁) ≤
      (Complex.normSq x₀ + Complex.normSq x₁) *
      (Complex.normSq y₀ + Complex.normSq y₁) := by
  have h :
      Complex.normSq (x₀ * y₀ + x₁ * y₁) +
        Complex.normSq (x₀ * star y₁ - x₁ * star y₀) =
        (Complex.normSq x₀ + Complex.normSq x₁) *
          (Complex.normSq y₀ + Complex.normSq y₁) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  linarith only [h, Complex.normSq_nonneg (x₀ * star y₁ - x₁ * star y₀)]

private theorem ghz_overlap_formula (φ : GHZBasis → ℂ) :
    dotProduct (star φ) ghz =
      ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) * (star (φ zeros) + star (φ ones)) := by
  classical
  let c : ℂ := (Real.sqrt (1 / 2 : ℝ) : ℝ)
  calc
    _ = ∑ x, if x ∈ ({zeros, ones} : Finset GHZBasis) then star (φ x) * c else 0 := by
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro x _
      simp [ghz, c]
    _ = _ := by
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ : Finset GHZBasis).filter
          (fun x => x ∈ ({zeros, ones} : Finset GHZBasis)) = {zeros, ones} := by
        ext x
        simp
      rw [hfilter]
      rw [Finset.sum_insert (by simpa using zeros_ne_ones), Finset.sum_singleton]
      change star (φ zeros) * c + star (φ ones) * c = c * (star (φ zeros) + star (φ ones))
      ring

private theorem product_norm {ι α β : Type*} [Fintype ι] [Fintype α] [Fintype β]
    (e : ι ≃ α × β) (a : α → ℂ) (b : β → ℂ) :
    (∑ u, Complex.normSq (a u)) * (∑ v, Complex.normSq (b v)) =
      ∑ x, Complex.normSq (a (e x).1 * b (e x).2) := by
  rw [e.sum_comp (fun w => Complex.normSq (a w.1 * b w.2)), Fintype.sum_prod_type]
  simp only [Complex.normSq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Every normalized state factored across a nontrivial cut has squared GHZ overlap at most one half. -/
theorem ghz_overlap_le_half (φ : GHZBasis → ℂ)
    (hn : (∑ x, Complex.normSq (φ x)) = 1)
    (hb : ∃ A : Finset (Fin 3), A.Nonempty ∧ Aᶜ.Nonempty ∧
      ∃ a : (A → Fin 2) → ℂ, ∃ b : ((Aᶜ : Finset (Fin 3)) → Fin 2) → ℂ,
        ∀ x, φ x = a (fun i => x i) * b (fun i => x i)) :
    Complex.normSq (dotProduct (star φ) ghz) ≤ 1 / 2 := by
  classical
  rcases hb with ⟨A, hA, hAc, a, b, hab⟩
  let b' : ({i : Fin 3 // i ∉ A} → Fin 2) → ℂ :=
    fun y => b (fun i => y ⟨i, Finset.mem_compl.mp i.property⟩)
  let e := Equiv.piEquivPiSubtypeProd (fun i : Fin 3 => i ∈ A) (fun _ => Fin 2)
  let zeroA : A → Fin 2 := fun _ => 0
  let oneA : A → Fin 2 := fun _ => 1
  let zeroB : {i : Fin 3 // i ∉ A} → Fin 2 := fun _ => 0
  let oneB : {i : Fin 3 // i ∉ A} → Fin 2 := fun _ => 1
  have hsplit : ∀ x, φ x = a (e x).1 * b' (e x).2 := hab
  have hprod : (∑ u, Complex.normSq (a u)) * (∑ v, Complex.normSq (b' v)) = 1 := by
    apply (product_norm e a b').trans
    simpa only [hsplit] using hn
  have hzA : zeroA ≠ oneA := by
    obtain ⟨i, hi⟩ := hA
    intro h
    have hbit : (0 : Fin 2) = 1 := congrFun h ⟨i, hi⟩
    omega
  have hzB : zeroB ≠ oneB := by
    obtain ⟨i, hi⟩ := hAc
    intro h
    have hbit : (0 : Fin 2) = 1 := congrFun h ⟨i, Finset.mem_compl.mp hi⟩
    omega
  have hpairs :
      (Complex.normSq (a zeroA) + Complex.normSq (a oneA)) *
        (Complex.normSq (b' zeroB) + Complex.normSq (b' oneB)) ≤ 1 := by
    rw [← hprod]
    exact mul_le_mul (two_coordinate_norm_le a hzA) (two_coordinate_norm_le b' hzB)
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))
  have hcorners :
      Complex.normSq (star (φ zeros) + star (φ ones)) ≤ 1 := by
    have hc := two_complex_cauchy (a zeroA) (a oneA) (b' zeroB) (b' oneB)
    have hzero : φ zeros = a zeroA * b' zeroB := hab zeros
    have hone : φ ones = a oneA * b' oneB := hab ones
    rw [← star_add, Complex.star_def, Complex.normSq_conj, hzero, hone]
    exact hc.trans hpairs
  have hc : Complex.normSq ((Real.sqrt (1 / 2 : ℝ) : ℝ) : ℂ) = 1 / 2 := by
    rw [Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt (by norm_num)]
  rw [ghz_overlap_formula, Complex.normSq_mul, hc]
  linarith only [hcorners]

theorem ghz_biseparable_nonempty : Nonempty FourBD6Overlap.Biseparable := by
  classical
  let f : GHZBasis → ℂ := fun x => if x = zeros then 1 else 0
  let A : Finset (Fin 3) := {0}
  refine ⟨⟨f, ?_, A, ⟨0, by simp [A]⟩, ⟨1, by decide⟩,
    (fun u => if u = fun _ => 0 then 1 else 0),
    (fun v => if v = fun _ => 0 then 1 else 0), ?_⟩⟩
  · simp only [f, apply_ite Complex.normSq, Complex.normSq_one, Complex.normSq_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  · intro x
    by_cases h : x = zeros
    · subst x
      simp [f, zeros]
    · by_cases hA : (fun i : A => x i) = fun _ => 0 <;>
        by_cases hB : (fun i : (Aᶜ : Finset (Fin 3)) => x i) = fun _ => 0
      · exfalso
        apply h
        funext i
        by_cases hi : i ∈ A
        · exact congrFun hA ⟨i, hi⟩
        · exact congrFun hB ⟨i, Finset.mem_compl.mpr hi⟩
      · simp [f, h, hA, hB]
      · simp [f, h, hA, hB]
      · simp [f, h, hA, hB]

theorem ghz_geometric_entanglement_lower :
    (1 / 2 : ℝ) ≤ 1 - (⨆ φ : FourBD6Overlap.Biseparable, Complex.normSq (dotProduct (star φ.1) ghz)) := by
  have hoverlap :
      (⨆ φ : FourBD6Overlap.Biseparable, Complex.normSq (dotProduct (star φ.1) ghz)) ≤ 1 / 2 := by
    let _ := ghz_biseparable_nonempty
    apply ciSup_le
    intro φ
    exact ghz_overlap_le_half φ.1 φ.2.1 φ.2.2
  linarith only [hoverlap]

end FourBD6
