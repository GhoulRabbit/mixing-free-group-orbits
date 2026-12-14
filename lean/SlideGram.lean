import SlideReversal

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {ι : Type*}

def corr (μ : Measure X) (u v : Test X) : ℝ := ∫ x, u x * v x ∂μ

def negTest (v : Test X) : Test X where
  val x := -v x
  meas := v.meas.neg
  bdd x := by simpa using v.bdd x

def orient (μ : Measure X) (u v : Test X) :=
  if 0 ≤ corr μ u v then v else negTest v

omit [IsProbabilityMeasure μ] in
theorem oriented (u v : Test X) : corr μ u (orient μ u v) = |corr μ u v| := by
  unfold orient
  split
  · exact (abs_of_nonneg ‹_›).symm
  · rw [abs_of_neg (lt_of_not_ge ‹_›)]
    simp [negTest, corr, integral_neg]

omit [IsProbabilityMeasure μ] in
theorem pair_oriented (u v w : Test X) :
    corr μ (orient μ u v) (orient μ u w) ≤ |corr μ v w| := by
  have h : |corr μ (orient μ u v) (orient μ u w)| = |corr μ v w| := by
    unfold orient
    split <;> split <;> simp [corr, negTest, integral_neg]
  exact (le_abs_self _).trans h.le

theorem signed_gram (I : Finset ι) (u : Test X) (v : ι → Test X) :
    (∑ i ∈ I, corr μ u (v i))^2 ≤ ∑ i ∈ I, ∑ j ∈ I, corr μ (v i) (v j) := by
  let a := ∑ i ∈ I, corr μ u (v i)
  let F (x : X) := ∑ i ∈ I, u x * v i x
  let H (x : X) := ∑ i ∈ I, ∑ j ∈ I, v i x * v j x
  have iF : Integrable F μ := integrable_finset_sum I fun i _ => u.prod_int (v i)
  have iH : Integrable H μ := integrable_finset_sum I fun i _ =>
    integrable_finset_sum I fun j _ => (v i).prod_int (v j)
  have f : (∫ x, F x ∂μ) = a :=
    integral_finset_sum I fun i _ => u.prod_int (v i)
  have hh : (∫ x, H x ∂μ) = ∑ i ∈ I, ∑ j ∈ I, corr μ (v i) (v j) := by
    unfold H corr
    rw [integral_finset_sum I (fun i _ => integrable_finset_sum I
      (fun j _ => (v i).prod_int (v j)))]
    exact Finset.sum_congr rfl fun i _ =>
      integral_finset_sum I (fun j _ => (v i).prod_int (v j))
  have point : ∀ x, 2*a*F x ≤ a^2 + H x := by
    intro x
    have e : (u x)^2 ≤ 1 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (u.bdd x) 2
    let V := ∑ i ∈ I, v i x
    have fe : F x = u x * V := (Finset.mul_sum _ _ _).symm
    have he : H x = V * V := by
      simp only [V, H, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [fe,he]
    nlinarith [sq_nonneg (a*u x - V), mul_le_mul_of_nonneg_left e (sq_nonneg a)]
  have ht := integral_mono ((iF.const_mul (2*a))) ((integrable_const (a^2)).add iH) point
  simp only [Pi.add_apply] at ht
  rw [integral_const_mul, integral_add (integrable_const _) iH, f, hh] at ht
  simp at ht
  change a^2 ≤ _
  linarith

/-- Uniformity over a moving background observation follows from
pairwise correlations of the translated domain indicators alone. -/
theorem absolute_gram (I : Finset ι) (u : Test X) (v : ι → Test X) :
    (∑ i ∈ I, |corr μ u (v i)|)^2 ≤ ∑ i ∈ I, ∑ j ∈ I, |corr μ (v i) (v j)| := by
  have h := signed_gram (μ := μ) I u (fun i => orient μ u (v i))
  simp only [oriented] at h
  exact h.trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pair_oriented u (v i) (v j))

end Sliding

#print axioms Sliding.oriented
#print axioms Sliding.pair_oriented
#print axioms Sliding.signed_gram
#print axioms Sliding.absolute_gram
