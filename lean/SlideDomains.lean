import SlideAverage

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {ι G L : Type*} [Group G]

structure Event (X : Type*) [MeasurableSpace X] where
  set : Set X
  meas : MeasurableSet set

open Classical in
def Event.ind (A : Event X) : Test X where
  val x := if x ∈ A.set then 1 else 0
  meas := Measurable.ite A.meas measurable_const measurable_const
  bdd x := by split <;> norm_num

def Event.demean (μ : Measure X) [IsProbabilityMeasure μ] (A : Event X) : Test X where
  val x := A.ind x - μ.real A.set
  meas := A.ind.meas.sub measurable_const
  bdd x := by
    have h0 : 0 ≤ μ.real A.set := measureReal_nonneg
    have h1 := mass_bound (μ := μ) A.set
    by_cases h : x ∈ A.set
    · simp only [ind, if_pos h]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · simp only [ind, if_neg h]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [IsProbabilityMeasure μ] in
theorem Event.freq (A : Event X) : (∫ x, A.ind x ∂μ) = μ.real A.set := by
  classical
  have h : ∀ x, A.ind x = A.set.indicator (fun _ => (1:ℝ)) x := by
    intro x
    simp [ind, Set.indicator]
  simp_rw [h]
  rw [integral_indicator A.meas, setIntegral_const, smul_eq_mul, mul_one]

omit [IsProbabilityMeasure μ] in
theorem Event.joint (A B : Event X) :
    (∫ x, A.ind x * B.ind x ∂μ) = μ.real (A.set ∩ B.set) := by
  let C : Event X := ⟨A.set ∩ B.set,A.meas.inter B.meas⟩
  rw [← show (∫ x, C.ind x ∂μ) = μ.real (A.set ∩ B.set) from C.freq]
  apply integral_congr_ae
  filter_upwards with x
  by_cases ha : x ∈ A.set <;> by_cases hb : x ∈ B.set <;> simp [ind, C, ha, hb]

theorem Event.cov (A B : Event X) :
    corr μ (A.demean μ) (B.demean μ) =
      μ.real (A.set ∩ B.set) - μ.real A.set * μ.real B.set := by
  have d : ∀ x, A.demean μ x * B.demean μ x =
      A.ind x * B.ind x - A.ind x * μ.real B.set -
        μ.real A.set * B.ind x + μ.real A.set * μ.real B.set := by
    intro x
    simp only [demean]
    ring
  have h : Integrable (fun x => A.ind x * B.ind x - A.ind x * μ.real B.set) μ :=
    (A.ind.prod_int (μ := μ) B.ind).sub (A.ind.int.mul_const (μ.real B.set))
  have h' : Integrable (fun x => A.ind x * B.ind x - A.ind x * μ.real B.set -
      μ.real A.set * B.ind x) μ := h.sub (B.ind.int.const_mul (μ.real A.set))
  unfold corr
  simp_rw [d]
  rw [integral_add h' (integrable_const _),integral_sub h (B.ind.int.const_mul _),
    integral_sub (A.ind.prod_int B.ind) (A.ind.int.mul_const _), integral_mul_const,
    integral_const_mul, A.joint B, A.freq, B.freq]
  simp

theorem Event.cov_bound (A B : Event X) :
    |corr μ (A.demean μ) (B.demean μ)| ≤ min (μ.real A.set) (μ.real B.set) := by
  rw [A.cov B]
  have h0 : 0 ≤ μ.real (A.set ∩ B.set) := measureReal_nonneg
  have h1 := measureReal_mono (μ := μ) (inter_subset_left (s := A.set) (t := B.set))
  have h2 := measureReal_mono (μ := μ) (inter_subset_right (s := A.set) (t := B.set))
  have h3 : 0 ≤ μ.real A.set * μ.real B.set :=
    mul_nonneg measureReal_nonneg measureReal_nonneg
  have h4 := mul_le_of_le_one_right (measureReal_nonneg (μ := μ) (s := A.set))
    (mass_bound (μ := μ) B.set)
  have h5 := mul_le_of_le_one_left (measureReal_nonneg (μ := μ) (s := B.set))
    (mass_bound (μ := μ) A.set)
  exact le_min (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Mixing for each fixed pair of translated events, with no uniformity
over the labels in the hypothesis. -/
def PairEvents (μ : Measure X) (A : G → L → Event X) : Prop :=
  ∀ (i j : L) (δ : ℝ), 0 < δ → ∃ E : Finset G, ∀ g h : G, g*h⁻¹ ∉ E →
    |μ.real ((A g i).set ∩ (A h j).set) -
      μ.real (A g i).set * μ.real (A h j).set| ≤ δ

/-- In countable rank the masses of the pinned domains vanish away from
finite sets of letters. This condition is automatic in finite rank. -/
def SmallTail (μ : Measure X) (A : G → L → Event X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ S : Finset L, ∀ i ∉ S, ∀ g, μ.real (A g i).set ≤ δ

theorem uniform_event_pairs {A : G → L → Event X}
    (hm : PairEvents μ A) (ht : SmallTail μ A) :
    UniformPairs μ (fun g i => (A g i).demean μ) := by
  classical
  intro δ hd
  obtain ⟨S,hS⟩ := ht δ hd
  choose E hE using fun (i j : L) => hm i j δ hd
  refine ⟨S.biUnion (fun i => S.biUnion (fun j => E i j)), ?_⟩
  intro g h hgh i j
  have hb := Event.cov_bound (μ := μ) (A g i) (A h j)
  by_cases hi : i ∈ S
  · by_cases hj : j ∈ S
    · have hh : g*h⁻¹ ∉ E i j := fun he => hgh
        (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_biUnion.mpr ⟨j,hj,he⟩⟩)
      rw [Event.cov]
      exact hE i j g h hh
    · exact hb.trans ((min_le_right _ _).trans (hS j hj h))
  · exact hb.trans ((min_le_left _ _).trans (hS i hi g))

/-- The moving test version of the trial-position average for actual
domain indicators. Complementing any centered indicator changes its sign. -/
theorem domain_trial_average {A : G → L → Event X}
    (hm : PairEvents μ A) (ht : SmallTail μ A) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (I : Finset ι), N ≤ I.card → ∀ (g : ι → G), Set.InjOn g (↑I) →
      ∀ (t : ι → L) (u : Test X),
        (∑ i ∈ I, |corr μ u ((A (g i) (t i)).demean μ)|) / (I.card:ℝ) < ε :=
  uniform_trial_average (uniform_event_pairs hm ht) he

end Sliding

#print axioms Sliding.Event.freq
#print axioms Sliding.Event.joint
#print axioms Sliding.Event.cov
#print axioms Sliding.Event.cov_bound
#print axioms Sliding.uniform_event_pairs
#print axioms Sliding.domain_trial_average
