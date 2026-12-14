import SlideGram

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
variable {ι G L : Type*} [Group G]

theorem corr_cap (u v : Test X) : |corr μ u v| ≤ 1 := by
  let f : Test X := ⟨fun x => u x * v x, u.meas.mul v.meas, fun x => by
    rw [abs_mul]
    simpa using mul_le_mul (u.bdd x) (v.bdd x) (abs_nonneg _) zero_le_one⟩
  exact f.mean_cap

/-- A uniform bound when large pair correlations have at most M
exceptional partners in each row. -/
theorem sparse_gram (I : Finset ι) (u : Test X) (v : ι → Test X)
    {δ : ℝ} (hd : 0 ≤ δ) (M : ℕ)
    (bad : ∀ i ∈ I, (I.filter (fun j => δ < |corr μ (v i) (v j)|)).card ≤ M) :
    (∑ i ∈ I, |corr μ u (v i)|)^2 ≤ (I.card:ℝ) * (I.card * δ + M) := by
  apply (absolute_gram I u v).trans
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i hi
  let g (j : ι) := |corr μ (v i) (v j)|
  calc
    (∑ j ∈ I, g j) ≤ ∑ j ∈ I, (δ + if δ < g j then (1:ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro j _
      split
      · have h : g j ≤ 1 := corr_cap _ _
        linarith
      · linarith
    _ = I.card * δ + ((I.filter (fun j => δ < g j)).card:ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      simp
    _ ≤ _ := add_le_add le_rfl (show ((I.filter (fun j => δ < g j)).card:ℝ) ≤ M by
      exact_mod_cast (show (I.filter (fun j => δ < g j)).card ≤ M from bad i hi))

/-- Pair mixing uniform on the family of marks under consideration.
The group element indexes the position, L indexes the mark. -/
def UniformPairs (μ : Measure X) (v : G → L → Test X) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ E : Finset G, ∀ g h : G, g * h⁻¹ ∉ E →
    ∀ i j : L, |corr μ (v g i) (v h j)| ≤ δ

omit [IsProbabilityMeasure μ] in
theorem UniformPairs.count {v : G → L → Test X} (hm : UniformPairs μ v)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ M : ℕ, ∀ (I : Finset ι) (g : ι → G), Set.InjOn g (↑I) → ∀ (t : ι → L) (i : ι),
      (I.filter (fun j => δ < |corr μ (v (g i) (t i)) (v (g j) (t j))|)).card ≤ M := by
  obtain ⟨E,hE⟩ := hm δ hd
  refine ⟨E.card,?_⟩
  intro I g gi t i
  refine Finset.card_le_card_of_injOn (fun j => g i * (g j)⁻¹) ?_ ?_
  · intro j hj
    obtain ⟨_,h⟩ := Finset.mem_filter.mp hj
    by_contra hn
    exact not_lt.mpr (hE (g i) (g j) hn (t i) (t j)) h
  · intro j hj k hk he
    exact gi (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hk).1
      (inv_injective (mul_left_cancel he))

/-- Averaging over the position of a trial. The bounded background u,
the positions and their labels can all depend on the size of the sample. -/
theorem uniform_trial_average {v : G → L → Test X} (hm : UniformPairs μ v)
    {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ (I : Finset ι), N ≤ I.card → ∀ (g : ι → G), Set.InjOn g (↑I) →
      ∀ (t : ι → L) (u : Test X),
        (∑ i ∈ I, |corr μ u (v (g i) (t i))|) / (I.card:ℝ) < ε := by
  let δ := ε^2 / 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨M,hM⟩ := hm.count (ι := ι) hd
  obtain ⟨N,hN⟩ := exists_nat_gt ((M:ℝ) / δ)
  refine ⟨N,?_⟩
  intro I hi g hg t u
  have hq : (M:ℝ) / δ < I.card := hN.trans_le (by exact_mod_cast hi)
  have hn : 0 < (I.card:ℝ) := lt_of_le_of_lt (by positivity) hq
  have hm' : (M:ℝ) < I.card * δ := (div_lt_iff₀ hd).mp hq
  have hb := sparse_gram I u (fun i => v (g i) (t i)) hd.le M
    (fun i _ => hM I g hg t i)
  have hb' := hb.trans_lt (mul_lt_mul_of_pos_left
    (add_lt_add_left hm' ((I.card:ℝ)*δ)) hn)
  rw [div_lt_iff₀ hn]
  have htwo : (I.card:ℝ) * (I.card * δ + I.card * δ) = (ε * I.card)^2 := by
    unfold δ
    ring
  rw [htwo] at hb'
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hb'

end Sliding

#print axioms Sliding.corr_cap
#print axioms Sliding.sparse_gram
#print axioms Sliding.UniformPairs.count
#print axioms Sliding.uniform_trial_average
