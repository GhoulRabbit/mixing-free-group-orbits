import SlideTree
import SlideDomains

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

theorem Test.domain_bound (f : Test X) (D : Set X) :
    |∫ x in D, f x ∂μ| ≤ μ.real D := by
  have h := norm_setIntegral_le_of_norm_le_const (f := f.val) (μ := μ) (C := 1)
    (measure_lt_top μ D) (fun x _ => by simpa using f.bdd x)
  simpa using h

theorem Letter.center_error (s : Letter μ) (f : Test X) :
    |s.center f - ∫ y, f y ∂μ| ≤ 2 * μ.real s.Bᶜ := by
  have add : μ.real s.B + μ.real s.Bᶜ = 1 := by
    simpa using measureReal_add_measureReal_compl (μ := μ) s.hm
  have eq : s.center f - (∫ y, f y ∂μ) =
      μ.real s.Bᶜ * s.center f - (∫ y in s.Bᶜ, f y ∂μ) := by
    rw [← integral_add_compl s.hm f.int, ← s.area f]
    linear_combination -(s.center f) * add
  rw [eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, two_mul]
  exact add_le_add (mul_le_of_le_one_right measureReal_nonneg (s.cap _))
    (f.domain_bound _)

/-- A newly introduced generator can be used for splitting, even if
its pinned set is small but nonempty. -/
theorem Tree.new_edge (a b : Tree μ) (s : Letter μ) (hp : s.p = 1) :
    |(Tree.link a [s] b).value - a.value*b.value| ≤ 4 * μ.real s.Bᶜ := by
  let u := a.cond
  let v := b.cond
  let z := s.center v
  have e : μ.real s.Aᶜ = μ.real s.Bᶜ := by
    rw [measureReal_compl s.ma, measureReal_compl s.hm, s.mass]
  have link : (Tree.link a [s] b).value = (∫ x in s.Aᶜ, u x * v (s.T x) ∂μ) +
      (∫ x in s.A, u x ∂μ) * z := by
    rw [Tree.trial_expansion, hp]
    unfold z Letter.center u v
    ring
  let c : Test X := ⟨fun x => v (s.T x),v.meas.comp s.T.measurable,fun x => v.bdd _⟩
  have h1 : |∫ x in s.Aᶜ, u x * v (s.T x) ∂μ| ≤ μ.real s.Bᶜ :=
    ((u.mul c).domain_bound (μ := μ) s.Aᶜ).trans e.le
  have h2 : |(∫ x in s.Aᶜ, u x ∂μ) * z| ≤ μ.real s.Bᶜ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (s.cap v)).trans
      ((u.domain_bound _).trans e.le)
  have h3 : |a.value * (z - b.value)| ≤ 2 * μ.real s.Bᶜ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) a.value_cap).trans (s.center_error v)
  have decomp : (Tree.link a [s] b).value - a.value*b.value =
      ((∫ x in s.Aᶜ, u x * v (s.T x) ∂μ) - (∫ x in s.Aᶜ, u x ∂μ)*z) +
      a.value * (z-b.value) := by
    have eq : a.value = (∫ x in s.A, u x ∂μ) + (∫ x in s.Aᶜ, u x ∂μ) :=
      (integral_add_compl s.ma u.int).symm
    rw [link, eq]
    ring
  rw [decomp]
  exact (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add h1 h2)) h3).trans (by linarith))

/-- A fixed finite chain of replacements of isolated trials, each of
which may use different adjacent paths and trees. -/
theorem Tree.telescope (κ : ℝ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
      [IsProbabilityMeasure μ] (z : ℕ → ℝ),
      (∀ i < m, ∃ (w : List (Letter μ)) (p : ℝ) (a b : Tree μ) (s t : Letter μ),
        0 < p ∧ p ≤ 1 ∧ Controls κ p η w ∧ M ≤ p*w.length ∧
        z i = (link a (s::w) b).value ∧ z (i+1) = (link a (t::w) b).value) →
        |z 0 - z m| < ε := by
  let d := ε / ((m:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨M,hM,h⟩ := isolated κ hκ hu η hη hd
  refine ⟨M,hM,?_⟩
  intro Y _ ν _ z hz
  have hb : ∀ n ≤ m, |z 0 - z n| ≤ n*d := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      obtain ⟨w,p,a,b,s,t,hp,hp1,hc,hl,hle,hri⟩ := hz n hn
      have hv := h w p hp hp1 hc hl a b s t
      rw [← hle, ← hri] at hv
      have hh := (abs_sub_le (z 0) (z n) (z (n+1))).trans
        (add_le_add (ih (Nat.le_of_succ_le hn)) hv.le)
      rw [Nat.cast_succ]
      linarith
  have he : ((m:ℝ)+1)*d = ε := mul_div_cancel₀ _ (by positivity)
  exact (hb m le_rfl).trans_lt (by linarith)

end Sliding

#print axioms Sliding.Test.domain_bound
#print axioms Sliding.Letter.center_error
#print axioms Sliding.Tree.new_edge
#print axioms Sliding.Tree.telescope
