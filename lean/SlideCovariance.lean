import SlideUniform

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
theorem Test.prod_int (u v : Test X) :
    Integrable (fun x => u x * v x) μ := by
  refine basic_int (C := 1) (u.meas.mul v.meas) (fun x => ?_)
  rw [abs_mul]
  simpa using mul_le_mul (u.bdd x) (v.bdd x) (abs_nonneg _) zero_le_one

theorem Test.mean_cap (v : Test X) : |∫ x, v x ∂μ| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · simpa using integral_mono (μ := μ) (integrable_const (-1:ℝ)) v.int
      (fun x => (abs_le.mp (v.bdd x)).1)
  · simpa using integral_mono (μ := μ) v.int (integrable_const (1:ℝ))
      (fun x => (abs_le.mp (v.bdd x)).2)

def centered (μ : Measure X) [IsProbabilityMeasure μ] (v : Test X) : Test X where
  val x := (v x - ∫ y, v y ∂μ)/2
  meas := (v.meas.sub measurable_const).div_const _
  bdd x := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have := (abs_sub (v x) (∫ y, v y ∂μ)).trans (add_le_add (v.bdd x) (v.mean_cap (μ := μ)))
    linarith

theorem centered_mean (v : Test X) : (∫ x, centered μ v x ∂μ) = 0 := by
  change (∫ x, (v x - ∫ y, v y ∂μ)/2 ∂μ) = 0
  simp [integral_div, integral_sub v.int (integrable_const _)]

theorem Letter.affine (s : Letter μ) (f g : Test X) (c : ℝ)
    (h : ∀ x, f x = 2*g x + c) (x : X) : s.K f x = 2*s.K g x + c := by
  have e : s.center f = 2*s.center g + c := by
    apply mul_left_cancel₀ s.pos.ne'
    rw [s.area f, show (∫ y in s.B, f y ∂μ) = ∫ y in s.B, (2*g y+c) ∂μ
      from setIntegral_congr_fun s.hm (fun y _ => h y),
      integral_add (g.int.const_mul 2).integrableOn (integrable_const c),
      integral_const_mul, setIntegral_const, smul_eq_mul, ← s.area g]
    ring
  by_cases hx : x ∈ s.A
  · rw [s.active f hx, s.active g hx, h, e]
    ring
  · rw [s.pinned f hx,s.pinned g hx,h]

theorem run_affine (w : List (Letter μ)) (v : Test X) (x : X) :
    run w v x = 2 * run w (centered μ v) x + ∫ y, v y ∂μ := by
  induction w generalizing x with
  | nil => simp [run, centered]; ring
  | cons s w ih => exact s.affine _ _ _ ih x

theorem correlation_identity (w : List (Letter μ)) (u v : Test X) :
    (∫ x, u x * run w v x ∂μ) - (∫ x, u x ∂μ)*(∫ x, v x ∂μ) =
      2 * (∫ x, u x * run w (centered μ v) x ∂μ) := by
  have eq : ∀ x, u x * run w v x =
      2 * (u x * run w (centered μ v) x) + u x * (∫ y, v y ∂μ) := by
    intro x
    rw [run_affine w v x]
    ring
  simp_rw [eq]
  rw [integral_add ((u.prod_int (run w (centered μ v))).const_mul 2)
    (u.int.mul_const _), integral_const_mul, integral_mul_const]
  ring

theorem scaled_corr (u f : Test X) (a : ℝ) :
    2*a*(∫ x, u x * f x ∂μ) ≤ a^2 + energy μ f := by
  have h := integral_mono (μ := μ) ((u.prod_int f).const_mul (2*a))
    ((integrable_const (a^2)).add f.sq_int)
    (fun x => show 2*a*(u x * f x) ≤ a^2 + (f x)^2 by
      have e : (u x)^2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (u.bdd x) 2
      nlinarith [sq_nonneg (a*u x - f x), mul_le_mul_of_nonneg_left e (sq_nonneg a)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (integrable_const _) f.sq_int, integral_const] at h
  simpa [energy] using h

theorem correlation_small (u f : Test X) {a : ℝ} (ha : 0 < a) (h : energy μ f < a^2) :
    |∫ x, u x * f x ∂μ| < a := by
  apply abs_lt.mpr
  constructor
  · apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith [scaled_corr (μ := μ) u f (-a)]
  · apply lt_of_mul_lt_mul_left _ ha.le
    nlinarith [scaled_corr (μ := μ) u f a]

/-- Decoupling two bounded observations at the ends of an arbitrary
controlled path. Both observations, the space and every kernel may vary
after choosing the threshold. -/
theorem uniform_decoupling (κ : ℝ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
      [IsProbabilityMeasure μ] (w : List (Letter μ)) (p : ℝ), 0 < p → p ≤ 1 →
      Controls κ p η w → M ≤ p*w.length → ∀ u v : Test X,
        |(∫ x, u x * run w v x ∂μ) - (∫ x, u x ∂μ)*(∫ x, v x ∂μ)| < ε := by
  obtain ⟨M,hM,h⟩ := uniform_forgetting κ hκ hu η hη
    (show 0 < (ε/2)^2 by positivity)
  refine ⟨M,hM,?_⟩
  intro Y _ ν _ w p hp hp1 hctrl hl u v
  have hsmall := h w p hp hp1 hctrl hl (centered ν v) (centered_mean _)
  have := correlation_small u _ (by positivity : 0 < ε/2) hsmall
  rw [correlation_identity,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

end Sliding

#print axioms Sliding.Test.prod_int
#print axioms Sliding.Test.mean_cap
#print axioms Sliding.centered_mean
#print axioms Sliding.Letter.affine
#print axioms Sliding.run_affine
#print axioms Sliding.correlation_identity
#print axioms Sliding.scaled_corr
#print axioms Sliding.correlation_small
#print axioms Sliding.uniform_decoupling
