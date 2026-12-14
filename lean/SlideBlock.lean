import SlidePath

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A deliberately coarse constant. No rate in the all-pinned tail is assumed. -/
def cost : ℕ → ℝ
  | 0 => 0
  | k+1 => 5 + 2*cost k

theorem cost_nonneg (k : ℕ) : 0 ≤ cost k := by
  induction k with
  | zero => exact le_rfl
  | succ k h => rw [cost]; positivity

theorem centers {s t : Letter μ} {κ : ℝ} (h : κ ≤ μ.real (s.B ∩ t.A))
    (g : Test X) :
    κ*(s.center (t.K g) - t.center g)^2 ≤ 2*(s.loss (t.K g) + t.loss g) := by
  exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans
    ((error_compare (μ := μ) (A := s.B) (B := t.A) (t.K g) (s.center (t.K g))
      (t.center g)).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (t.deviation g)) (by norm_num)))

theorem shift_step {s t : Letter μ} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : κ ≤ μ.real (s.B ∩ t.A)) (g : Test X) (U : Set X) :
    κ * error μ U (t.K g) (s.center (t.K g)) ≤
      2 * (κ * error μ U (t.K g) (t.center g)) +
      4 * (s.loss (t.K g) + t.loss g) := by
  have v := mul_le_mul_of_nonneg_left
    (error_change (μ := μ) U (t.K g) (s.center (t.K g)) (t.center g)) hκ
  have w := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mass_bound (μ := μ) U) (sq_nonneg (s.center (t.K g) - t.center g))) hκ
  linarith [centers h g]

/-- Error on the set that actually has a chance to refresh. -/
theorem exposed_bound {κ : ℝ} (hκ : 0 ≤ κ) (hu : κ ≤ 1) (w : List (Letter μ))
    (f : Test X) (s : Letter μ) (ho : overlap κ (s :: w)) :
    κ * error μ (exposed (s :: w)) (run (s :: w) f) (s.center (run w f))
      ≤ cost (s :: w).length * budget (s :: w) f := by
  induction w generalizing s with
  | nil =>
    have hs := s.deviation f
    have hv := s.loss_nn f
    have hb := error_nonneg (μ := μ) s.A (s.K f) (s.center f)
    simp only [exposed, preimage_empty, inter_empty, union_empty, run, List.length_cons,
      List.length_nil, cost, budget]
    linarith [mul_le_mul_of_nonneg_right hu hb]
  | cons t w ih =>
    have hm : κ ≤ μ.real (s.B ∩ t.A) := ho s (by simp) t (by simp)
    have ht := ih t (overlap_sub ho (fun _ hx => List.mem_cons_of_mem _ hx))
    have hx := mul_le_mul_of_nonneg_left
      (exposed_step s (run (t::w) f) (measurable_exposed (t::w))) hκ
    have hd := shift_step hκ hm (run w f) (exposed (t::w))
    have hz := mul_le_mul_of_nonneg_right hu (s.loss_nn (run (t::w) f))
    have hc := mul_nonneg (cost_nonneg (t::w).length) (s.loss_nn (run (t::w) f))
    rw [exposed, run, budget, List.length_cons, cost]
    rw [show run (t :: w) f = t.K (run w f) from rfl] at ht hx hz hc ⊢
    rw [budget] at ht ⊢
    linarith [budget_nn w f, t.loss_nn (run w f)]

/-- A block estimate valid for any chosen length, including a one-edge block. -/
theorem block_bound {κ : ℝ} (hκ : 0 ≤ κ) (hu : κ ≤ 1)
    (w : List (Letter μ)) (hw : w ≠ []) (ho : overlap κ w)
    (f : Test X) (hf : (∫ x, f x ∂μ) = 0)
    {a : ℝ} (ha : μ.real (exposed w)ᶜ ≤ a) :
    κ * (energy μ (run w f) - 4*a) ≤ cost w.length * budget w f := by
  cases w with
  | nil => contradiction
  | cons s w =>
    have h1 := full_error (μ := μ) (run (s::w) f)
      ((run_preserves _ _).trans hf) (measurable_exposed (s::w)) (s.cap (run w f))
    apply le_trans _ (exposed_bound hκ hu w f s ho)
    exact mul_le_mul_of_nonneg_left (by linarith) hκ

end Sliding

#print axioms Sliding.cost_nonneg
#print axioms Sliding.centers
#print axioms Sliding.shift_step
#print axioms Sliding.exposed_bound
#print axioms Sliding.block_bound
