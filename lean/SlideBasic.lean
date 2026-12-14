import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A real-valued observation of absolute value at most one. -/
structure Test (X : Type*) [MeasurableSpace X] where
  val : X → ℝ
  meas : Measurable val
  bdd : ∀ x, |val x| ≤ 1

instance : CoeFun (Test X) (fun _ => X → ℝ) := ⟨Test.val⟩

theorem basic_int {f : X → ℝ} {C : ℝ} (h : Measurable f) (b : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' h.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using b x)

theorem Test.int (f : Test X) : Integrable f μ :=
  basic_int f.meas f.bdd

theorem Test.sq_int (f : Test X) : Integrable (fun x => (f x)^2) μ := by
  apply basic_int (C := 1) (f.meas.pow_const _)
  intro x
  rw [abs_pow]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (f.bdd x) 2

theorem Test.shift_int (f : Test X) (a : ℝ) : Integrable (fun x => (f x - a)^2) μ := by
  apply basic_int (C := (1 + |a|)^2) ((f.meas.sub measurable_const).pow_const _)
  intro x
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (f.bdd x) (le_refl |a|))) _

def energy (μ : Measure X) (f : Test X) := ∫ x, (f x)^2 ∂μ

def error (μ : Measure X) (A : Set X) (f : Test X) (c : ℝ) :=
  ∫ x in A, (f x - c)^2 ∂μ

omit [IsProbabilityMeasure μ] in
theorem error_nonneg (A : Set X) (f : Test X) (c : ℝ) :
    0 ≤ error μ A f c := integral_nonneg fun _ => sq_nonneg _

theorem error_mono {A B : Set X} (h : A ⊆ B) (f : Test X) (c : ℝ) :
    error μ A f c ≤ error μ B f c :=
  setIntegral_mono_set (f.shift_int c).integrableOn
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall h)

omit [IsProbabilityMeasure μ] in
theorem energy_nonneg (f : Test X) : 0 ≤ energy μ f := integral_nonneg fun _ => sq_nonneg _

theorem energy_le_one (f : Test X) : energy μ f ≤ 1 := by
  have := integral_mono (μ := μ) f.sq_int (integrable_const (1:ℝ))
    (fun x => by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (f.bdd x) 2)
  simpa [energy] using this

theorem error_expand (A : Set X) (f : Test X) (c : ℝ) :
    error μ A f c = (∫ x in A, (f x)^2 ∂μ) - 2*c*(∫ x in A, f x ∂μ) +
      μ.real A * c^2 := by
  have a : Integrable (fun x => (f x)^2 - 2*c*f x) μ :=
    f.sq_int.sub (f.int.const_mul _)
  unfold error
  simp_rw [show ∀ x, (f x - c)^2 = (f x)^2 - 2*c*f x + c^2 by intro x; ring]
  rw [integral_add a.integrableOn (integrable_const _),
    integral_sub f.sq_int.integrableOn (f.int.const_mul _).integrableOn,
    integral_const_mul, setIntegral_const, smul_eq_mul]

theorem energy_le_error (f : Test X) (hf : (∫ x, f x ∂μ) = 0) (c : ℝ) :
    energy μ f ≤ error μ univ f c := by
  rw [error_expand]
  simp only [energy, setIntegral_univ, hf, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg measureReal_nonneg (sq_nonneg _))

theorem error_change (A : Set X) (f : Test X) (a b : ℝ) :
    error μ A f a ≤ 2 * error μ A f b + 2 * μ.real A * (a - b)^2 := by
  have h := integral_mono (μ := μ.restrict A) (f.shift_int a).integrableOn
    (((f.shift_int b).const_mul 2).integrableOn.add (integrable_const (2*(a-b)^2)))
    (fun x => show (f x - a)^2 ≤ 2*(f x-b)^2 + 2*(a-b)^2 by
      nlinarith [sq_nonneg (f x - b + (a-b))])
  simp only [Pi.add_apply] at h
  rw [integral_add ((f.shift_int b).const_mul 2).integrableOn (integrable_const _),
    integral_const_mul, setIntegral_const, smul_eq_mul] at h
  unfold error
  linarith

theorem error_compare {A B : Set X} (f : Test X) (a b : ℝ) :
    μ.real (A ∩ B) * (a - b)^2 ≤ 2 * (error μ A f a + error μ B f b) := by
  let C := A ∩ B
  have h := integral_mono (μ := μ.restrict C) (integrable_const ((a-b)^2))
    (((f.shift_int a).integrableOn.add (f.shift_int b).integrableOn).const_mul 2)
    (fun x => show (a-b)^2 ≤ 2*((f x-a)^2+(f x-b)^2) by
      nlinarith [sq_nonneg (2*f x - a - b)])
  simp only [Pi.add_apply] at h
  rw [integral_const_mul, integral_add (f.shift_int a).integrableOn
    (f.shift_int b).integrableOn, setIntegral_const, smul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add
    (error_mono inter_subset_left f a) (error_mono inter_subset_right f b)) (by norm_num))

theorem err_cap (A : Set X) (f : Test X) {c : ℝ} (hc : |c| ≤ 1) :
    error μ A f c ≤ 4 * μ.real A := by
  have h := integral_mono (μ := μ.restrict A) (f.shift_int c).integrableOn
    (integrable_const (4:ℝ)) (fun x => show (f x - c)^2 ≤ 4 by
      have b := (abs_sub (f x) c).trans (add_le_add (f.bdd x) hc)
      simpa [sq_abs] using (show |f x - c|^2 ≤ 4 by
        nlinarith [abs_nonneg (f x - c)]))
  rw [setIntegral_const, smul_eq_mul, mul_comm] at h
  exact h

end Sliding

#print axioms Sliding.basic_int
#print axioms Sliding.Test.int
#print axioms Sliding.Test.sq_int
#print axioms Sliding.Test.shift_int
#print axioms Sliding.error_nonneg
#print axioms Sliding.error_mono
#print axioms Sliding.energy_nonneg
#print axioms Sliding.energy_le_one
#print axioms Sliding.error_expand
#print axioms Sliding.energy_le_error
#print axioms Sliding.error_change
#print axioms Sliding.error_compare
#print axioms Sliding.err_cap
