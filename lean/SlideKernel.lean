import SlideBasic
import Mathlib.Tactic.LinearCombination

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A single letter. B is the target set on which fresh sampling is allowed,
A is its preimage. The deterministic bijection is used on the pinned part. -/
structure Letter (μ : Measure X) where
  T : X ≃ᵐ X
  pres : MeasurePreserving T μ μ
  B : Set X
  hm : MeasurableSet B
  pos : 0 < μ.real B
  p : ℝ
  nn : 0 ≤ p
  ub : p ≤ 1

namespace Letter

variable (s : Letter μ) (f : Test X)

def A := s.T ⁻¹' s.B

omit [IsProbabilityMeasure μ] in
theorem ma : MeasurableSet s.A := s.hm.preimage s.T.measurable

omit [IsProbabilityMeasure μ] in
theorem mass : μ.real s.A = μ.real s.B :=
  s.pres.measureReal_preimage s.hm.nullMeasurableSet

def center (s : Letter μ) (f : Test X) : ℝ := (∫ y in s.B, f y ∂μ) / μ.real s.B

omit [IsProbabilityMeasure μ] in
theorem area : μ.real s.B * s.center f = ∫ y in s.B, f y ∂μ :=
  mul_div_cancel₀ _ s.pos.ne'

theorem cap : |s.center f| ≤ 1 := by
  have h := integral_mono (μ := μ.restrict s.B) f.int.integrableOn (integrable_const (1:ℝ))
    fun x => (abs_le.mp (f.bdd x)).2
  have k := integral_mono (μ := μ.restrict s.B) (integrable_const (-1:ℝ)) f.int.integrableOn
    fun x => (abs_le.mp (f.bdd x)).1
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  rw [setIntegral_const, smul_eq_mul, mul_neg, mul_one] at k
  exact abs_le.mpr ⟨(le_div_iff₀ s.pos).mpr (by simpa using k),
    (div_le_iff₀ s.pos).mpr (by simpa using h)⟩

open Classical in
def K (s : Letter μ) (f : Test X) : Test X where
  val x := if x ∈ s.A then (1-s.p)*f (s.T x) + s.p*s.center f else f (s.T x)
  meas := Measurable.ite s.ma (((f.meas.comp s.T.measurable).const_mul _).add
    measurable_const) (f.meas.comp s.T.measurable)
  bdd x := by
    split
    · apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg s.nn, abs_of_nonneg (sub_nonneg.mpr s.ub)]
      linarith [mul_le_mul_of_nonneg_left (f.bdd (s.T x)) (sub_nonneg.mpr s.ub),
        mul_le_mul_of_nonneg_left (s.cap f) s.nn]
    · exact f.bdd _

theorem active {x : X} (hx : x ∈ s.A) :
    s.K f x = (1-s.p)*f (s.T x) + s.p*s.center f := by
  simp [K, hx]

theorem pinned {x : X} (hx : x ∉ s.A) : s.K f x = f (s.T x) := by
  simp [K, hx]

omit [IsProbabilityMeasure μ] in
theorem on_A (g : X → ℝ) : (∫ x in s.A, g (s.T x) ∂μ) = ∫ y in s.B, g y ∂μ :=
  s.pres.setIntegral_preimage_emb s.T.measurableEmbedding g s.B

theorem on_pins (g : ℝ → ℝ) :
    (∫ x in s.Aᶜ, g (s.K f x) ∂μ) = ∫ y in s.Bᶜ, g (f y) ∂μ := by
  refine Eq.trans ?_ (s.pres.setIntegral_preimage_emb s.T.measurableEmbedding
    (fun y => g (f y)) s.Bᶜ)
  apply setIntegral_congr_fun s.ma.compl
  exact fun x hx => congrArg g (s.pinned f hx)

theorem preserve_A :
    (∫ x in s.A, s.K f x ∂μ) = ∫ y in s.B, f y ∂μ := by
  have i : Integrable (fun x => f (s.T x)) μ := basic_int
    (f.meas.comp s.T.measurable) (fun x => f.bdd _)
  have eq : (∫ x in s.A, s.K f x ∂μ) =
      ∫ x in s.A, ((1-s.p)*f (s.T x) + s.p*s.center f) ∂μ := by
    apply setIntegral_congr_fun s.ma
    intro x hx
    exact s.active f hx
  rw [eq, integral_add (i.const_mul _).integrableOn (integrable_const _),
    integral_const_mul, s.on_A f.val, setIntegral_const, smul_eq_mul, s.mass,
    ← s.area f]
  ring

theorem preserve : (∫ x, s.K f x ∂μ) = ∫ y, f y ∂μ := by
  rw [← integral_add_compl s.ma (s.K f).int, ← integral_add_compl s.hm f.int,
    s.preserve_A f, s.on_pins f (fun z => z)]

def loss (s : Letter μ) (f : Test X) := error μ s.B f (s.center f)

omit [IsProbabilityMeasure μ] in
theorem loss_nn : 0 ≤ s.loss f := error_nonneg _ _ _

theorem contracted : error μ s.A (s.K f) (s.center f) = (1-s.p)^2 * s.loss f := by
  unfold loss error
  rw [← s.on_A (fun x => (f x - s.center f)^2), ← integral_const_mul]
  apply setIntegral_congr_fun s.ma
  intro x hx
  dsimp only
  rw [s.active f hx]
  ring

theorem deviation : error μ s.A (s.K f) (s.center f) ≤ s.loss f := by
  rw [s.contracted f]
  exact mul_le_of_le_one_left (s.loss_nn f) (by nlinarith [s.ub,s.nn])

theorem exact_drop : energy μ f - energy μ (s.K f) =
    s.p*(2-s.p)*s.loss f := by
  have h := error_expand (μ := μ) s.A (s.K f) (s.center f)
  rw [s.contracted f, s.preserve_A f,s.mass] at h
  have k : s.loss f = _ := error_expand (μ := μ) s.B f (s.center f)
  unfold energy
  rw [← integral_add_compl s.hm f.sq_int, ← integral_add_compl s.ma (s.K f).sq_int,
    s.on_pins f (fun z => z^2)]
  linear_combination h - k

theorem drop {p : ℝ} (h : p ≤ s.p) : p * s.loss f ≤ energy μ f - energy μ (s.K f) := by
  rw [s.exact_drop f]
  exact mul_le_mul_of_nonneg_right (by nlinarith [s.nn,s.ub]) (s.loss_nn f)

theorem decreasing : energy μ (s.K f) ≤ energy μ f := by
  exact sub_nonneg.mp (by simpa using s.drop f s.nn)

end Letter

end Sliding

#print axioms Sliding.Letter.ma
#print axioms Sliding.Letter.mass
#print axioms Sliding.Letter.area
#print axioms Sliding.Letter.cap
#print axioms Sliding.Letter.active
#print axioms Sliding.Letter.pinned
#print axioms Sliding.Letter.on_A
#print axioms Sliding.Letter.on_pins
#print axioms Sliding.Letter.preserve_A
#print axioms Sliding.Letter.preserve
#print axioms Sliding.Letter.loss_nn
#print axioms Sliding.Letter.contracted
#print axioms Sliding.Letter.deviation
#print axioms Sliding.Letter.exact_drop
#print axioms Sliding.Letter.drop
#print axioms Sliding.Letter.decreasing
