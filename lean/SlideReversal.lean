import SlideCovariance

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
namespace Letter

def rev (s : Letter μ) : Letter μ where
  T := s.T.symm
  pres := MeasurePreserving.symm s.T s.pres
  B := s.A
  hm := s.ma
  pos := s.mass.symm ▸ s.pos
  p := s.p
  nn := s.nn
  ub := s.ub

omit [IsProbabilityMeasure μ] in
theorem reverse_A (s : Letter μ) : s.rev.A = s.B := by
  ext x
  simp [A, rev]

theorem transport_int (s : Letter μ) (f g : Test X) :
    Integrable (fun x => f x * g (s.T x)) μ := by
  refine basic_int (C := 1) (f.meas.mul (g.meas.comp s.T.measurable)) (fun x => ?_)
  rw [abs_mul]
  simpa using mul_le_mul (f.bdd x) (g.bdd (s.T x)) (abs_nonneg _) zero_le_one

/-- The third summand is exactly the effect of cutting this edge in a
rooted tree. The normalizing denominator is the mass of the target. -/
theorem edge_expansion (s : Letter μ) (f g : Test X) :
    (∫ x, f x * s.K g x ∂μ) =
      (∫ x in s.Aᶜ, f x * g (s.T x) ∂μ) +
      (1-s.p) * (∫ x in s.A, f x * g (s.T x) ∂μ) +
      s.p * (∫ x in s.A, f x ∂μ) * (∫ y in s.B, g y ∂μ) / μ.real s.B := by
  have act : (∫ x in s.A, f x * s.K g x ∂μ) = ∫ x in s.A,
      ((1-s.p)*(f x * g (s.T x)) + (s.p * s.center g)*f x) ∂μ := by
    apply setIntegral_congr_fun s.ma
    intro x hx
    dsimp only
    rw [s.active g hx]
    ring
  have pin : (∫ x in s.Aᶜ, f x * s.K g x ∂μ) = ∫ x in s.Aᶜ, f x * g (s.T x) ∂μ := by
    apply setIntegral_congr_fun s.ma.compl
    intro x hx
    dsimp only
    rw [s.pinned g hx]
  rw [← integral_add_compl s.ma (f.prod_int (s.K g)), act, pin,
    integral_add ((s.transport_int f g).const_mul _).integrableOn
      (f.int.const_mul _).integrableOn, integral_const_mul, integral_const_mul]
  unfold center
  ring

/-- Changing which endpoint is treated as parent leaves the integrated
two-sided test unchanged. -/
theorem reverse_edge (s : Letter μ) (f g : Test X) :
    (∫ x, f x * s.K g x ∂μ) = ∫ y, g y * s.rev.K f y ∂μ := by
  have a : ∀ C : Set X, (∫ y in C, g y * f (s.rev.T y) ∂μ) =
       ∫ x in s.T ⁻¹' C, f x * g (s.T x) ∂μ := by
    intro C
    rw [← s.pres.setIntegral_preimage_emb s.T.measurableEmbedding
      (fun y => g y * f (s.rev.T y)) C]
    simp [rev,mul_comm]
  rw [s.edge_expansion f g, s.rev.edge_expansion g f, s.reverse_A, a, a]
  change _ = (∫ x in s.Aᶜ, f x * g (s.T x) ∂μ) +
      (1-s.p) * (∫ x in s.A, f x * g (s.T x) ∂μ) +
      s.p * (∫ y in s.B, g y ∂μ) * (∫ x in s.A, f x ∂μ) / μ.real s.A
  rw [s.mass]
  ring

end Letter

theorem reverse_path (w : List (Letter μ)) (f g : Test X) :
    (∫ x, f x * run w g x ∂μ) = ∫ y, g y * run (w.reverse.map Letter.rev) f y ∂μ := by
  induction w generalizing f with
  | nil => simp [run, mul_comm]
  | cons s w ih =>
    rw [run, s.reverse_edge f _, List.reverse_cons, List.map_append, run_append]
    simp only [List.map_cons, List.map_nil, run]
    exact (integral_congr_ae (Eventually.of_forall (fun _ => mul_comm _ _))).trans
      (ih (s.rev.K f))

end Sliding

#print axioms Sliding.Letter.reverse_A
#print axioms Sliding.Letter.transport_int
#print axioms Sliding.Letter.edge_expansion
#print axioms Sliding.Letter.reverse_edge
#print axioms Sliding.reverse_path
