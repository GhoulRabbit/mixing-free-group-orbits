import SlideReversal

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
def Test.mul (f g : Test X) : Test X where
  val x := f x * g x
  meas := f.meas.mul g.meas
  bdd x := by
    rw [abs_mul]
    simpa using mul_le_mul (f.bdd x) (g.bdd x) (abs_nonneg _) zero_le_one

/-- A tree is built by joining the roots of two trees by a path, keeping
the first root. The empty path means multiplying marks at one vertex. -/
inductive Tree (μ : Measure X) where
  | tip : Test X → Tree μ
  | link : Tree μ → List (Letter μ) → Tree μ → Tree μ

namespace Tree

def cond : Tree μ → Test X
  | tip f => f
  | link a w b => a.cond.mul (run w b.cond)

def value (a : Tree μ) := ∫ x, a.cond x ∂μ

theorem value_cap (a : Tree μ) : |a.value| ≤ 1 := a.cond.mean_cap

theorem path_formula (a b : Tree μ) (w : List (Letter μ)) :
    (link a w b).value = ∫ x, a.cond x * run w b.cond x ∂μ := rfl

theorem reroot (a b : Tree μ) (w : List (Letter μ)) :
    (link a w b).value = (link b (w.reverse.map Letter.rev) a).value :=
  reverse_path w a.cond b.cond

theorem trial_expansion (a b : Tree μ) (s : Letter μ) :
    (link a [s] b).value =
      (∫ x in s.Aᶜ, a.cond x * b.cond (s.T x) ∂μ) +
      (1-s.p) * (∫ x in s.A, a.cond x * b.cond (s.T x) ∂μ) +
      s.p * (∫ x in s.A, a.cond x ∂μ) * (∫ y in s.B, b.cond y ∂μ) / μ.real s.B :=
  s.edge_expansion a.cond b.cond

theorem pass_first (a b : Tree μ) (s : Letter μ) (w : List (Letter μ)) :
    (link a (s :: w) b).value = ∫ x, s.rev.K a.cond x * run w b.cond x ∂μ := by
  rw [path_formula, run, s.reverse_edge a.cond (run w b.cond)]
  exact integral_congr_ae (Eventually.of_forall (fun _ => mul_comm _ _))

/-- Splitting a tested tree along a controlled branch-free path. The
choice of both subtrees is made after the uniform threshold. -/
theorem split (κ : ℝ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
      [IsProbabilityMeasure μ] (w : List (Letter μ)) (p : ℝ), 0 < p → p ≤ 1 →
      Controls κ p η w → M ≤ p*w.length → ∀ a b : Tree μ,
        |(link a w b).value - a.value*b.value| < ε := by
  obtain ⟨M,hM,h⟩ := uniform_decoupling κ hκ hu η hη hε
  refine ⟨M,hM,?_⟩
  intro Y _ ν _ w p hp hp1 hc hl a b
  exact h w p hp hp1 hc hl a.cond b.cond

/-- A single arbitrary trial on the edge next to a sufficiently long
old path is removable, uniformly over both subtrees. -/
theorem isolated (κ : ℝ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
      [IsProbabilityMeasure μ] (w : List (Letter μ)) (p : ℝ), 0 < p → p ≤ 1 →
      Controls κ p η w → M ≤ p*w.length → ∀ (a b : Tree μ) (s t : Letter μ),
        |(link a (s::w) b).value - (link a (t::w) b).value| < ε := by
  obtain ⟨M,hM,h⟩ := uniform_decoupling κ hκ hu η hη (half_pos hε)
  refine ⟨M,hM,?_⟩
  intro Y _ ν _ w p hp hp1 hc hl a b s t
  have hs := h w p hp hp1 hc hl (s.rev.K a.cond) b.cond
  have ht := h w p hp hp1 hc hl (t.rev.K a.cond) b.cond
  rw [s.rev.preserve] at hs
  rw [t.rev.preserve] at ht
  rw [pass_first, pass_first]
  obtain ⟨hs1,hs2⟩ := abs_lt.mp hs
  obtain ⟨ht1,ht2⟩ := abs_lt.mp ht
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

end Tree

end Sliding

#print axioms Sliding.Tree.value_cap
#print axioms Sliding.Tree.path_formula
#print axioms Sliding.Tree.reroot
#print axioms Sliding.Tree.trial_expansion
#print axioms Sliding.Tree.pass_first
#print axioms Sliding.Tree.split
#print axioms Sliding.Tree.isolated
