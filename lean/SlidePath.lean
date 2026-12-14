import SlideKernel

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A path is listed in traversal order. The leftmost kernel acts last on
the terminal observation. -/
def run : List (Letter μ) → Test X → Test X
  | [], f => f
  | s :: w, f => s.K (run w f)

/-- Starting points that encounter an available off-line move. -/
def exposed : List (Letter μ) → Set X
  | [] => ∅
  | s :: w => s.A ∪ (s.Aᶜ ∩ s.T ⁻¹' exposed w)

def budget : List (Letter μ) → Test X → ℝ
  | [], _ => 0
  | s :: w, f => s.loss (run w f) + budget w f

def overlap (κ : ℝ) (w : List (Letter μ)) : Prop :=
  ∀ s ∈ w, ∀ t ∈ w, κ ≤ μ.real (s.B ∩ t.A)

omit [IsProbabilityMeasure μ] in
theorem overlap_sub {κ : ℝ} {w v : List (Letter μ)} (h : overlap κ w) (h' : v ⊆ w) :
    overlap κ v := fun s hs t ht => h s (h' hs) t (h' ht)

omit [IsProbabilityMeasure μ] in
theorem measurable_exposed (w : List (Letter μ)) : MeasurableSet (exposed w) := by
  induction w with
  | nil => exact MeasurableSet.empty
  | cons s w ih => exact s.ma.union (s.ma.compl.inter (ih.preimage s.T.measurable))

theorem run_append (u v : List (Letter μ)) (f : Test X) :
    run (u ++ v) f = run u (run v f) := by
  induction u with
  | nil => rfl
  | cons s w ih => simp [run, ih]

theorem run_preserves (w : List (Letter μ)) (f : Test X) :
    (∫ x, run w f x ∂μ) = ∫ x, f x ∂μ := by
  induction w with
  | nil => rfl
  | cons s w ih => exact (s.preserve _).trans ih

theorem run_decreases (w : List (Letter μ)) (f : Test X) :
    energy μ (run w f) ≤ energy μ f := by
  induction w with
  | nil => exact le_rfl
  | cons s w ih => exact (s.decreasing _).trans ih

theorem budget_nn (w : List (Letter μ)) (f : Test X) : 0 ≤ budget w f := by
  induction w with
  | nil => exact le_rfl
  | cons s w ih => exact add_nonneg (s.loss_nn _) ih

theorem budget_drop (w : List (Letter μ)) (f : Test X) {p : ℝ}
    (h : ∀ s ∈ w, p ≤ s.p) :
    p * budget w f ≤ energy μ f - energy μ (run w f) := by
  induction w with
  | nil => simp [run,budget]
  | cons s w ih =>
    rw [budget, mul_add, run]
    linarith [s.drop (run w f) (h s (by simp)),
      ih (fun t ht => h t (by simp [ht]))]

theorem exposed_step (s : Letter μ) (g : Test X) {D : Set X} (hD : MeasurableSet D) :
    error μ (s.A ∪ (s.Aᶜ ∩ s.T ⁻¹' D)) (s.K g) (s.center g) ≤
      s.loss g + error μ D g (s.center g) := by
  let U := s.Aᶜ ∩ s.T ⁻¹' D
  have hu : MeasurableSet U := s.ma.compl.inter (hD.preimage s.T.measurable)
  have hd : Disjoint s.A U := disjoint_compl_right.mono_right inter_subset_left
  have h1 : error μ U (s.K g) (s.center g) =
      ∫ x in U, (g (s.T x) - s.center g)^2 ∂μ := by
    apply setIntegral_congr_fun hu
    intro x hx
    dsimp only
    rw [s.pinned g hx.1]
  have h2 : (∫ x in U, (g (s.T x) - s.center g)^2 ∂μ) ≤ error μ D g (s.center g) := by
    unfold error
    rw [← s.pres.setIntegral_preimage_emb s.T.measurableEmbedding
      (fun x => (g x - s.center g)^2) D]
    have hi : Integrable (fun x => (g (s.T x) - s.center g)^2) μ :=
      (show Test X from ⟨fun x => g (s.T x), g.meas.comp s.T.measurable,
        fun x => g.bdd (s.T x)⟩).shift_int (s.center g)
    exact setIntegral_mono_set hi.integrableOn (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (fun _ hx => hx.2))
  have hx : error μ (s.A ∪ U) (s.K g) (s.center g) =
      error μ s.A (s.K g) (s.center g) + error μ U (s.K g) (s.center g) := by
    unfold error
    exact setIntegral_union hd hu (Test.shift_int _ _).integrableOn
      (Test.shift_int _ _).integrableOn
  exact hx.trans_le (add_le_add (s.deviation _) (h1.trans_le h2))

theorem full_error (g : Test X) (hf : (∫ x, g x ∂μ) = 0)
    {D : Set X} (hD : MeasurableSet D) {c : ℝ} (hc : |c| ≤ 1) :
    energy μ g ≤ error μ D g c + 4 * μ.real Dᶜ := by
  have h : error μ D g c + error μ Dᶜ g c = error μ univ g c := by
    unfold error
    rw [integral_add_compl hD (g.shift_int _), setIntegral_univ]
  exact (energy_le_error g hf c).trans (h.symm.trans_le (add_le_add le_rfl (err_cap Dᶜ g hc)))

theorem mass_bound (A : Set X) : μ.real A ≤ 1 := by
  simpa using measureReal_mono (μ := μ) (subset_univ A)

end Sliding

#print axioms Sliding.overlap_sub
#print axioms Sliding.measurable_exposed
#print axioms Sliding.run_append
#print axioms Sliding.run_preserves
#print axioms Sliding.run_decreases
#print axioms Sliding.budget_nn
#print axioms Sliding.budget_drop
#print axioms Sliding.exposed_step
#print axioms Sliding.full_error
#print axioms Sliding.mass_bound
