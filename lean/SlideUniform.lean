import SlideBlock

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace Sliding

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- The hypotheses on a word are checked only on that word and its contiguous
subwords. In particular there is no hypothesis on powers of a single letter. -/
structure Controls (κ p : ℝ) (η : ℕ → ℝ) (w : List (Letter μ)) : Prop where
  lower : ∀ s ∈ w, p ≤ s.p
  common : overlap κ w
  pinned : ∀ u v z, w = u ++ v ++ z → μ.real (exposed v)ᶜ ≤ η v.length

omit [IsProbabilityMeasure μ] in
theorem Controls.tail {κ p : ℝ} {η : ℕ → ℝ} {u v : List (Letter μ)}
    (h : Controls κ p η (u ++ v)) : Controls κ p η v where
  lower t ht := h.lower t (List.mem_append_right u ht)
  common := overlap_sub h.common (fun _ ht => List.mem_append_right u ht)
  pinned a b c he := h.pinned (u ++ a) b c (by simp only [he,List.append_assoc])

/-- Apply the energy estimate on all disjoint blocks, allowing an
arbitrary residual path. The resulting inequality is uniform in the maps. -/
theorem blocks {p κ : ℝ} {η : ℕ → ℝ} (hp : 0 ≤ p) (hκ : 0 ≤ κ) (hu : κ ≤ 1)
    (k : ℕ) (hk : 0 < k) (n : ℕ) (w : List (Letter μ)) (hlen : n*k ≤ w.length)
    (h : Controls κ p η w) (f : Test X) (hf : (∫ x, f x ∂μ) = 0) :
    n * p * κ * (energy μ (run w f) - 4 * η k) ≤
      cost k * (energy μ f - energy μ (run w f)) := by
  induction n generalizing w with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (cost_nonneg _) (sub_nonneg.mpr (run_decreases _ _))
  | succ n ih =>
    rw [Nat.succ_mul] at hlen
    let u := w.take k
    let v := w.drop k
    have he : w = u ++ v := (List.take_append_drop k w).symm
    have hk' : u.length = k := by
      rw [show u = w.take k from rfl, List.length_take, Nat.min_eq_left (by omega)]
    have hv : n*k ≤ v.length := by
      rw [he,List.length_append,hk'] at hlen
      omega
    have hq : Controls κ p η (u ++ v) := he ▸ h
    have hx := hq.pinned [] u v (by simp)
    have ha := overlap_sub hq.common (v := u) (fun _ ht => List.mem_append_left _ ht)
    have hn : u ≠ [] := by intro e; simp [e] at hk'; omega
    have hb := block_bound hκ hu u hn ha (run v f) ((run_preserves _ _).trans hf) hx
    rw [hk'] at hb
    have hd := budget_drop u (run v f) (p := p)
      (fun t ht => hq.lower t (List.mem_append_left v ht))
    have ht := ih v hv hq.tail
    have hmon := mul_le_mul_of_nonneg_left
      (sub_le_sub_right (run_decreases u (run v f)) (4*η k))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp) hκ)
    rw [he,run_append,Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left hb hp,
      mul_le_mul_of_nonneg_left hd (cost_nonneg k)]

theorem long_enough {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    {k l : ℕ} (hk : 0 < k) {a : ℝ} (h : (a+1)*(k:ℝ) ≤ p*l) :
    a ≤ ((l/k : ℕ):ℝ)*p := by
  have hlt : l < (l/k+1)*k := by
    have h1 := Nat.div_add_mod l k
    have h2 := Nat.mod_lt l hk
    rw [Nat.succ_mul, Nat.mul_comm (l/k)]
    omega
  have hle : (l:ℝ) ≤ (((l/k : ℕ):ℝ)+1)*k := by exact_mod_cast hlt.le
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < k by exact_mod_cast hk)
  linarith [mul_le_mul_of_nonneg_left hle hp,
    mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg (α := ℝ) k)]

/-- Uniform forgetting as length times the minimum refresh probability
diverges. The threshold depends only on the common overlap, all-pinned
tail and target error, independently of the word and of the probability space. -/
theorem uniform_forgetting (κ : ℝ) (hκ : 0 < κ) (hu : κ ≤ 1)
    (η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 < M ∧ ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
      [IsProbabilityMeasure μ] (w : List (Letter μ)) (p : ℝ), 0 < p → p ≤ 1 →
      Controls κ p η w → M ≤ p*w.length → ∀ f : Test X, (∫ x, f x ∂μ) = 0 →
      energy μ (run w f) < ε := by
  obtain ⟨k,hk,hsmall⟩ := ((eventually_gt_atTop 0).and
    (hη.eventually (gt_mem_nhds (show 0 < ε/8 by positivity)))).exists
  let a := (cost k + 1) / (κ * (ε/2))
  have hc := cost_nonneg k
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(a+1)*k,by positivity,?_⟩
  intro Y _ ν _ w p hp hp1 hctrl hl f hf
  have hge := long_enough hp.le hp1 hk hl
  have hb := blocks hp.le hκ.le hu k hk (w.length/k) w
    (Nat.div_mul_le_self _ _) hctrl f hf
  by_contra! hbad
  have ht : ε/2 ≤ energy ν (run w f) - 4*η k := by linarith
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_right hge hκ.le) ht
    (by positivity) (by positivity)
  have h2 : a * κ * (ε / 2) = cost k + 1 := by
    rw [mul_assoc]
    exact div_mul_cancel₀ _ (by positivity)
  have h3 := mul_le_mul_of_nonneg_left
    (show energy ν f - energy ν (run w f) ≤ 1 by
      linarith [energy_le_one (μ := ν) f, energy_nonneg (μ := ν) (run w f)]) hc
  linarith

end Sliding

#print axioms Sliding.Controls.tail
#print axioms Sliding.blocks
#print axioms Sliding.long_enough
#print axioms Sliding.uniform_forgetting
