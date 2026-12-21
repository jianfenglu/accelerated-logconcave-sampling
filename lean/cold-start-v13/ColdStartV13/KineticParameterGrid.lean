import ColdStartV13.StandardAxiomAudit
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Jointly measurable L² approximation by countably many actual fibres. -/
namespace ColdStartV13.KineticParameterGrid
open MeasureTheory ProbabilityTheory TopologicalSpace Filter Set InnerProductSpace
open scoped ENNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {S A B E : Type*} [MeasurableSpace S] [Nonempty S]
    [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [Nonempty S] [InnerProductSpace ℝ E] in
/-- Squared L² distances to an actual parameter representative are
jointly Borel, as integrals of measurable sections. -/
theorem measurable_sq_realization_distance (μ : Measure A) [IsFiniteMeasure μ]
    {X : S×A→E} (hX : Measurable X) (s₀ : S) :
    Measurable (fun s : S => ∫ a, ‖X (s,a)-X (s₀,a)‖^2 ∂μ) := by
  have h : Measurable (fun z : S×A => ‖X z-X (s₀,z.2)‖^2) := by fun_prop
  simpa only [Kernel.const_apply] using
    (h.stronglyMeasurable.integral_kernel_prod_right' (κ:=Kernel.const S μ)).measurable

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem sq_dist_L2 {μ : Measure A} {f g : A→E}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g)^2 = ∫ a, ‖f a-g a‖^2 ∂μ := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp,
    Lp.coeFn_sub (hf.toLp f) (hg.toLp g)] with a h₁ h₂ hsub
  change inner ℝ ((hf.toLp f-hg.toLp g) a) ((hf.toLp f-hg.toLp g) a) = _
  rw [hsub,real_inner_self_eq_norm_sq]
  simp only [Pi.sub_apply,h₁,h₂]

/-- A jointly measurable pair of square-integrable realizations can
be simultaneously approximated by countably many *actual parameters*.
Even a varying positive tolerance may be used. This constructs the
countable representative selector, without any measurable OT theorem. -/
theorem exists_measurable_realization_grid (μ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsSeparable μ] [IsSeparable ν]
    {X : S×A→E} {Y : S×B→E} (hX : Measurable X) (hY : Measurable Y)
    (hXL : ∀ s, MemLp (fun a => X (s,a)) 2 μ) (hYL : ∀ s, MemLp (fun a => Y (s,a)) 2 ν)
    {ε : S→ℝ} (hε : Measurable ε) (hε₀ : ∀ s, 0 < ε s) :
    ∃ picks : ℕ→S, ∃ chooseIndex : S→ℕ, Measurable chooseIndex ∧ ∀ s,
      (∫ a, ‖X (s,a)-X (picks (chooseIndex s),a)‖^2 ∂μ) < (ε s)^2 ∧
      (∫ a, ‖Y (s,a)-Y (picks (chooseIndex s),a)‖^2 ∂ν) < (ε s)^2 := by
  classical
  let f : S → Lp E 2 μ × Lp E 2 ν := fun s => ((hXL s).toLp _,(hYL s).toLp _)
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : Nonempty (Set.range f) := ⟨⟨f (Classical.choice (inferInstance : Nonempty S)),_,rfl⟩⟩
  obtain ⟨a,ha⟩ := exists_dense_seq (Set.range f)
  let picks := fun n => Classical.choose (a n).2
  have haeq (n : ℕ) : f (picks n) = (a n).1 := Classical.choose_spec (a n).2
  let pred := fun (s : S) (n : ℕ) =>
    (∫ a, ‖X (s,a)-X (picks n,a)‖^2 ∂μ) < (ε s)^2 ∧
    (∫ a, ‖Y (s,a)-Y (picks n,a)‖^2 ∂ν) < (ε s)^2
  have hex (s : S) : ∃ n, pred s n := by
    let x : Set.range f := ⟨f s,s,rfl⟩
    obtain ⟨n,hn⟩ := ha.exists_dist_lt x (hε₀ s)
    change dist (f s) ((a n).1) < ε s at hn
    rw [← haeq] at hn
    rw [Prod.dist_eq,max_lt_iff] at hn
    refine ⟨n,?_,?_⟩
    · have h := (sq_lt_sq₀ dist_nonneg (hε₀ s).le).mpr hn.1
      change dist ((hXL s).toLp _) ((hXL (picks n)).toLp _) ^ 2 < (ε s)^2 at h
      rw [sq_dist_L2] at h
      exact h
    · have h := (sq_lt_sq₀ dist_nonneg (hε₀ s).le).mpr hn.2
      change dist ((hYL s).toLp _) ((hYL (picks n)).toLp _) ^ 2 < (ε s)^2 at h
      rw [sq_dist_L2] at h
      exact h
  have hM (n : ℕ) : MeasurableSet {s : S | pred s n} := by
    exact (measurableSet_lt (measurable_sq_realization_distance μ hX (picks n)) (hε.pow_const (2:ℕ))).inter
      (measurableSet_lt (measurable_sq_realization_distance ν hY (picks n)) (hε.pow_const (2:ℕ)))
  exact ⟨picks,fun s => Nat.find (hex s),measurable_find hex hM,fun s => Nat.find_spec (hex s)⟩

end
end ColdStartV13.KineticParameterGrid

#print axioms ColdStartV13.KineticParameterGrid.exists_measurable_realization_grid

#assert_standard_axioms ColdStartV13.KineticParameterGrid.measurable_sq_realization_distance
#assert_standard_axioms ColdStartV13.KineticParameterGrid.exists_measurable_realization_grid
