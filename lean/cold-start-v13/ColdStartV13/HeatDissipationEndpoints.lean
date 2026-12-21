import ColdStartV13.StandardAxiomAudit
import ColdStartV13.HeatLagrangianDerivative

/-! Endpoint continuity for the genuine reverse heat energy, including
the short-time boundary at which Hopf–Lax returns the original test. -/
namespace ColdStartV13.HeatDissipationEndpoints
open Set Filter Topology MeasureTheory
open ColdStartV13.TransportFromLSI ColdStartV13.HopfLaxGeometry
open ColdStartV13.BoundedBackwardHeat ColdStartV13.HeatLagrangianDerivative
open scoped BoundedContinuousFunction NNReal
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def closedHopfLax (φ : E →ᵇ ℝ) (t : ℝ) (x : E) : ℝ :=
  if 0 < t then hopfLaxAt φ t x else φ x

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem closedHopfLax_continuous_in_space (φ : E →ᵇ ℝ) (t : ℝ) :
    Continuous (closedHopfLax φ t) := by
  by_cases ht : 0 < t
  · obtain ⟨K,hK⟩ := hopfLax_spatial_lipschitz φ ht
    rw [show closedHopfLax φ t = hopfLaxAt φ t from funext fun x => ite_eq_left ht]
    exact hK.continuous
  · rw [show closedHopfLax φ t = φ from funext fun x => ite_eq_right ht]
    exact φ.continuous

omit [MeasurableSpace E] [BorelSpace E] in
theorem closedHopfLax_continuous_in_time (φ : E →ᵇ ℝ) (x : E) :
    ContinuousOn (fun t => closedHopfLax φ t x) (Ici 0) := by
  intro t ht
  have ht' : 0 ≤ t := ht
  rcases eq_or_lt_of_le ht' with rfl | ht0
  · have hC : ContinuousWithinAt (fun t => closedHopfLax φ t x) (Ioi 0) 0 := by
      have hh := hopfLax_tendsto_right_zero φ x
      change Tendsto (fun t => closedHopfLax φ t x) (𝓝[>] 0)
        (𝓝 (closedHopfLax φ 0 x))
      rw [closedHopfLax,ite_eq_right (lt_irrefl (0:ℝ))]
      apply hh.congr'
      refine Filter.mem_of_superset self_mem_nhdsWithin fun u hu => ?_
      change hopfLaxAt φ u x = closedHopfLax φ u x
      exact (ite_eq_left (show 0 < u from hu)).symm
    rw [show Ici (0:ℝ) = insert 0 (Ioi 0) by
      ext z
      simp only [mem_Ici,mem_insert_iff,mem_Ioi]
      constructor
      · intro hz
        rcases eq_or_lt_of_le hz with hz | hz
        · exact Or.inl hz.symm
        · exact Or.inr hz
      · rintro (rfl | hz)
        · exact le_rfl
        · exact hz.le]
    exact hC.insert
  · obtain ⟨K,hK⟩ := hopfLax_time_lipschitz_interval φ (b:=2*t) (half_pos ht0)
    have hN : Icc (t/2) (2*t) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    have hc := (hK x).continuousOn.congr
      (show EqOn (fun u => closedHopfLax φ u x) (fun u => hopfLaxAt φ u x) (Icc (t/2) (2*t))
        from fun u hu => by
          change closedHopfLax φ u x = hopfLaxAt φ u x
          exact ite_eq_left ((half_pos ht0).trans_le hu.1))
    exact ((hc t (mem_of_mem_nhds hN)).continuousAt hN).continuousWithinAt

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_closedHopfLax_le (φ : E →ᵇ ℝ) (t : ℝ) (x : E) : ‖closedHopfLax φ t x‖ ≤ ‖φ‖ := by
  by_cases ht : 0 < t
  · rw [closedHopfLax,ite_eq_left ht]
    exact abs_le.mpr (hopfLax_bounds φ ht x)
  · rw [closedHopfLax,ite_eq_right ht]
    exact φ.norm_coe_le_norm x

def closedEnergy (q : Measure E) (T : ℝ → E ≃ E) (φ h : E →ᵇ ℝ) (b s : ℝ) : ℝ :=
  ∫ x, Real.exp (2*closedHopfLax φ (b-s) x)*(applyHeat h (b-s) (T s x))^2 ∂q

theorem closedEnergy_continuousOn (q : Measure E) [IsProbabilityMeasure q]
    (T : ℝ → E ≃ E) (φ h : E →ᵇ ℝ) (b : ℝ)
    (hT : ∀ s ∈ Icc 0 b, Continuous (T s : E → E))
    (hPath : ∀ x, ContinuousOn (fun t => T t x) (Icc 0 b)) :
    ContinuousOn (closedEnergy q T φ h b) (Icc 0 b) := by
  intro s hs
  let J := fun u x => Real.exp (2*closedHopfLax φ (b-u) x)*(applyHeat h (b-u) (T u x))^2
  change Tendsto (fun u => ∫ x, J u x ∂q) (𝓝[Icc 0 b] s) (𝓝 (∫ x, J s x ∂q))
  have hC (u : ℝ) (hu : u ∈ Icc 0 b) : Continuous (J u) :=
    (Real.continuous_exp.comp ((continuous_const (y:=(2:ℝ))).mul
      (closedHopfLax_continuous_in_space φ (b-u)))).mul
      (((applyHeat_joint_continuous h).comp (continuous_const.prodMk (hT u hu))).pow 2)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => Real.exp (2*‖φ‖)*‖h‖^2) ?_ ?_ (integrable_const _) ?_
  · exact Filter.mem_of_superset self_mem_nhdsWithin fun u hu => (hC u hu).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun u => Filter.Eventually.of_forall fun x => ?_
    change ‖Real.exp (2*closedHopfLax φ (b-u) x)*(applyHeat h (b-u) (T u x))^2‖ ≤ _
    rw [norm_mul,norm_pow,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      ((Real.le_norm_self _).trans (norm_closedHopfLax_le φ (b-u) x)) (by norm_num)))
      (pow_le_pow_left₀ (norm_nonneg _) (norm_applyHeat_le h (b-u) _) 2) (sq_nonneg _) (Real.exp_pos _).le
  · refine Filter.Eventually.of_forall fun x => ?_
    have hsubtract : Continuous (fun u : ℝ => b-u) := continuous_const.sub continuous_id
    have h₁ : ContinuousWithinAt (fun u => closedHopfLax φ (b-u) x) (Icc 0 b) s :=
      (closedHopfLax_continuous_in_time φ x (b-s) (sub_nonneg.mpr hs.2)).comp
        hsubtract.continuousWithinAt
        (show MapsTo (fun u => b-u) (Icc 0 b) (Ici 0) from fun _ hu => sub_nonneg.mpr hu.2)
    have h₂ : ContinuousWithinAt (fun u => applyHeat h (b-u) (T u x)) (Icc 0 b) s :=
      (applyHeat_joint_continuous h).continuousAt.comp_continuousWithinAt
        (hsubtract.continuousWithinAt.prodMk (hPath x s hs))
    exact ((Real.continuous_exp.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_const.mul h₁)).mul (h₂.pow 2)).tendsto

def terminalTest (T : E ≃ E) (hT : Continuous T.symm) (φ : E →ᵇ ℝ) : E →ᵇ ℝ :=
  ⟨⟨fun y => Real.exp (-φ (T.symm y)),Real.continuous_exp.comp (φ.continuous.comp hT).neg⟩,
    2*Real.exp ‖φ‖,fun y z => by
      have hb (x : E) : ‖Real.exp (-φ (T.symm x))‖ ≤ Real.exp ‖φ‖ := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr ((Real.le_norm_self _).trans
          (by rw [norm_neg]; exact φ.norm_coe_le_norm _))
      rw [dist_eq_norm]
      linarith only [(norm_sub_le _ _).trans (add_le_add (hb y) (hb z))]⟩

omit [BorelSpace E] in
theorem closedEnergy_terminal (q : Measure E) [IsProbabilityMeasure q]
    (T : ℝ → E ≃ E) (φ : E →ᵇ ℝ) (b : ℝ) (hb : Continuous (T b).symm) :
    closedEnergy q T φ (terminalTest (T b) hb φ) b b = 1 := by
  unfold closedEnergy
  have he (x : E) :
      Real.exp (2*closedHopfLax φ (b-b) x)*
        applyHeat (terminalTest (T b) hb φ) (b-b) (T b x)^2 = 1 := by
    rw [sub_self,closedHopfLax,ite_eq_right (lt_irrefl (0:ℝ)),applyHeat_zero]
    change Real.exp (2*φ x)*Real.exp (-φ ((T b).symm (T b x)))^2 = 1
    rw [Equiv.symm_apply_apply,← Real.exp_nat_mul,← Real.exp_add]
    rw [show 2*φ x+(2:ℕ)*(-φ x)=0 by push_cast; ring,Real.exp_zero]
  simp only [he,integral_const,probReal_univ,one_smul]

end
end ColdStartV13.HeatDissipationEndpoints

#assert_standard_axioms ColdStartV13.HeatDissipationEndpoints.closedHopfLax_continuous_in_space
#print axioms ColdStartV13.HeatDissipationEndpoints.closedHopfLax_continuous_in_space
#assert_standard_axioms ColdStartV13.HeatDissipationEndpoints.closedHopfLax_continuous_in_time
#print axioms ColdStartV13.HeatDissipationEndpoints.closedHopfLax_continuous_in_time
#assert_standard_axioms ColdStartV13.HeatDissipationEndpoints.closedEnergy_continuousOn
#print axioms ColdStartV13.HeatDissipationEndpoints.closedEnergy_continuousOn
#assert_standard_axioms ColdStartV13.HeatDissipationEndpoints.closedEnergy_terminal
#print axioms ColdStartV13.HeatDissipationEndpoints.closedEnergy_terminal
