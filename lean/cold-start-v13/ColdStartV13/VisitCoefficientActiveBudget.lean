import ColdStartV13.VisitCoefficientFinitePricing
namespace ColdStartV13.VisitCoefficientActiveBudget
open Finset Set MeasureTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientSourceAddresses ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientCanonicalSkew
open ColdStartV13.VisitCoefficientConcreteMatrices ColdStartV13.VisitCoefficientFreshAxisPrice
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientJointFramePrice ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.ClockPhysicalAxisIntegralPrice ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.ClockActualAxisWeightedWitness ColdStartV13.VisitCoefficientNativeSpeeds
open ColdStartV13.VisitShift ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.OuterTableColumns
open ColdStartV13.VisitCoefficientConcreteInitial ColdStartV13.VisitCoefficientInitialMaterial
open ColdStartV13.VisitCoefficientSliceBudget ColdStartV13.ClockActualHistoryMeanPrice
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientNativeLawCost
open ColdStartV13.VisitCoefficientMaterialLaw ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitCoefficientScoreMotion
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "N" => Fin (Module.finrank ℝ X)

theorem param {Y : Type} [MeasurableSpace Y] (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1)
    (T : Y→V (Option Bool×Fin d)) (hT : Measurable T) (v : Y→X) (hv : Measurable v) :
    Measurable (fun y=>axisRef C r (flow C hr hr1) (T y) (v y)) := by
  let S := flow C hr hr1
  let g := endpoint (C.q^2)
  have hg : 0<g := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (gain_range C).1
  have hm := actual_axis_quadratic_measurable C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hg (gain_range C).2 S (genuine C hr hr1)
  let arg : Y→(X×X)×X := fun y=>((r • projectBlock none (T y),projectBlock (some false) (T y)),v y)
  have hz : Measurable (fun y=>r • projectBlock (ι:=Fin d) (none : Option Bool) (T y)) :=
    ((projectBlock (ι:=Fin d) (none : Option Bool)).continuous.measurable.comp hT).const_smul r
  have hw : Measurable (fun y=>projectBlock (ι:=Fin d) (some false) (T y)) :=
    (projectBlock (ι:=Fin d) (some false)).continuous.measurable.comp hT
  have ha : Measurable arg := (hz.prodMk hw).prodMk hv
  let f : (X×X)×X→ℝ := fun q=>actualAxisQuadratic (U:=C.U) C.a r g S q.1.1 q.1.2 (WithLp.ofLp q.2)
  have hf : Measurable f := hm
  change Measurable (f ∘ arg)
  exact hf.comp ha

theorem motion_meas {m : ℕ} {I : Type} [Fintype I] [DecidableEq I] (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ}
    (hb : β^2<1) (e h : Fin m→ℝ) (B : I→ArraySpace m d→ℝ) (hB : ∀k,ContDiff ℝ 1 (B k)) :
    Measurable (fun y=>∑ k,(VisitCoefficientScheduledMaterial.motion μ β e h B k y)^2) :=
  Finset.measurable_sum _ (fun k _=>((((hB k).continuous_fderiv (by norm_num)).clm_apply (velocity_C2 μ hb e h).continuous).pow 2).measurable)

theorem physical_gain {p : ℝ} (hp : 10≤p) : 0<gain p ∧ (gain p)^2=p/(1+p) ∧ (gain p)^2<1 := by
  have h₀ : 0<p/(1+p) := by apply div_pos <;> linarith
  have hsq : (gain p)^2=p/(1+p) := Real.sq_sqrt h₀.le
  refine ⟨Real.sqrt_pos.mpr h₀,hsq,?_⟩
  rw [hsq,div_lt_one₀ (by linarith)];linarith

set_option maxHeartbeats 900000 in
theorem local_step (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let S := flow C hr.1 hr.2
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let β := gain p
    let e := full β (localRetained ζ j s θ)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let Vb := fun y k=>column μ β (normalizedRead β e y) k
    let H := fun y=>∑ k : Option N,cube C hr.1 hr.2 (T y) (Vb y k)
    let J := fun y=>∑ k : Option N,axisRef C r S (T y) (Vb y k)
    let ζ' := atReduction ζ j θ
    Measurable H ∧ Measurable J ∧ (∀y,0≤H y) ∧ (∀y,0≤J y) ∧
      (∫⁻ y,ENNReal.ofReal (H y) ∂law)=∑ k,rowCost C t u μ x ζ' s p (grid C i a k) ∧
      ENNReal.ofReal C.a*(∫⁻ y,ENNReal.ofReal (J y) ∂law)≤4*rowCost C t u μ x ζ' s p (prefixAddr C i a) := by
  intro l r hr S j T β e law Vb H J ζ'
  obtain ⟨_,_,hb⟩ := physical_gain hp
  have hv (k : Option N) : Continuous (fun y=>Vb y k) := (column_cont μ hb k).comp (normalizedRead β e).continuous
  have hT := (VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s θ).1.continuous
  let g := endpoint (C.q^2)
  have hg : 0<g := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (gain_range C).1
  have hJm (k : Option N) : Measurable (fun y=>axisRef C r S (T y) (Vb y k)) :=
    param C hr.1 hr.2 T hT.measurable (fun y=>Vb y k) (hv k).measurable
  have cj (y) (k : Option N) : 0≤axisRef C r S (T y) (Vb y k) :=
    ClockActualIdealJointBanks.actualAxisQuadratic_nonneg C.hk C.pars.1 hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode hg (gain_range C).2 _ _ _ _
  have cr (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
      cube C hr.1 hr.2 (T y) v=∑ k,VisitCoefficientRetainedRows.row C t u x (grid C i a k) y v :=
    cube_row C t u i a x y v
  refine ⟨?_,Finset.measurable_sum _ (fun k _=>hJm k),fun _=>Finset.sum_nonneg (fun _ _=>cube_nonneg ..),
    fun y=>Finset.sum_nonneg (fun k _=>cj y k),?_,?_⟩
  · apply Finset.measurable_sum;intro k _
    change Measurable (fun y=>cube C hr.1 hr.2 (T y) (Vb y k))
    simp_rw [cr]
    exact Finset.measurable_sum _ (fun k' _=>(one_cont C ht u x _ _ (hv k)).measurable)
  · have hh := family C ht u μ x ζ' hs hp (grid C i a)
    simp only [ζ',←local_is_reduction ζ j θ s] at hh
    change (∫⁻ y,ENNReal.ofReal (∑ k,cube C hr.1 hr.2 (T y) (Vb y k)) ∂law)=_
    simp_rw [cr]
    exact hh
  · have hh := VisitCoefficientOrbitCharge.fixed C t u μ x i a ζ θ hs hp
    change ENNReal.ofReal C.a*(∫⁻ y,ENNReal.ofReal (∑ k,axisRef C r S (T y) (Vb y k)) ∂law)≤_
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>cj _ k)]
    exact hh

theorem initial (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) (μ : Measure X) [IsProbabilityMeasure μ]
    (x : X) (ζ : Reduction C.p C.H) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let T := initialT C.p C.H d x
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let Vb := fun y k=>column μ β (normalizedRead β e y) k
    let H := fun y=>∑ k : Option N,energy C (T y) (Vb y k)
    Measurable H ∧ (∀y,0≤H y) ∧ (∫⁻ y,ENNReal.ofReal (H y) ∂law)=∑ k,rowCost C t u μ x ζ s p (root C k) := by
  intro T β e law Vb H
  obtain ⟨_,_,hb⟩ := physical_gain hp
  have hv (k : Option N) : Continuous (fun y=>Vb y k) := (column_cont μ hb k).comp (normalizedRead β e).continuous
  refine ⟨?_,fun _=>Finset.sum_nonneg (fun _ _=>energy_nonneg ..),?_⟩
  · apply Finset.measurable_sum;intro k _
    change Measurable (fun y=>energy C (initialT C.p C.H d x y) (Vb y k))
    simp_rw [initial_energy C t u x]
    exact Finset.measurable_sum _ (fun j _=>(one_cont C ht u x _ _ (hv k)).measurable)
  · change (∫⁻ y,ENNReal.ofReal (∑ k,energy C (initialT C.p C.H d x y) (Vb y k)) ∂law)=_
    simp_rw [initial_energy C t u x]
    exact family C ht u μ x ζ hs hp (root C)
end
end ColdStartV13.VisitCoefficientActiveBudget
#print axioms ColdStartV13.VisitCoefficientActiveBudget.local_step
#print axioms ColdStartV13.VisitCoefficientActiveBudget.initial
