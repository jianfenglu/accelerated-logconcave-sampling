import ColdStartV13.VisitInitialScheduledForceSmooth
import ColdStartV13.VisitInitialReferencePDE
import ColdStartV13.VisitUniformFamilyLift
import ColdStartV13.VisitActualMovingChartControls

namespace ColdStartV13.VisitInitialRawForcePieces
open Set ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitInitialReferencePDE ColdStartV13.VisitTimeChartJacobi
open ColdStartV13.VisitActualMovingChartControls
open ColdStartV13.VisitFamilyPoly ColdStartV13.VisitJetPolyPrice
open ColdStartV13.ComparisonTableTree
open scoped Topology
noncomputable section
variable {d n m : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "E" => State d n
local notation "J" => Icc (0:ℝ) (1/2)

theorem close_family (T : ℝ×E→E) (hT : Continuous T)
    (h : Family (fun t : IntTime=>fun y=>T (t.val,y))) :
    Family (fun t : J=>fun y=>T (t.val,y)) := by
  obtain ⟨g,hg,hb⟩ := h
  refine ⟨g,hg,?_⟩
  intro t y
  have hClosed : IsClosed {s : ℝ | ‖T (s,y)‖≤g y} :=
    isClosed_le (hT.comp (continuous_id.prodMk continuous_const)).norm continuous_const
  have hSub : IntTime⊆{s : ℝ | ‖T (s,y)‖≤g y} :=
    fun s hs=>hb ⟨s,hs⟩ y
  have ht : t.val∈closure IntTime := by
    rw [show IntTime=Ioo (0:ℝ) (1/2) from rfl,closure_Ioo (by norm_num : (0:ℝ)≠1/2)]
    exact t.property
  exact closure_minimal hSub hClosed ht

def rad (t : ℝ) := Real.sqrt (1-t^2)

theorem rad_props (t : ℝ) (ht : t∈J) : 0<rad t ∧ rad t≤1 := by
  unfold rad
  exact ⟨Real.sqrt_pos.mpr (by nlinarith [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]),
    Real.sqrt_le_one.mpr (by nlinarith)⟩

/-- Finite closed-time norm envelope for the actual Frame force
at its true radii. No spatial dimension price is needed for
this qualitative integrability prerequisite. -/
theorem frame_force (F : Frame m q L X)
    (hF : ContinuousOn (Function.uncurry F.force) (Ioi (0:ℝ) ×ˢ (univ : Set X))) :
    ContinuousOn (fun a : ℝ×X=>F.force (rad a.1) a.2) (J ×ˢ (univ : Set X)) ∧
      Family (fun t : J=>F.force (rad t.val)) := by
  have hr : Continuous rad := (continuous_const.sub (continuous_id.pow 2)).sqrt
  constructor
  · exact hF.comp ((hr.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun a ha=>⟨(rad_props a.1 ha.1).1,mem_univ _⟩)
  let K₀ := fun t=>F.force (rad t) (0:X)
  have hK₀ : ContinuousOn K₀ J := hF.comp (hr.prodMk continuous_const).continuousOn
    (fun t ht=>⟨(rad_props t ht).1,mem_univ _⟩)
  obtain ⟨K₁,hK₁⟩ := isCompact_Icc.bddAbove_image hK₀.norm
  let C := max 0 K₁
  have hC₀ : 0≤C := le_max_left _ _
  have hC (t : J) : ‖K₀ t.val‖≤C :=
    (hK₁ ⟨t.val,t.property,rfl⟩).trans (le_max_right _ _)
  refine Family.of_pow (C+F.lip) (add_nonneg hC₀ (NNReal.coe_nonneg F.lip)) 1 (fun t x=>?_ )
  simp only [pow_one]
  have hLip' := (F.force_lip (rad_props t.val t.property).1 (rad_props t.val t.property).2).norm_sub_le x 0
  rw [sub_zero] at hLip'
  have hTri : ‖F.force (rad t.val) x‖≤‖F.force (rad t.val) x-F.force (rad t.val) 0‖+‖F.force (rad t.val) 0‖ := by
    calc _ = ‖F.force (rad t.val) x-F.force (rad t.val) 0+F.force (rad t.val) 0‖ := by rw [sub_add_cancel]
         _ ≤ _ := norm_add_le _ _
  have hCe : ‖F.force (rad t.val) 0‖≤C := hC t
  nlinarith [NNReal.coe_nonneg F.lip,mul_nonneg hC₀ (norm_nonneg x)]

/-- True linear shear center with the original full root output. -/
theorem center_family (R : X→L[ℝ]ArraySpace n d)
    (T : ℝ×E→E) (hT : Continuous T) (hFam : Family (fun t : J=>fun y=>T (t.val,y))) :
    let M := fun a : ℝ×E=>VisitInitialReferencePDE.center R a.1 (T a)
    Continuous M ∧ Family (fun t : J=>fun y=>M (t.val,y)) := by
  intro M
  constructor
  · exact (continuous_fst.comp hT).add
      (continuous_fst.smul (R.adjoint.continuous.comp (continuous_snd.comp hT)))
  let A₀ := fun t : J=>(fst ℝ X (ArraySpace n d))+(t.val • R.adjoint).comp (snd ℝ X (ArraySpace n d))
  have hA₀ : Family (fun t (_ : E)=>A₀ t) := by
    apply Family.param (C:=‖fst ℝ X (ArraySpace n d)‖+‖R.adjoint‖*‖snd ℝ X (ArraySpace n d)‖) (by positivity)
    intro t
    change ‖fst ℝ X (ArraySpace n d)+(t.val • R.adjoint).comp (snd ℝ X (ArraySpace n d))‖≤_
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine ((t.val • R.adjoint).opNorm_comp_le _).trans ?_
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    have ht₁ : (t:ℝ)≤1 := by linarith only [t.property.2]
    have ht₂ := mul_le_mul_of_nonneg_right ht₁ (norm_nonneg R.adjoint)
    rw [one_mul] at ht₂
    exact mul_le_mul_of_nonneg_right ht₂ (norm_nonneg _)
  exact hA₀.apply hFam

#print axioms close_family
#print axioms frame_force
#print axioms center_family
end
end ColdStartV13.VisitInitialRawForcePieces
