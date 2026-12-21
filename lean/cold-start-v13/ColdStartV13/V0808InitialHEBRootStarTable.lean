import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHEBScoreOnlyFrame
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitCoefficientScheduledBank
import ColdStartV13.VisitInitialOutputMarkedEnergy

/-! The sharp initial curvature test and the original written table
entry. It prices the physical (X, old root, normalized zβ) ray itself
and never replaces C.Z by the full C.bank or a coarse pointwise cap. -/
namespace ColdStartV13.V0808InitialHEBRootStarTable
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open scoped ENNReal BigOperators
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledPathRenderer (initialB render_continuous amplitude amplitude_bound)
open ColdStartV13.ClockActualSurvivalRows (phasePrices)
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitPositionHessianRoot (hessianRoot_inner hessianRoot_adjoint)
open ColdStartV13.VisitActualSpareHistoryInterval (directionalMarkPrice)
open ColdStartV13.VisitActualSpareFibreEntropy (standardizedBayes)
open ColdStartV13.VisitActualPriceFrame (adjointFrame)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain vector)
open ColdStartV13.VisitCoefficientScheduledBank (physical_vector)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.GaussianConvolution (smoothedPotential)
open ColdStartV13.GibbsCurvature (gibbs scaledPotential)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => (X×(X×X))

def V (C : Data d) (t : ℝ) : X→ℝ :=
  smoothedPotential (gibbs (scaledPotential C.U C.a)) (Real.sqrt (1-t^2))

def star (C : Data d) (t : ℝ) (q : Q) : ℝ≥0∞ :=
  ENNReal.ofReal (fderiv ℝ (fderiv ℝ (V C t))
    (q.1+t • B C.frame t q.1 q.2.1) q.2.2 q.2.2)

theorem radius (C : Data d) (t : ℝ) (u : C.ClockChoice) :
    pathRadius (C.w t u none).d=Real.sqrt (1-t^2) := by
  change Real.sqrt (1-∑ _i : Fin 1,t^2)=_
  simp

theorem address (C : Data d) (t : ℝ) (u : C.ClockChoice) (x : X)
    (y : ArraySpace (Total C.p C.H+1) d) :
    pathRead x (C.w t u none).d (C.obs t u none x) (keep y) =
      x+t • B C.frame t x (readBlock 0 y) := by
  let R := reads C.p C.H d
  have hz : readBlock (0:Fin (Total C.p C.H)) (keep y)=
      readBlock (0:Fin (Total C.p C.H+1)) y := by ext i; rfl
  change x+∑ _i : Fin 1,t • initialB C.frame R (2*t) (x,keep y)=_
  rw [Fin.sum_univ_one]
  change x+t • B C.frame t x (readBlock (0:Fin (Total C.p C.H)) (keep y))=_
  rw [hz]

theorem ray (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (x zβ : X) (y : ArraySpace (Total C.p C.H+1) d) :
    let K := pathFrame C.U C.a (C.w t u none).d (C.reg ht u none) x (C.obs t u none x)
    ENNReal.ofReal (‖K (keep y) zβ‖^2)=star C t (x,(readBlock 0 y,zβ)) := by
  intro K
  let W := pathPotential C.U C.a (C.w t u none).d
  let v := pathRead x (C.w t u none).d (C.obs t u none x) (keep y)
  have hW : ContDiff ℝ 2 W := C.reg ht u none
  have hPSD (a w : X) : 0≤fderiv ℝ (fderiv ℝ W) a w w :=
    ((path_potential_regular C.hk C.pars.1 (C.gain ht u none) C.hU C.hsc C.hlip C.x₀ C.hmode).2.1 a w).1
  have h := hessianRoot_inner W hW hPSD v zβ zβ
  rw [hessianRoot_adjoint,real_inner_self_eq_norm_sq] at h
  change ‖K (keep y) zβ‖^2=fderiv ℝ (fderiv ℝ W) v zβ zβ at h
  have hW₀ : W=V C t := by
    change smoothedPotential (gibbs (scaledPotential C.U C.a)) (pathRadius (C.w t u none).d)=_
    rw [radius] ; rfl
  have hv : v=x+t • B C.frame t x (readBlock 0 y) := address C t u x y
  rw [hW₀,hv] at h
  exact congrArg ENNReal.ofReal h

theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) :
    (∫⁻ x,∫⁻ p,
      let β := gain (max 10 p)
      let e := full β (retained C.p C.H ζ s)
      ∫⁻ y,star C t (x,(readBlock 0 y,z (Λ.condKernel x) β (normalizedRead β e y)))
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst
      ∂bracketMeasure C.L ∂Λ.fst)=C.Z ht u Λ ζ none s := by
  unfold Data.Z phasePrices
  apply lintegral_congr
  intro x
  let μ := Λ.condKernel x
  let v := direction C.p C.H ζ
  let b := amplitude (normFactor C.p C.H ζ) s
  let F : ArraySpace (Total C.p C.H) d→Fin (C.w t u none).size→X := C.obs t u none x
  let W := (C.w t u none).d
  let K : ArraySpace (Total C.p C.H) d→(X→L[ℝ]X) := pathFrame C.U C.a W (C.reg ht u none) x F
  let J := embedding (d:=d) C.p C.H ζ
  let K₀ := standardizedBayes μ J b
  let ρ := (sourceRetainedJoint μ J b).fst
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  have hF (j : Fin (C.w t u none).size) : Measurable (fun y=>F y j) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).measurable.comp
      (measurable_const.prodMk measurable_id)
  have hK : Measurable K := (path_frame_actual_facts C.hk C.pars.1 (C.gain ht u none)
    C.hU C.hsc C.hlip C.x₀ C.hmode x F hF).1
  change _ = ∫⁻ p,∫⁻ A,∑ i,directionalMarkPrice K₀ (b^2) (adjointFrame K i) p A ∂ρ ∂bracketMeasure C.L
  apply lintegral_congr
  intro p
  let P := max 10 p
  let β := gain P
  let e := full β (retained C.p C.H ζ s)
  let N := (sourceRetainedJoint μ (axis β e) β).fst
  have hP : 10≤P := le_max_left _ _
  have hp₀ : 0<P := lt_of_lt_of_le (by norm_num) hP
  have hp₁ : 0<1+P := add_pos zero_lt_one hp₀
  have hβ₀ : 0<β := Real.sqrt_pos.mpr (div_pos hp₀ hp₁)
  have hβ : β^2=P/(1+P) := Real.sq_sqrt (div_nonneg hp₀.le hp₁.le)
  have hVec : vector v b P=e := physical_vector C.p1 ζ hs hP
  have hRoute : (∫⁻ y,ENNReal.ofReal (‖K (keep y) (z μ β (normalizedRead β (vector v b P) y))‖^2)
      ∂(sourceRetainedJoint μ (axis β (vector v b P)) β).fst)=
        ∫⁻ A,∑ i,directionalMarkPrice K₀ (b^2) (adjointFrame K i) P A ∂ρ :=
    V0808InitialHEBScoreOnlyFrame.actual μ v (normalized_unit C.p1 _ ζ)
      (amplitude_bound (norm_sq_bounds C.p1 C.H ζ).2 s) hP hβ₀ hβ K hK
  rw [hVec] at hRoute
  calc
    _ = ∫⁻ y,ENNReal.ofReal (‖K (keep y) (z μ β (normalizedRead β e y))‖^2) ∂N := by
      apply lintegral_congr
      intro y
      exact (ray C ht u x (z μ β (normalizedRead β e y)) y).symm
    _ = _ := hRoute.trans (lintegral_congr (fun A=>by
      simp only [directionalMarkPrice,P,←max_assoc,max_self]))

end
end ColdStartV13.V0808InitialHEBRootStarTable

#assert_standard_axioms ColdStartV13.V0808InitialHEBRootStarTable.ray
#assert_standard_axioms ColdStartV13.V0808InitialHEBRootStarTable.actual
#print axioms ColdStartV13.V0808InitialHEBRootStarTable.ray
#print axioms ColdStartV13.V0808InitialHEBRootStarTable.actual
