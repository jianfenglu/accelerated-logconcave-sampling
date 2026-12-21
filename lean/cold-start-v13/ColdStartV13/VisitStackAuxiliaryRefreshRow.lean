import ColdStartV13.VisitStackAuxiliaryGridOmega
import ColdStartV13.VisitStackAuxiliaryPaidCoordinates
import ColdStartV13.VisitStackActualGainLag
import ColdStartV13.VisitStackAuxiliaryNativeBare
import ColdStartV13.VisitCoefficientLocalZeroFibre

namespace ColdStartV13.VisitStackAuxiliaryRefreshRow
open Set Finset MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitStackAuxiliaryPreadjoint
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientZeroLaw ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitStackAuxiliaryWeightedN
open ColdStartV13.VisitStackAuxiliaryNativeBare (gaussian_row)
open ColdStartV13.VisitStackAuxiliaryBareGeometry ColdStartV13.VisitStackAuxiliaryBareGridPoint
open ColdStartV13.VisitStackAuxiliaryGridOmega ColdStartV13.VisitStackAuxiliaryPaidCoordinates
open ColdStartV13.VisitStackActualGainLag ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitStackPaidRiesz
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientBlockExtraction
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)

def zeroSource (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) (a : X×B) :
    (X×B)→L[ℝ]ℝ :=
  (fderiv ℝ (pairLog μ r g₁ g₂ θ) a).comp (liftMap (fun z : X×B=>θ z.1 z.2) a)

def zeroTime (u : Icc (0:ℝ) 1) : Times := (u,⟨0,by simp⟩,⟨1/2,by norm_num⟩)

theorem native_gains (C : Data d) (k : Option (Cube C.p)) (u : Icc (0:ℝ) 1) :
    let τ := pairTimes (zeroTime u) k
    (pairG₁ C.q k=time C.p (C.q^2) τ.2.1) ∧
    (pairG₂ C.q C.L k=tilt (C.q^2) C.L τ.2.2) := by
  cases k with
  | none=>simp [pairTimes,pairG₁,pairG₂,zeroTime,time_zero,tilt]
  | some j=>exact ⟨rfl,rfl⟩

theorem direction_eq (r : ℝ) (k : Option Bool×Fin d) :
    VisitCoefficientLocalPiolaLift.direction r (basisDir k)=testDirection r k :=
  VisitStackAuxiliaryNativeBare.direction_eq r k

/-- At actual zero retained coefficients, the W/G refresh leaves
the entering centre and every ancestral address fixed. The normalized
residual on the refreshed pair is the genuine auxiliary source score. -/
theorem row (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p)
    (k : Option (Cube C.p)) (u : Icc (0:ℝ) 1) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let V₀ := pairTimes (zeroTime u) k
    let g₁ := pairG₁ C.q k
    let g₂ := pairG₂ C.q C.L k
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (localRetained ζ j s 0)
    let P := localP (d:=d) j
    let T := chart C.frame r x i.val l j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L V₀))
    ∀(θ : X→B≃ᵐB) (_ : ∀α b,θ α b=b+correction C.frame hr.1 hr.2 V₀ α b)
      (w g : X) (y : ArraySpace (Total C.p C.H+1) d) (k₀ : Option Bool×Fin d),
      let y' := double j w g y
      let α := center C.frame x i.val l y
      let B₀ := Bsrc C x r g₁ g₂ i.val l j θ
      residual μ β e (B₀ k₀) (Nrow T P F k₀) y' =
        pairPaid r (zeroSource (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ (α,w,g)) k₀.1 k₀.2 := by
  intro l r hr V₀ g₁ g₂ j β e P T F θ hθ w g y k₀ y' α B₀
  have hβ := (VisitCoefficientActiveBudget.physical_gain hp).2.2
  obtain ⟨hT,_,_,hclosed,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s 0
  have hcl : (fderiv ℝ T y').comp P.adjoint=P.comp P.adjoint := ContinuousLinearMap.ext (hclosed y')
  have hz : P.comp (lift e)=0 := by
    ext1 v
    change (localP (d:=d) j) (lift (full β (localRetained ζ j s 0)) v)=0
    simpa only [zero_mul,zero_smul] using (local_actual ζ j β s 0 v).1
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
    C.hlip C.x₀ C.hmode (0:X) V₀ (0:W)).1
  have hF : ContDiff ℝ 2 F :=
    (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).of_le (by simp)
  have hC := VisitCoefficientZeroAdjoint.compressed μ hβ e (B₀ k₀) T P F k₀ y'
    (hT.differentiable (by simp) y') hF hcl hz
  obtain ⟨hc,hw,hg⟩ := values C x i a w g y
  change center C.frame x i.val l y'=α at hc
  change readBlock (noise j).castSucc y'=w at hw
  change readBlock (active j).castSucc y'=g at hg
  have hP : P y'=slots w g := by
    simp only [P,localP,add_apply,ContinuousLinearMap.comp_apply,hw,hg,slots]
  have hTy : T y'=Y0 r α w g := by
    change includeBlock none (r⁻¹ • center C.frame x i.val l y')+P y'=_
    rw [hc,hP]
    rfl
  rw [hC,hTy,hP]
  have hB : B₀ k₀ y'=
      pick k₀ (preadjoint r g₁ g₂ (θ α)
        (meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) (r*GaussianObservationTwo.noiseScale g₁ g₂))
        α (meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r α) (w,g)) := by
    dsimp only [B₀,Bsrc,Vsrc]
    rw [hc,hw,hg]
  let S := zeroSource (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ (α,w,g)
  have hGa : S (VisitCoefficientLocalPiolaLift.direction r (basisDir k₀))=
      B₀ k₀ y'-gauss F P k₀ (Y0 r α w g) (slots w g) := by
    rw [hB]
    exact VisitStackAuxiliaryNativeBare.gaussian_row C hr.1 hr.2 (pair_disk C k) V₀ θ hθ j α (w,g) k₀
  change B₀ k₀ y'-gauss F P k₀ (Y0 r α w g) (slots w g)=pairPaid r S k₀.1 k₀.2
  rw [←hGa,direction_eq]
  exact VisitStackAuxiliaryPaidCoordinates.coordinate hr.1.ne' _ k₀

end
end ColdStartV13.VisitStackAuxiliaryRefreshRow
#print axioms ColdStartV13.VisitStackAuxiliaryRefreshRow.native_gains
#print axioms ColdStartV13.VisitStackAuxiliaryRefreshRow.direction_eq
#print axioms ColdStartV13.VisitStackAuxiliaryRefreshRow.row
