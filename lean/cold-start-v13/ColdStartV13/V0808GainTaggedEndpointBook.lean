import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackOriginalTaggedEndpoint
import ColdStartV13.V0808GainGridBookPrefix

import ColdStartV13.V0808GainNativeAncestorRows
open private lip_scaled from ColdStartV13.VisitStackScaledPath

namespace ColdStartV13.V0808GainTaggedEndpointBook
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackMixedScale ColdStartV13.VisitStackArrayScale
open Set MeasureTheory
open ColdStartV13.VisitScaledLocalStack ColdStartV13.VisitScaledInitialStack
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitLocalRankTwoInverse
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.QuadratureError ColdStartV13.GainActualForwardClock ColdStartV13.Precision
open ColdStartV13.GibbsCurvature ColdStartV13.VisitShift ColdStartV13.Quadrature
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.ComparisonMomentStep
open ColdStartV13.VisitActualStackFullWitness
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitStackActualReferenceProduct (Book)
open ColdStartV13.VisitStackThermalProgram (Thermal)
open ColdStartV13.VisitTriangularTrace (Tape)
open MeasureTheory
open ColdStartV13.VisitMeanForceLeafDirection (leafCenter)
open ColdStartV13.GaussianObservationTwo
open scoped NNReal BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 1900000

/-- The exact last fibre of the original selected chronological
endpoint. Both affine weights and the actual derivative chart remain
available; they are not inferred from the weaker TaggedEndpoint. -/
def Last {d p depth : ℕ} {q L : ℝ} (F : Frame p q L (Space d))
    (hp : 1≤p) (i : Clock p) (l : List (Clock p)) (u : UBox)
    (R' : Radii (l.length+1)) (P' : Program (Space d) (l.length+1)) : Prop :=
  let r := radius q i l
  let hr := radius_bounds F.q_pos F.q_ceil i l
  let g := time p (q^2) u.2.1
  let a := tilt (q^2) L u.2.2
  ∃ (R : Radii l.length) (P : Program (Space d) l.length)
    (θ : Space d→(Space d×Space d)≃(Space d×Space d)),
    LiteralChronology (depth:=depth) F i l R P ∧
    V0808GainNativeAncestorRows.NativeRows F hp i depth l R P ∧ KnownFibres P ∧
    (∀ (g₁ g₂ : ℝ) (z : Input p (depth+1) d),
      center P (chart P (rawTrace g₁ g₂ i z l))=rawCenter F g₁ g₂ i l z) ∧
    R'=R.append r hr.1 ∧
    P'=Program.block P (r*g) (r*a) (fun y=>θ y.1 y.2) ∧
    (∀ x z,θ x z=z+correction F hr.1 hr.2 u x z) ∧
    ContDiff ℝ 3 (fun y : Space d×(Space d×Space d)=>θ y.1 y.2) ∧
    ContDiff ℝ 3 (fun y : Space d×(Space d×Space d)=>(θ y.1).symm y.2)

/-- Construct the one actual fitted terminal chart and retain its
literal physical ancestor tags and final radius for testing. -/
theorem actual {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) (depth : ℕ)
    (i : Clock (s*A)) (l : List (Clock (s*A))) (hl : l.length≤depth) (u : UBox) :
    let q₀ := Precision.q A K
    let a₀ := Precision.a A K
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l hl
    let B : NNReal := ⟨3*14680064*q₀⁻¹^9*a₀,by
      have hq : 0<q₀ := Precision.q_pos (A:=A) (K:=K) (by omega)
      have ha : 0<a₀ := Precision.a_pos (A:=A) (K:=K) (by omega)
      positivity⟩
    ∃ r : Radii (l.length+1), ∃ P : Program (Space d) (l.length+1),
      Realized F hp r P ∧ KnownFibres P ∧ smooth 3 P ∧ unitRadii r ∧ weightsOk (scaled r P) ∧ smallBlocks B (scaled r P) ∧ mixedBlocks B r P ∧
      TaggedEndpoint (depth:=depth) F i l r P ∧ Last (depth:=depth) F hp i l u r P ∧
      (∀ (μ : Measure (Space d)) (c : Tape (Space d) (l.length+1)≃Tape (Space d) (l.length+1)),
        (∀ y,c y=chart P y) →
        ∃ j, Book μ r P (radius q₀ i l*noiseScale (time (s*A) (q₀^2) u.2.1)
          (tilt (q₀^2) (bits A K s) u.2.2)) c j) ∧
      ∀ (g₁ g₂ : ℝ) (z : Input (s*A) (depth+1) d),
        chart P (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
          (obsTrace F hp g₁ g₂ i z l hl,actualLocalReadout F g₁ g₂ w u z) := by
  intro q₀ a₀ F hp w B
  obtain ⟨R,P,hLeaf,hFib,hS,hR,hP,hB,hM,_,_,hLiteral,hNative,hO⟩ :=
    V0808GainNativeAncestorRows.actual
    hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l hl
  let r := radius q₀ i l
  have hr := radius_bounds F.q_pos F.q_ceil i l
  obtain ⟨e,he₀,heF,heS,heI,_⟩ := actual_local_block_diffeomorphism_three_price hA hK hdy hCut hk hSC hU hLip x₀ hmode w u
  let G := fun y : Space d×(Space d×Space d)=>e y.1 y.2
  let g := time (s*A) (q₀^2) u.2.1
  let h := tilt (q₀^2) (bits A K s) u.2.2
  let a := r*g
  let b := r*h
  let P' := Program.block P a b G
  have hg := time_bounds (s*A) (q₀^2) u.2.1.2.1 u.2.1.2.2
  have hh := tilt_abs (R₀:=q₀^2) (L:=(bits A K s:ℝ)) (by linarith [F.L_floor]) u.2.2.2.1 u.2.2.2.2
  have hg0 : Geometry (q₀^2) (bits A K s) g h :=
    ⟨sq_pos_of_pos F.q_pos,F.q_ceil,F.L_floor,hg.1,hg.2,hh⟩
  have hp0 : 0<radial g h := by linarith [hg0.radial_bounds.2.2.1,sq_pos_of_pos F.q_pos]
  have hdisk : g^2+h^2<1 := by nlinarith [hg0.radial_bounds.1,sq_pos_of_pos hp0]
  let φ := fun y : Space d×(Space d×Space d)=>correction F hr.1 hr.2 u y.1 (r⁻¹ • y.2)
  have hPhi (y : Space d×(Space d×Space d)) : G (y.1,r⁻¹ • y.2)-r⁻¹ • y.2=φ y := by
    unfold G
    rw [heF]
    simp only [show w.2.1=i from rfl]
    rw [show rayPath w=l from rayPath_rayAt _ _ _]
    change ((r⁻¹ • y.2)+φ y)-r⁻¹ • y.2 = φ y
    abel
  have ⟨hc,hd⟩ := scaled_pair_displacement hA hK hdy hCut hk hr.1 hr.2 hU hSC hLip x₀ hmode u
  have hlip : LipschitzWith B φ := lipschitzWith_of_nnnorm_fderiv_le
    (hc.differentiable (by norm_num)) (fun y=>NNReal.coe_le_coe.mp (hd y))
  have hLeaf' : Realized F hp (.append R r hr.1) P' := by
    refine .append hLeaf r hr.1 hr.2 u a b G ?_
    intro z
    have h := hPhi (z.1,r • z.2)
    change G (z.1,r⁻¹ • (r • z.2))-r⁻¹ • (r • z.2) =
      correction F hr.1 hr.2 u z.1 (r⁻¹ • (r • z.2)) at h
    rw [inv_smul_smul₀ hr.1.ne'] at h
    calc
      G z = (G z-z.2)+z.2 := by abel
      _ = correction F hr.1 hr.2 u z.1 z.2+z.2 := congrArg (fun y=>y+z.2) h
      _ = _ := add_comm _ _
  have hFib' : KnownFibres P' := .block hFib a b G e (fun _=>rfl) heS heI
  have hLiteral' : TaggedEndpoint (depth:=depth) F i l (.append R r hr.1) P' :=
    .append hLiteral r hr.1 a b G rfl (fun g₁ g₂ z=>
      VisitMeanForceAncestralRead.leaf_actual F hp l hl P i g₁ g₂ z (hO g₁ g₂ z).1 (hO g₁ g₂ z).2)
  have hLast : Last (depth:=depth) F hp i l u (.append R r hr.1) P' := by
    refine ⟨R,P,e,hLiteral,hNative,hFib,
      fun g₁ g₂ z=>(congrArg (center P) (hO g₁ g₂ z).1).trans (hO g₁ g₂ z).2,
      rfl,rfl,?_,heS,heI⟩
    intro x z
    have hs := hPhi (x,r • z)
    change G (x,r⁻¹ • (r • z))-r⁻¹ • (r • z)=
      correction F hr.1 hr.2 u x (r⁻¹ • (r • z)) at hs
    rw [inv_smul_smul₀ hr.1.ne'] at hs
    change e x z=z+correction F hr.1 hr.2 u x z
    have h := congrArg (fun y : Space d×Space d=>y+z) hs
    change (e x z-z)+z=correction F hr.1 hr.2 u x z+z at h
    calc
      _=(e x z-z)+z := (sub_add_cancel _ _).symm
      _=correction F hr.1 hr.2 u x z+z := h
      _=_ := add_comm _ _
  have hThermal : Thermal (R.append r hr.1) P' (r*noiseScale g h) :=
    Thermal.append (V0808GainGridBookPrefix.actual F hp i hLiteral) hr.1 g h hdisk G
  refine ⟨R.append r hr.1,P',hLeaf',hFib',⟨hS,heS⟩,⟨hR,hr.2⟩,?_,?_,?_,hLiteral',hLast,?_,?_⟩
  · change weightsOk (scaled R P) ∧ |(r*g)/r|≤1 ∧ |(r*h)/r|≤1
    rw [mul_comm r g,mul_div_cancel_right₀ _ hr.1.ne',mul_comm r h,mul_div_cancel_right₀ _ hr.1.ne']
    exact ⟨hP,by rw [abs_of_nonneg hg.1]; exact hg.2.trans hg0.endpoint_bounds.2.1,
      abs_le.mpr ⟨by nlinarith [sq_nonneg (h+1),sq_nonneg g],by nlinarith [sq_nonneg (h-1),sq_nonneg g]⟩⟩
  · refine ⟨hB,?_⟩
    have hEq (y : Space d×(Space d×Space d)) : r • G (y.1,r⁻¹ • y.2)-y.2 = r • φ y := by
      rw [←hPhi,smul_sub,smul_inv_smul₀ hr.1.ne']
    change LipschitzWith B (fun y : Space d×(Space d×Space d)=>r • G (y.1,r⁻¹ • y.2)-y.2)
    rw [funext hEq]
    apply lip_scaled hlip
    rw [abs_of_pos hr.1]
    exact hr.2
  · refine ⟨hM,?_⟩
    change LipschitzWith B (fun y : Space d×(Space d×Space d)=>G (y.1,r⁻¹ • y.2)-r⁻¹ • y.2)
    simpa only [funext hPhi] using hlip
  · intro μ c hc
    obtain ⟨c',J,hc',_,_,hD,_⟩ := VisitStackNativeDetBook.product P' hFib'
    obtain ⟨j,hJ⟩ := VisitStackActualReferenceProduct.of_native (μ:=μ) hThermal hD
    have heq : c'=c := Equiv.ext (fun y=>(hc' y).trans (hc y).symm)
    subst c'
    exact ⟨j,hJ⟩
  · intro g₁ g₂ z
    obtain ⟨ho,hc⟩ := hO g₁ g₂ z
    change (chart P (rawTrace g₁ g₂ i z l),
      e (center P (chart P (rawTrace g₁ g₂ i z l))) (actualW w z,actualG g₁ g₂ w z)) = _
    rw [ho,hc,←centerRay_eq_raw F g₁ g₂ i l hl z]
    exact congrArg (fun y => (obsTrace F hp g₁ g₂ i z l hl,y)) (he₀ g₁ g₂ z).symm

#assert_standard_axioms ColdStartV13.V0808GainTaggedEndpointBook.actual
#print axioms ColdStartV13.V0808GainTaggedEndpointBook.actual
end
end ColdStartV13.V0808GainTaggedEndpointBook
