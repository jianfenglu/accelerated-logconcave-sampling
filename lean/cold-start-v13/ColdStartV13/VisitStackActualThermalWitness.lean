import ColdStartV13.VisitStackNativeFibreChart
import ColdStartV13.VisitStackNativeLeaves
import ColdStartV13.VisitActualScaledStackProgram
import ColdStartV13.VisitStackMixedScale
import ColdStartV13.VisitStackArrayScale
import ColdStartV13.VisitStackProgramRegularity
import ColdStartV13.VisitScaledInitialStack
import ColdStartV13.VisitStackActualLocalPrice
import ColdStartV13.VisitStackActualRootPrice
import ColdStartV13.VisitStackThermalProgram
open private lip_scaled from ColdStartV13.VisitStackScaledPath

namespace ColdStartV13.VisitStackActualThermalWitness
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
open ColdStartV13.VisitStackThermalProgram ColdStartV13.VisitStackScheduledReference
open ColdStartV13.GaussianObservationTwo
open scoped NNReal BigOperators ContDiff
noncomputable section
set_option maxHeartbeats 1900000

/-- Literal initial and ancestral blocks, in exact physical order,
with the manuscript's ray-specific radius on every local pair.
The shared coefficient is polynomial in q⁻¹ and does not depend
on the smallest radius in the path. -/
theorem actual_ancestral_fibre {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) (depth : ℕ)
    (i : Clock (s*A)) (l : List (Clock (s*A))) (hl : l.length≤depth) :
    let q₀ := Precision.q A K
    let a₀ := Precision.a A K
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let B : NNReal := ⟨3*14680064*q₀⁻¹^9*a₀,by
      have hq : 0<q₀ := Precision.q_pos (A:=A) (K:=K) (by omega)
      have ha : 0<a₀ := Precision.a_pos (A:=A) (K:=K) (by omega)
      positivity⟩
    ∃ r : Radii l.length, ∃ P : Program (Space d) l.length,
      Realized F hp r P ∧ KnownFibres P ∧ smooth 3 P ∧ unitRadii r ∧ weightsOk (scaled r P) ∧ smallBlocks B (scaled r P) ∧ mixedBlocks B r P ∧
      Thermal r P (radius q₀ i l) ∧
      ∀ (g₁ g₂ : ℝ) (z : Input (s*A) (depth+1) d),
        chart P (rawTrace g₁ g₂ i z l)=obsTrace F hp g₁ g₂ i z l hl ∧
        center P (obsTrace F hp g₁ g₂ i z l hl)=rawCenter F g₁ g₂ i l z := by
  intro q₀ a₀ F hp B
  let p := s*A
  have hq₀ : 0<q₀ := (scheduled_row_inputs hA hK hdy hCut).2.1
  have hq₁ : q₀≤1 := (scheduled_row_inputs hA hK hdy hCut).2.2.1.trans (by norm_num)
  have ha₀ : 0<a₀ := Precision.a_pos (by omega)
  induction l with
  | nil =>
    let v := node ((2^p)^2) i
    have hv := node_mem_unitInterval ((2^p)^2) i
    obtain ⟨e,he₀,he₁,he₃,heI,_,_⟩ := actual_initial_momentum_diffeomorphism_three_price (depth:=depth)
      hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
    let P : Program (Space d) 0 := .root (v/2) (fun y=>e y.1 y.2)
    have hroot : LipschitzWith B (fun y : Space d×Space d=>e y.1 y.2-y.2) := by
      let Δ := fun y : Space d×Space d => -(∑ j,primitiveWeight p hp v j •
        F.force (rootRadius p j) (F.rootSolve y.1 y.2 j))
      have hEq : (fun y : Space d×Space d=>e y.1 y.2-y.2)=Δ := by
        funext y
        rw [he₀]
        change y.2 - _ - y.2 = -_
        abel
      rw [hEq]
      have hΔ (y) := initial_displacement_price hA hK hdy hCut hk hU hSC hLip x₀ hmode v hv y
      apply lipschitzWith_of_nnnorm_fderiv_le ((hΔ 0).1.differentiable (by norm_num))
      intro y
      apply NNReal.coe_le_coe.mp
      apply (hΔ y).2.trans
      have hqI : 1≤q₀⁻¹ := (one_le_inv₀ hq₀).2 hq₁
      have hpw : q₀⁻¹^5≤q₀⁻¹^9 := pow_le_pow_right₀ hqI (by decide)
      change 2*14680064*q₀⁻¹^5*a₀ ≤ 3*14680064*q₀⁻¹^9*a₀
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num) hpw (by positivity) (by norm_num)) ha₀.le
    have hLeaf : Realized F hp .root P := .root v hv _ (fun z=>he₀ z.1 z.2)
    have hFib : KnownFibres P := .root (v/2) _ e (fun _=>rfl) he₃ heI
    have htr : Thermal .root P (radius q₀ i []) := by
      have ht : v/2∈Icc (0:ℝ) (1/2) := ⟨by linarith [hv.1],by linarith [hv.2]⟩
      simpa only [P,radius,rootRadius,List.length_nil,pow_zero,mul_one,v] using
        (Thermal.root (v/2) ht (fun (y : Space d×Space d)=>e y.1 y.2))
    refine ⟨.root,P,hLeaf,hFib,he₃,trivial,?_,hroot,hroot,htr,?_⟩
    · change |v/2|≤1
      rw [abs_of_nonneg (by linarith [hv.1])]
      linarith [hv.2]
    · intro g₁ g₂ z
      have hr := rootReadout_node F g₁ g₂ i z
      have ho : chart P (rawTrace g₁ g₂ i z []) = obsTrace F hp g₁ g₂ i z [] hl := by
        change (z.1.1,e z.1.1 (comparisonZ g₁ g₂ z)) = _
        exact congrArg (fun b => (z.1.1,b)) (he₀ _ _)
      refine ⟨ho,?_⟩
      rw [←ho]
      change z.1.1+(v/2) • e z.1.1 (comparisonZ g₁ g₂ z)=_
      exact (he₁ g₁ g₂ z).symm.trans hr
  | cons j l ih =>
    have h' : l.length≤depth := by simp only [List.length_cons] at hl; omega
    obtain ⟨R,P,hLeaf,hFib,hS,hR,hP,hB,hM,hTh,hO⟩ := ih h'
    let w := rayAt i l h'
    let u := boxNode (outIndex j)
    let r := radius q₀ i l
    have hr := radius_bounds F.q_pos F.q_ceil i l
    let a := r*tAt p (q₀^2) (outIndex j)
    let b := r*θAt p (q₀^2) (bits A K s) (outIndex j)
    obtain ⟨e,he₀,heF,he₃,heI,_⟩ := actual_local_block_diffeomorphism_three_price hA hK hdy hCut hk hSC hU hLip x₀ hmode w u
    let G := fun y : Space d×(Space d×Space d)=>e y.1 y.2
    let P' := Program.block P a b G
    let φ := fun y : Space d×(Space d×Space d)=>correction F hr.1 hr.2 u y.1 (r⁻¹ • y.2)
    have hPhi (y : Space d×(Space d×Space d)) :
        G (y.1,r⁻¹ • y.2)-r⁻¹ • y.2=φ y := by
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
    have hFib' : KnownFibres P' := .block hFib a b G e (fun _=>rfl) he₃ heI
    have htr : Thermal (R.append r hr.1) P' (radius q₀ i (j::l)) := by
      let g := tAt p (q₀^2) (outIndex j)
      let h := θAt p (q₀^2) (bits A K s) (outIndex j)
      have hg0 : Geometry (q₀^2) (bits A K s) g h :=
        geometry (sq_pos_of_pos hq₀) F.q_ceil F.L_floor (outIndex j)
      have hp0 : 0<radial g h := by linarith [hg0.radial_bounds.2.2.1,sq_pos_of_pos hq₀]
      have hh : g^2+h^2<1 := by nlinarith [hg0.radial_bounds.1,sq_pos_of_pos hp0]
      have hs := Thermal.append hTh hr.1 g h hh G
      have hx : r*noiseScale g h=radius q₀ i (j::l) := by
        rw [local_noise_scale]
        exact radius_output hq₀ F.q_ceil hp i j l
      exact hx ▸ hs
    refine ⟨R.append r hr.1,P',hLeaf',hFib',⟨hS,he₃⟩,⟨hR,hr.2⟩,?_,?_,?_,htr,?_⟩
    · change weightsOk (scaled R P) ∧ |a/r|≤1 ∧ |b/r|≤1
      have hg := geometry (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor (outIndex j)
      refine ⟨hP,?_,?_⟩
      · change |(r*tAt p (q₀^2) (outIndex j))/r|≤1
        rw [mul_comm r, mul_div_cancel_right₀ _ hr.1.ne',abs_of_nonneg (by linarith [hg.time_lo])]
        linarith [hg.time_hi,hg.endpoint_bounds.2.1]
      · change |(r*θAt p (q₀^2) (bits A K s) (outIndex j))/r|≤1
        rw [mul_comm r,mul_div_cancel_right₀ _ hr.1.ne']
        refine hg.angle.trans ((div_le_iff₀ (by linarith [F.L_floor])).mpr ?_)
        have hq4 : (q A K ^ 2)^2≤1 := pow_le_one₀ (sq_nonneg _) (F.q_ceil.trans (by norm_num))
        linarith [F.L_floor,hq4]
    · refine ⟨hB,?_⟩
      have hEq (y : Space d×(Space d×Space d)) :
          r • G (y.1,r⁻¹ • y.2)-y.2 = r • φ y := by
        rw [←hPhi,smul_sub,smul_inv_smul₀ hr.1.ne']
      change LipschitzWith B (fun y : Space d×(Space d×Space d)=>r • G (y.1,r⁻¹ • y.2)-y.2)
      rw [funext hEq]
      apply lip_scaled hlip
      rw [abs_of_pos hr.1]
      exact hr.2
    · refine ⟨hM,?_⟩
      change LipschitzWith B (fun y : Space d×(Space d×Space d)=>G (y.1,r⁻¹ • y.2)-r⁻¹ • y.2)
      simpa only [funext hPhi] using hlip
    · intro g₁ g₂ z
      obtain ⟨ho,hc⟩ := hO g₁ g₂ z
      have hy := centerRay_eq_raw F g₁ g₂ i l h' z
      have hpath : rayPath w=l := rayPath_rayAt _ _ _
      have hpair : (comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z) =
          (actualW w z,actualG g₁ g₂ w z) := by rw [actualW,actualG,hpath]; rfl
      let O := obsTrace F hp g₁ g₂ i z l h'
      let y := actualLocalReadout F g₁ g₂ w u z
      have hJoined : chart P' (rawTrace g₁ g₂ i z (j::l)) = obsTrace F hp g₁ g₂ i z (j::l) hl := by
        change (chart P (rawTrace g₁ g₂ i z l), e (center P (chart P (rawTrace g₁ g₂ i z l)))
          (comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z)) = (O,y)
        rw [ho,hc,←hy,hpair]
        exact congrArg (fun y' => (O,y')) (he₀ g₁ g₂ z).symm
      refine ⟨hJoined,?_⟩
      have hnode := actualLocalReadout_node F g₁ g₂ w (outIndex j) z
      change center P O+a • y.1+b • y.2 = _
      rw [show center P O=centerRay F g₁ g₂ w z from hc.trans hy.symm]
      change centerRay F g₁ g₂ w z+a • y.1+b • y.2 =
        F.localSolve r hr.1 hr.2 (rawCenter F g₁ g₂ i l z) (comparisonW (nodePath i l) z)
          (comparisonG g₁ g₂ (nodePath i l) z) (outIndex j)
      simp only [hpath] at hnode
      rw [hy] at hnode ⊢
      simpa only [a,b,p,r,u,y,actualW,actualG,hpath,q₀,show w.2.1=i from rfl] using hnode.symm

/-- Same terminal raw W/G chart and fitted readout, now with the
actual reference-center gains carried in its last center formula.
The previous zero coefficients were intentional only for testing
the terminal chart itself; they may not be used for the thermal law. -/
theorem actual_endpoint_fibre {d A K s : ℕ} {κ : ℝ}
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
      Thermal r P (radius q₀ i l * noiseScale (time (s*A) (q₀^2) u.2.1) (tilt (q₀^2) (bits A K s) u.2.2)) ∧
      ∀ (g₁ g₂ : ℝ) (z : Input (s*A) (depth+1) d),
        chart P (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z)=
          (obsTrace F hp g₁ g₂ i z l hl,actualLocalReadout F g₁ g₂ w u z) := by
  intro q₀ a₀ F hp w B
  obtain ⟨R,P,hLeaf,hFib,hS,hR,hP,hB,hM,hTh,hO⟩ := actual_ancestral_fibre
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
  have htr : Thermal (R.append r hr.1) P' (r*noiseScale g h) :=
    Thermal.append hTh hr.1 g h hdisk G
  refine ⟨R.append r hr.1,P',hLeaf',hFib',⟨hS,heS⟩,⟨hR,hr.2⟩,?_,?_,?_,htr,?_⟩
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
  · intro g₁ g₂ z
    obtain ⟨ho,hc⟩ := hO g₁ g₂ z
    change (chart P (rawTrace g₁ g₂ i z l),
      e (center P (chart P (rawTrace g₁ g₂ i z l))) (actualW w z,actualG g₁ g₂ w z)) = _
    rw [ho,hc,←centerRay_eq_raw F g₁ g₂ i l hl z]
    exact congrArg (fun y => (obsTrace F hp g₁ g₂ i z l hl,y)) (he₀ g₁ g₂ z).symm

#print axioms actual_ancestral_fibre
#print axioms actual_endpoint_fibre
end
end ColdStartV13.VisitStackActualThermalWitness
