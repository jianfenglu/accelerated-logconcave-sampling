import ColdStartV13.VisitTerminalRootPrice
import ColdStartV13.VisitTerminalCenterBase
import ColdStartV13.VisitTerminalShearPrice
namespace ColdStartV13.VisitTerminalRawCenter
open Set
open ColdStartV13.VisitTerminalBlockPrice ColdStartV13.VisitTerminalCenterBudget ColdStartV13.VisitTerminalCenterBase
open ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalAllLayers ColdStartV13.VisitTerminalTreePrice
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitLocalRankTwoInverse ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GainActualForwardClock ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.VisitShift ColdStartV13.Quadrature ColdStartV13.QuadratureError
open scoped NNReal ContDiff
noncomputable section
set_option maxHeartbeats 600000
/-- On the *entire raw array*, every literal entering center (all terminal-tree rays)
has first derivative ≤4(j+1) and second derivative ≤512B(K+1)^2(j+1).
There is no sibling factor, factor involving min r, or depth product in this estimate. -/
theorem actual {d A K s:ℕ} {κ:ℝ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hsc:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hm:∀x,U x₀≤U x)
    (depth:ℕ) (hd:depth≤K) (i:Clock (s*A)) (hi:i∈rootIndices (s*A))
    (l:List (Clock (s*A))) (hl:l.length≤depth) :
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hm
    let b := D A K hK
    ∃ C:B (s*A) depth d→Space d,ContDiff ℝ 3 C ∧ Price C (lg l.length) (hs K l.length b) ∧
      (∀k,l.length≤k→∀x,C (earlier level k x)=C x) ∧
      ∀ g₁ g₂ (z:Input (s*A) (depth+1) d),C (source g₁ g₂ z)=rawCenter F g₁ g₂ i l z := by
  intro F b
  let p := s*A
  have hS := small hA hK hdy hCut
  induction l with
  | nil =>
    let v := node ((2^p)^2) i
    have hv := node_mem_unitInterval ((2^p)^2) i
    obtain ⟨e,he,heq,_,_⟩ := actual_initial_momentum_diffeomorphism_three (depth:=depth) hA hK hdy hCut hk hsc hU hLip x₀ hm v hv
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let δ := fun z:Space d×Space d=> -(∑ j,primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve z.1 z.2 j))
    obtain ⟨hδ,hP⟩ := ColdStartV13.VisitTerminalRootPrice.raw_root hA hK hdy hCut hk hU hsc hLip x₀ hm v hv
    let C := fun x:B p depth d=>x.1.1+(v/2) • (x.1.2+δ x.1)
    have hV : |v/2|≤1 := by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2]
    have hC : ContDiff ℝ 3 C := (contDiff_fst.comp contDiff_fst).add (((contDiff_snd.comp contDiff_fst).add ((hδ.of_le (by simp : (3:ℕ∞ω)≤ω)).comp contDiff_fst)).const_smul _)
    refine ⟨C,hC,start Prod.fst δ (v/2) hV hS fst_price hP,fun _ _ _=>rfl,?_⟩
    intro g₁ g₂ z
    change z.1.1+(v/2) • (comparisonZ g₁ g₂ z+ -(∑ j,primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve z.1.1 (comparisonZ g₁ g₂ z) j)))=_
    rw [←sub_eq_add_neg,←he]
    exact (heq g₁ g₂ z).symm.trans (rootReadout_node F g₁ g₂ i z)
  | cons j l ih =>
    have hl' : l.length<depth := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    obtain ⟨C,hC,hP,hearly,hraw⟩ := ih hl'.le
    let w := atNode i hi l hl'
    let r := radius (Precision.q A K) i l
    have hr := radius_bounds F.q_pos F.q_ceil i l
    let u := boxNode (outIndex j)
    let a₁ := r*tAt p ((Precision.q A K)^2) (outIndex j)
    let a₂ := r*θAt p ((Precision.q A K)^2) (Precision.bits A K s) (outIndex j)
    let R := fun x:B p depth d=>x.2 w
    let φ := fun z:Triple (Fin d)=>correction F hr.1 hr.2 u z.1 z.2
    let O := fun x:B p depth d=>R x+φ (C x,R x)
    let C' := fun x:B p depth d=>C x+a₁ • (O x).1+a₂ • (O x).2
    obtain ⟨hf,hfP⟩ := raw_pair hA hK hdy hCut hk hr.1 hr.2 hU hsc hLip x₀ hm u
    have hR : Price R 1 0 := Price.linear ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:N p depth=>Space d×Space d) w).comp (ContinuousLinearMap.snd ℝ (Space d×Space d) (N p depth→Space d×Space d))) (read_norm (S:=Space d×Space d) (B:=Space d×Space d) w)
    have hRC : ContDiff ℝ 3 R := (contDiff_apply ℝ (Space d×Space d) w).comp contDiff_snd
    have hOC : ContDiff ℝ 3 O := hRC.add ((hf.of_le (by simp : (3:ℕ∞ω)≤ω)).comp (hC.prodMk hRC))
    have hCC : ContDiff ℝ 3 C' := (hC.add ((contDiff_fst.comp hOC).const_smul _)).add ((contDiff_snd.comp hOC).const_smul _)
    have hg := geometry (sq_pos_of_pos F.q_pos) F.q_ceil F.L_floor (outIndex j)
    have ha₁ : |a₁|≤r := by
      rw [show |a₁|=r*|tAt p ((Precision.q A K)^2) (outIndex j)| by dsimp [a₁];rw [abs_mul,abs_of_pos hr.1]]
      apply mul_le_of_le_one_right hr.1.le
      rw [abs_of_nonneg (by linarith [hg.time_lo])]; linarith [hg.time_hi,hg.endpoint_bounds.2.1]
    have ha₂ : |a₂|≤r := by
      rw [show |a₂|=r*|θAt p ((Precision.q A K)^2) (Precision.bits A K s) (outIndex j)| by dsimp [a₂];rw [abs_mul,abs_of_pos hr.1]]
      apply mul_le_of_le_one_right hr.1.le
      refine hg.angle.trans ((div_le_iff₀ (by linarith [F.L_floor])).mpr ?_)
      have hh := pow_le_one₀ (sq_nonneg _) (F.q_ceil.trans (by norm_num)) (n:=2)
      linarith [F.L_floor]
    have hQ := VisitTerminalCenterStep.step C R φ a₁ a₂ (r:=⟨r,hr.1.le⟩) (B:=b) hr.1 hr.2 ha₁ ha₂ hP hR hfP
    have inc := increase (hl'.le.trans hd) hS
    refine ⟨C',hCC,hQ.enlarge inc.1 inc.2,?_,?_⟩
    · intro k hk' x
      have hlt : l.length<k := by simpa only [List.length_cons,Nat.succ_le_iff] using hk'
      have hrx : R (earlier level k x) = R x := by change (if level w<k then x.2 w else 0)=x.2 w; simp only [show level w<k from hlt,ite_true]
      change C (earlier level k x)+a₁ • (R (earlier level k x)+φ (C (earlier level k x),R (earlier level k x))).1+a₂ • (R (earlier level k x)+φ (C (earlier level k x),R (earlier level k x))).2=_
      rw [hrx,hearly k hlt.le]
    · intro g₁ g₂ z
      have hw := centerRay_eq_raw F g₁ g₂ i l hl'.le z
      change centerRay F g₁ g₂ w.val z=rawCenter F g₁ g₂ i l z at hw
      have H := actualLocalReadout_node F g₁ g₂ w.val (outIndex j) z
      have hw' : rayPath w.val=l := rayPath_rayAt i l hl'.le
      simp only [hw'] at H
      rw [hw] at H
      have hs : C (source g₁ g₂ z)=rawCenter F g₁ g₂ i l z := hraw _ _ _
      have hO : O (source g₁ g₂ z)=actualLocalReadout F g₁ g₂ w.val u z := by
        obtain ⟨e,href,hcalc,_,_⟩ := actual_local_block_diffeomorphism_three hA hK hdy hCut hk hsc hU hLip x₀ hm w.val u
        rw [href,hcalc,hw,hw']
        change R (source g₁ g₂ z)+φ (C (source g₁ g₂ z),R (source g₁ g₂ z))=_
        rw [hs]; rfl
      change C (source g₁ g₂ z)+a₁ • (O (source g₁ g₂ z)).1+a₂ • (O (source g₁ g₂ z)).2=_
      rw [hs,hO]
      change _=F.localSolve r hr.1 hr.2 (rawCenter F g₁ g₂ i l z) (comparisonW (nodePath i l) z) (comparisonG g₁ g₂ (nodePath i l) z) (outIndex j)
      simpa only [a₁,a₂,p,r,u,show w.val.2.1=i from rfl,actualW,actualG,hw'] using H.symm
end
end ColdStartV13.VisitTerminalRawCenter
#print axioms ColdStartV13.VisitTerminalRawCenter.actual

