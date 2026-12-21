import ColdStartV13.VisitGaussianFixedOrbitVectorOrder
import ColdStartV13.VisitGaussianClockIdent
import ColdStartV13.VisitGaussianJointPhysicalClock
import ColdStartV13.VisitGrid
import ColdStartV13.VisitShift

open Set MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.ForceMixing ColdStartV13.GainFieldLipschitz
open ColdStartV13.GainSkewScalar
open ColdStartV13.VisitShift ColdStartV13.VisitGrid
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowBlockLift ColdStartV13.V13GainPhysicalRows
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.VisitGaussianJointPhysicalClock ColdStartV13.VisitGaussianClockIdent
open ColdStartV13.VisitGaussianClockKernel ColdStartV13.VisitGaussianPhysicalInverse
open ColdStartV13.VisitGaussianClockPairLaw ColdStartV13.VisitGaussianNoiseCut
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.VisitGaussianActualSpareRead
open ColdStartV13.VisitGaussianLocalNumeric ColdStartV13.VisitGaussianClockInterpolate

namespace ColdStartV13.VisitGaussianPhysicalVectorClockOrder
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E"=>V ι
local notation "X"=>V (Option Bool×ι)
local notation "W"=>V (Bool×ι)
local notation "Path"=>C(UnitInterval,E)
local notation "I"=>Icc (0:ℝ) 1
local notation "Γ"=>Measure.prod (stdGaussian E) (stdGaussian E)

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1700000 in
/-- At fixed center the original Gaussian clock is chosen once for the
whole manuscript rectangle at any admissible radius ratio and speed. Its order-L force moment is independently
available before any interpolation or fit transfer. -/
theorem actual {U:E→ℝ} {κ a r R δ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hR:0<R) (hR1:R≤1/2)
    (ha32:a≤(1/2:ℝ)^5) (hGrade0:|δ| * a * r≤(R/2)^2) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x:E) (p L:ℕ) (hL:5≤L):
    let s:=endpoint R
    let F:=scaledPotential U a
    let μ:=gibbs F
    ∃ S:(E×E)→ℝ→E, ∃ φ:E≃E,
      (∀w,φ w=S (x,w) s) ∧
      (∀w,S w 0=w.2 ∧ ∀v∈Icc 0 s,HasDerivWithinAt (S w)
        (-r • axisForce μ F r w.1 v (S w v)) (Icc 0 s) v) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
      let V:=fun w:E×E=>δ • (M w.1 w.2,meanForce μ F r x-axisForce μ F r x s (φ w.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀w,Ψ 0 w=w) ∧
        (∀u∈I,MeasurePreserving (Ψ u) Γ Γ ∧ ∀w,HasDerivAt (fun v=>Ψ v w) (V (Ψ u w)) u) ∧
        ∀ v∈I,∀ z∈I,
          let t:=time p R v
          let θ:=tilt R (L:ℝ) z
          ∀Y Q:X→Path,
            (∀b,Y b=affine r t θ b+orderedOp r t θ (Q b)) →
            (∀b u,Q b u=posteriorForce F (width r t θ u) (Y b u)) →
            ∀u∈I,
              let D:=fun w:E×E=>iteratedDerivWithin L
                (fun j=>Q (packed (r⁻¹ • x) (Ψ j w).1 (Ψ j w).2) ⟨1,by norm_num⟩) I u
              MemLp D 2 Γ ∧
                (∫w,‖D w‖^2 ∂Γ)≤(Fintype.card ι:ℝ)*(G L)^(10*L):=by
  intro s F μ
  have hR2:R^2≤(1/2:ℝ)^2:=pow_le_pow_left₀ hR.le hR1 2
  have hPos:0<1-R^2:=by linarith
  have hs:0<s:=Real.sqrt_pos.mpr hPos
  have hsSq:s^2=1-R^2:=Real.sq_sqrt hPos.le
  have hs1:s<1:=by nlinarith only [hsSq,sq_pos_of_pos hR,hs]
  let ρ:=Real.sqrt (1-s^2)/2
  have hρeq:ρ=R/2:=by
    dsimp [ρ]
    rw [hsSq,show 1-(1-R^2)=R^2 by ring,Real.sqrt_sq hR.le]
  have hρ:0<ρ:=by rw [hρeq]; positivity
  have hρ1:ρ≤1:=by rw [hρeq]; linarith
  have ha1:a≤1:=ha32.trans (by norm_num)
  have hsm:a*3≤1/8:=by norm_num at ha32 ⊢;linarith
  have hSmall:a*(r*s)^2≤1/8:=by
    have hRS:r*s≤1:=((mul_le_of_le_one_right hr.le hs1.le).trans hr1)
    have hRS2:(r*s)^2≤1:=pow_le_one₀ (mul_nonneg hr.le hs.le) hRS
    exact (mul_le_of_le_one_right ha.le hRS2).trans (ha32.trans (by norm_num))
  have hGrade:|δ| * a * r≤ρ^2:=hρeq.symm ▸ hGrade0
  obtain ⟨S,φ,hφ,hS,_hφc,hV,hstat,Ψ,h₀,_hJ,hΨ⟩:=
    physical_orbit hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x δ
  let bfield:=fun w:E=>meanForce μ F r x-axisForce μ F r x s (φ w)
  let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
  let V:=fun w:E×E=>δ • (M w.1 w.2,bfield w.1)
  let K:=restricted (entries (clockMatrix S x s δ φ)) x twoCoordinates twoCoordinates
  have hp(u)(hu:u∈I):MeasurePreserving (Ψ u) Γ Γ:=
    ⟨(hΨ u hu).2.1.continuous.measurable,(hΨ u hu).1⟩
  have hdψ(u)(hu:u∈I)(w:E×E):HasDerivAt (fun v=>Ψ v w) (V (Ψ u w)) u:=
    ((hΨ u hu).2.2 w).1
  have HK:=selected_velocity S x s δ φ bfield hρ hV hstat
  have HC:=conjugate ρ K V HK.2 Ψ hp hdψ
  let P:=fun u w=>join (Ψ u (cut w))
  refine ⟨S,φ,hφ,hS,Ψ,h₀,fun u hu=>⟨hp u hu,hdψ u hu⟩,?_⟩
  intro v hv z hz t θ Y Q hY hQ u hu D
  have hT:0≤t ∧ t≤s:=time_bounds p R hv.1 hv.2
  have hGeom:Geometry R (L:ℝ) t θ:=
    ⟨hR,hR1,by exact_mod_cast (show 2≤L by omega),hT.1,hT.2,
      tilt_abs (by exact_mod_cast (show 0<L by omega)) hz.1 hz.2⟩
  have hRad:=hGeom.radial_bounds
  have hd:t^2+θ^2<1:=by
    have hh:0<Real.sqrt (1-t^2-θ^2):=(div_pos hR (by norm_num)).trans_le hRad.2.2.1
    have H:=Real.sqrt_pos.mp hh
    linarith
  have hrad:ρ≤Real.sqrt (1-t^2-θ^2):=hρeq.symm ▸ hRad.2.2.1
  let Λ:ℝ:=2^20*((L:ℝ)+1)^3
  let A:ℝ:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
  let D₀:=fun w:W=>iteratedDerivWithin L
    (fun j=>Q (includeBlock none (r⁻¹ • x)+twoBlocks (P j w)) ⟨1,by norm_num⟩) I u
  have H:=VisitGaussianFixedOrbitVectorOrder.actual hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 hSmall
    S hS x φ hφ δ ha1 hGrade hsm hd Y Q hY hQ (r⁻¹ • x) L (by omega) hrad P HK.1 HC.1 HC.2 u hu
  have h0:MemLp D₀ 2 (gaussian (Bool×ι)) ∧ (∫w,‖D₀ w‖^2 ∂gaussian (Bool×ι))≤
      (Fintype.card ι:ℝ)*Kprice Λ 192 A (L-1):=H
  have he:D=D₀ ∘ join:=by
    funext w
    dsimp only [D,D₀,Function.comp_apply,P]
    simp only [cut_join,packed_join]
  have hmem:MemLp D 2 Γ:=he.symm ▸ h0.1.comp_measurePreserving join_pres
  have hmap:Measure.map (join (ι:=ι)) Γ=gaussian (Bool×ι):=join_pres.map_eq
  have hm:AEStronglyMeasurable (fun w=>‖D₀ w‖^2) (Measure.map (join (ι:=ι)) Γ):=by
    rw [hmap]
    exact h0.1.aestronglyMeasurable.norm.pow 2
  have hI:=integral_map join_pres.measurable.aemeasurable hm
  rw [hmap] at hI
  have HCnum:=clock_ceiling (L:=L) (by omega) hρ.le hρ1 ha.le ha1 hr.le hr1
  let k:=L-5
  have hKL:k+5≤L:=by dsimp [k];omega
  have hLk:k+4=L-1:=by dsimp [k];omega
  have hpNum:Kprice Λ 192 A (L-1)≤(G L)^(10*L):=by
    rw [←hLk]
    exact (le_add_of_nonneg_left (show 0≤2*Kprice Λ 192 A (k+3) by unfold Kprice;positivity)).trans
      (VisitGaussianLocalNumeric.clock hKL (le_trans (by norm_num : (0:ℝ)≤1) HCnum.1) HCnum.2.2.2.2.2.1
        HCnum.2.2.2.2.1 HCnum.2.2.2.2.2.2)
  refine ⟨hmem,?_⟩
  rw [he]
  exact hI.symm.le.trans (h0.2.trans (mul_le_mul_of_nonneg_left hpNum (by positivity)))

/-- Literal off-tree clock budget. A₀ ≥ 22 in the manuscript gives a ≤ q²². -/
theorem schedule_grade {q a r δ R:ℝ} (hq:0<q) (hq' : q≤1/2)
    (hr:0≤r) (hδ:0≤δ) (ha:a≤q^22) (hτ:r*δ≤(q⁻¹)^16) (hRQ:q^2≤R) :
    |δ| * a*r≤(R/2)^2 := by
  calc
    _ = a*(r*δ) := by rw [abs_of_nonneg hδ]; ring
    _ ≤ q^22*(q⁻¹)^16 := mul_le_mul ha hτ (mul_nonneg hr hδ) (pow_nonneg hq.le _)
    _ = q^6 := by field_simp [ne_of_gt hq]
    _ = q^4*q^2 := by ring
    _ ≤ q^4*(1/2:ℝ)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le hq' 2) (pow_nonneg hq.le _)
    _ = (q^2/2)^2 := by ring
    _ ≤ (R/2)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2

#print axioms schedule_grade
end
end ColdStartV13.VisitGaussianPhysicalVectorClockOrder
#print axioms ColdStartV13.VisitGaussianPhysicalVectorClockOrder.actual
