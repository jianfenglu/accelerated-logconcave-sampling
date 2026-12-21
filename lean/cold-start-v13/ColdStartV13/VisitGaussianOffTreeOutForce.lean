import ColdStartV13.VisitGaussianOffTreePostfit
import ColdStartV13.VisitGaussianOffTreeInitialSlice

namespace ColdStartV13.VisitGaussianOffTreeOutForce
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.QuadratureTensor
open ColdStartV13.VisitCoefficients ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GainSkewScalar
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianOffTreePostfit ColdStartV13.VisitGaussianOffTreeInitialSlice
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitGaussianInitialMismatch (rms mono_lip)
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonImpulseGrowth
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E

def fOut (C:Data d) (r R:ℝ) (x w:E):E:=
  C.frame.force (r*R) (x+(r*endpoint R) • w)

theorem fOut_axis (C:Data d) (r R:ℝ) (hR:0<R) (hR1:R≤1/2) (x w:E):
    fOut C r R x w=axisForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r x (endpoint R) w:=by
  have hS:(endpoint R)^2=1-R^2:=by
    unfold endpoint
    exact Real.sq_sqrt (by nlinarith only [sq_nonneg R,pow_le_one₀ hR.le (hR1.trans (by norm_num)) (n:=2)])
  have hρ:Real.sqrt (1-(endpoint R)^2)=R:=by rw [hS,show 1-(1-R^2)=R^2 by ring,Real.sqrt_sq hR.le]
  simp only [fOut,VisitCoefficientPhysicalCube.native_force,axisForce,hρ]

theorem clock_cont (C:Data d) {r R δ:ℝ} (h:Valid C r R δ) (x:E):
    Continuous (fun z=>fittedClock C h x 0 false true z):=by
  obtain ⟨_,hR⟩:=rhs_lip C r R x
  have hS:=solve_lipschitz _ _ (force_lip C h) (budget C h).1 (contracts C h)
  have hF(j:Cube C.p):Continuous (fun z=>forceFit C h x z j):=
    ((force_lip C h j).comp ((pi_eval_lipschitz j).comp (hS.comp hR))).continuous
  exact continuous_fst.add (continuous_finsetSum _ (fun j _=>
    (hF j).const_smul (thetaW C.p r δ R C.L 0 1 (1/2) j)))

set_option maxHeartbeats 900000 in
theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{dim:ℕ}(C:Data dim),Amin≤C.A→∀{r R δ:ℝ}(h:Valid C r R δ),
      let Vd:=V (Fin dim)
      let γ:=stdGaussian Vd
      ∃A φ Ψ,Genuine C r R δ A φ Ψ ∧ ∀x:Vd,
        let D:=fun w=>fOut C r R x (fittedClock C h x 0 false true (w,0))-
          axisForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
            r x (endpoint R) (φ x w)
        MemLp D 2 γ ∧ rms γ D≤(base C)⁻¹^target:=by
  obtain ⟨Amin,T⟩:=VisitGaussianOffTreePostfit.actual target
  refine ⟨Amin,?_⟩
  intro d C hA r R δ h Vd γ
  let μ:=γ.prod γ
  obtain ⟨A,φ,Ψ,HG,hφ,H⟩:=T C hA h
  refine ⟨A,φ,Ψ,HG,?_⟩
  intro x D
  obtain ⟨Y,Q,_,_,_,_,HV⟩:=H x
  let P:=fun z:Vd×Vd=>fittedClock C h x 0 false true z
  let T₀:=fun z:Vd×Vd=>φ x z.1
  let Z₀:=fun z:Vd×Vd=>P z-T₀ z
  let F:=fOut C r R x
  let W:=fun z:Vd×Vd=>F (P z)-F (T₀ z)
  have h0:(0:ℝ)∈unit:=by norm_num [unit]
  have eP(z:Vd×Vd):trueClock (φ x) (Ψ x) 0 false true z=T₀ z:=by
    simp only [trueClock,VisitFreshSignedEndpoint.read,(HG.2.2.2 x).1,Bool.false_eq_true,ite_true,ite_false,T₀]
  have hZ:MemLp Z₀ 2 μ ∧ rms μ Z₀≤(base C)⁻¹^target:=by
    have src:=HV 0 h0 false false true
    have eq:(fun z=>fittedClock C h x 0 false true z-trueClock (φ x) (Ψ x) 0 false true z)=Z₀:=
      funext (fun z=>congrArg (fun w=>P z-w) (eP z))
    simpa only [Bool.false_eq_true,ite_false,eq] using src
  have hr:=radius_pos C h
  have hR:=ratio_pos C h
  have hrs:r*R≤1:=((mul_le_of_le_one_right hr.le (h.ratio_hi.trans (by norm_num))).trans h.radius_hi)
  have hLip:=C.frame.force_lip (mul_pos hr hR) hrs
  have hP:Continuous P:=clock_cont C h x
  have hT₀:Continuous T₀:=(hφ x).continuous.comp continuous_fst
  have hShift:Continuous (fun w:Vd=>x+(r*endpoint R) • w):=
    continuous_const.add ((continuous_id:Continuous (fun w:Vd=>w)).const_smul (r*endpoint R))
  have hF:Continuous F:=hLip.continuous.comp hShift
  have hs:0≤endpoint R:=Real.sqrt_nonneg _
  have hrs₁:r*endpoint R≤1:=((mul_le_of_le_one_right hr.le (endpoint_le_one R)).trans h.radius_hi)
  have hnorm(z:Vd×Vd):‖W z‖≤‖Z₀ z‖:=by
    have HN:=hLip.norm_sub_le (x+(r*endpoint R) • P z) (x+(r*endpoint R) • T₀ z)
    change ‖W z‖≤(C.frame.lip:ℝ)*‖(x+(r*endpoint R) • P z)-(x+(r*endpoint R) • T₀ z)‖ at HN
    rw [add_sub_add_left_eq_sub,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le hs)] at HN
    exact HN.trans ((mul_le_of_le_one_left (norm_nonneg _) hrs₁).trans'
      (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hr.le hs) (norm_nonneg _))
        (by rw [(VisitCoefficientLocalCPrecision.frame_price C).1];exact C.pars.2.1)))
  have hW:MemLp W 2 μ:=hZ.1.norm.mono'
    ((hF.comp hP).sub (hF.comp hT₀)).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ hnorm)
  have hMono:rms μ W≤rms μ Z₀:=by
    simpa only [NNReal.coe_one,one_mul] using
      mono_lip μ 1 W Z₀ hW hZ.1 (fun z=>by simpa only [NNReal.coe_one,one_mul] using hnorm z)
  have hrms:rms μ W≤(base C)⁻¹^target:=hMono.trans hZ.2
  have he:(fun z:Vd×Vd=>D z.1)=W:=by
    funext z
    change F (fittedClock C h x 0 false true (z.1,0))-
      axisForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a) r x (endpoint R) (φ x z.1)=W z
    rw [←fOut_axis C r R hR h.ratio_hi]
    rw [fittedClock,fitted_initial C h x z.1 0 z.2]
    rfl
  have hContD:Continuous D:=by
    have hp:Continuous (fun w:Vd=>P (w,0)):=hP.comp (continuous_id.prodMk continuous_const)
    have hC:Continuous (fun w:Vd=>F (φ x w)):=
      hF.comp (hφ x).continuous
    have eq:D=(fun w=>F (P (w,0))-F (φ x w)):=by
      funext w
      exact congrFun he (w,0)
    rw [eq]
    exact (hF.comp hp).sub hC
  have hm:MeasurePreserving (Prod.fst:Vd×Vd→Vd) μ γ:=measurePreserving_fst
  have hW':MemLp (D ∘ Prod.fst) 2 μ:=by rw [show D ∘ Prod.fst=W from he];exact hW
  have hD:MemLp D 2 γ:=by
    rw [←hm.map_eq]
    exact (memLp_map_measure_iff hContD.stronglyMeasurable.aestronglyMeasurable hm.measurable.aemeasurable).2 hW'
  have eqR:rms μ (D ∘ Prod.fst)=rms γ D:=by
    unfold rms
    rw [eLpNorm_comp_measurePreserving hContD.stronglyMeasurable.aestronglyMeasurable hm]
  refine ⟨hD,?_⟩
  rw [←eqR,show D ∘ Prod.fst=W from he]
  exact hrms
end
end ColdStartV13.VisitGaussianOffTreeOutForce

#print axioms ColdStartV13.VisitGaussianOffTreeOutForce.actual
