import ColdStartV13.VisitTerminalActualHIntegration
namespace ColdStartV13.VisitTerminalDerivativeJointPrecision
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalPairedRow
open ColdStartV13.VisitTerminalMarkedBayes
open scoped ENNReal MeasureTheory ProbabilityTheory
noncomputable section
set_option maxHeartbeats 850000
variable {Θ A E:Type*}[MeasurableSpace Θ][MeasurableSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][MeasurableSpace E][BorelSpace E][FiniteDimensional ℝ E]
local notation "Q" => (Θ×(ℝ×ℝ))×E

/-- Measurability of the literal scalar original h-derivative carrier in
(Y,N), the two precision parameters (h,p), and the same physical output.
The conditional source kernel is fixed independently of h and p. -/
theorem actual (κ:Kernel Θ A)[IsMarkovKernel κ](R:A→E×E)(hR:Measurable R)
    (b:ℝ→ℝ)(hb:Measurable b)(χ:ℝ)
    (U Z F:A→ℝ)(hu:Measurable U)(hz:Measurable Z)(hf:Measurable F):
    let D:=fun x:Q=>dens (κ x.1.1) R (b x.1.2.2) χ x.1.2.2 x.1.2.1 x.2
    let S:=fun x:Q=>VisitTerminalPairVariation.price (κ x.1.1) R (b x.1.2.2) χ x.1.2.2 x.1.2.1 x.2 U Z F
    Measurable D ∧ Measurable S:=by
  intro D S
  let K:Kernel Q A:=κ.comap (fun x:Q=>x.1.1) (by fun_prop)
  let P:=fun x:Q=>x.1.2.2
  let H:=fun x:Q=>x.1.2.1
  let V:=fun x:Q×A=>score (b (P x.1)) χ (P x.1) (H x.1) (R x.2) x.1.2
  let W:=fun x:Q×A=>w (b (P x.1)) χ (P x.1) (H x.1) (R x.2) x.1.2
  have mP:Measurable P:=by dsimp [P];fun_prop
  have mH:Measurable H:=by dsimp [H];fun_prop
  have hV:Measurable V:=by
    dsimp [V,score,var,dvar,VisitTerminalRowLikelihood.residual]
    fun_prop (disch := assumption)
  have hW:Measurable W:=by
    dsimp [W,w,var,VisitTerminalRowLikelihood.residual]
    fun_prop (disch := assumption)
  let N:=fun x:Q=>num (κ x.1.1) R (b (P x)) χ (P x) (H x) x.2 (fun _=>1)
  have hN:Measurable N:=by
    have h:=hW.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)
    simpa only [N,num,W,mul_one,K,Kernel.comap_apply] using h.measurable
  have postM(G:Q×A→ℝ)(hG:Measurable G):
      Measurable (fun x:Q=>post (κ x.1.1) R (b (P x)) χ (P x) (H x) x.2 (fun a=>G (x,a))):=by
    have A:=((hW.mul hG).stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
    have mn:Measurable (fun x:Q=>num (κ x.1.1) R (b (P x)) χ (P x) (H x) x.2 (fun a=>G (x,a))):=by
      simpa only [num,W,K,Kernel.comap_apply,Pi.mul_apply] using A
    change Measurable ((fun x:Q=>num (κ x.1.1) R (b (P x)) χ (P x) (H x) x.2 (fun a=>G (x,a)))/N)
    exact mn.div hN
  have mQ:=postM V hV
  have mJ(U':A→ℝ)(hU':Measurable U'):Measurable (fun x:Q=>post (κ x.1.1) R (b (P x)) χ (P x) (H x) x.2 U'):=
    postM (fun w=>U' w.2) (hU'.comp measurable_snd)
  have mJQ(U':A→ℝ)(hU':Measurable U'):Measurable (fun x:Q=>post (κ x.1.1) R (b (P x)) χ (P x) (H x) x.2 (fun a=>U' a*V (x,a))):=
    postM (fun w=>U' w.2*V w) ((hU'.comp measurable_snd).mul hV)
  have mD:Measurable D:=by
    unfold D dens
    exact Measurable.mul (by unfold HeatEquation.prefactor var;fun_prop (disch := assumption)) hN
  have mS:Measurable S:=by
    have aU:=mJ U hu
    have aZ:=mJ Z hz
    have aF:=mJ F hf
    have bU:=mJQ U hu
    have bZ:=mJQ Z hz
    have bF:=mJQ F hf
    have ma:Measurable (fun x:Q=>dvar (b (P x)) χ (H x)):=by unfold dvar;fun_prop
    have mv:Measurable (fun x:Q=>var (b (P x)) χ (P x) (H x)):=by unfold var;fun_prop
    change Measurable (fun x:Q=>VisitTerminalPairVariation.price (κ x.1.1) R (b (P x)) χ (P x) (H x) x.2 U Z F)
    unfold VisitTerminalPairVariation.price
    have mc:Measurable (fun x:Q=>-(Module.finrank ℝ E:ℝ)*dvar (b (P x)) χ (H x)/
        (2*var (b (P x)) χ (P x) (H x))):=(ma.const_mul _).div (mv.const_mul 2)
    have t:Measurable (fun x:Q=>1+H x):=measurable_const.add mH
    have z:=aZ.add (t.mul aF)
    exact (((mc.sub mQ).mul (aU.mul z)).add (bU.mul z)).add
      (aU.mul ((bZ.add (t.mul bF)).add aF))
  exact ⟨mD,mS⟩
end
end ColdStartV13.VisitTerminalDerivativeJointPrecision
#print axioms ColdStartV13.VisitTerminalDerivativeJointPrecision.actual
