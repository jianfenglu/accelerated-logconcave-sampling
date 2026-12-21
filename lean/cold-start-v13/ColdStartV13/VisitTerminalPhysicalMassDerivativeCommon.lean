import ColdStartV13.VisitTerminalIntegratedPhysicalBracket
import Mathlib.MeasureTheory.Measure.OpenPos

/- Exact source component VisitTerminalHCommonDerivative. -/
namespace ColdStartV13.VisitTerminalHCommonDerivative
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 500000
variable {B:Type*}[MeasurableSpace B]

/-- The two true terminal scalar carriers may be identified at each h
using separate conull sets. Fubini and continuity identify their entire
h paths on one conull set of original side/output pairs, and hence their
literal ordinary h derivatives on the live interior. -/
theorem actual (m:Measure B)[SFinite m]{p:ℝ}(hp:0<p)
    (A C:ℝ→B→ℝ)(mA:Measurable (Function.uncurry A))(mC:Measurable (Function.uncurry C))
    (eq:∀h∈Icc 0 (1/p),A h=ᵐ[m] C h)
    (cont:∀ᵐ z∂m,ContinuousOn (fun h=>A h z) (Icc 0 (1/p)) ∧
      ContinuousOn (fun h=>C h z) (Icc 0 (1/p))):
    ∀ᵐ z∂m,EqOn (fun h=>A h z) (fun h=>C h z) (Icc 0 (1/p)) ∧
      ∀h∈Ioo 0 (1/p),deriv (fun t=>A t z) h=deriv (fun t=>C t z) h:=by
  let ν:Measure ℝ:=volume.restrict (Icc 0 (1/p))
  have mes:MeasurableSet {x:ℝ×B | A x.1 x.2=C x.1 x.2}:=measurableSet_eq_fun mA mC
  have ae:∀ᵐ h∂ν,∀ᵐ z∂m,A h z=C h z:=
    (ae_restrict_mem (μ:=volume) measurableSet_Icc).mono eq
  have e:∀ᵐ z∂m,∀ᵐ h∂ν,A h z=C h z:=(Measure.ae_ae_comm mes).1 ae
  filter_upwards [e,cont] with z hz hc
  have ne:(0:ℝ)≠1/p:=ne_of_lt (one_div_pos.mpr hp)
  have hEq:=Measure.eqOn_Icc_of_ae_eq (μ:=(volume:Measure ℝ)) ne hz hc.1 hc.2
  refine ⟨hEq,?_⟩
  intro h hh
  have hi:∀ᶠt in 𝓝 h,t∈Icc (0:ℝ) (1/p):=Icc_mem_nhds hh.1 hh.2
  have he:(fun t=>A t z)=ᶠ[𝓝 h] (fun t=>C t z):=hi.mono hEq
  exact he.deriv_eq
end
end ColdStartV13.VisitTerminalHCommonDerivative
#print axioms ColdStartV13.VisitTerminalHCommonDerivative.actual

/- Exact source component VisitTerminalMassPhysicalNormalization. -/
namespace ColdStartV13.VisitTerminalMassPhysicalNormalization
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood (var num post denom)
open ColdStartV13.VisitTerminalPairedRow (dens weightedPair)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
variable {A E:Type*}[MeasurableSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

/-- At the true scalar momentum projection, the conservative density
carrier is exactly beta times the native raw weighted product. The same
positive observation density occurs on both sides. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](R:A→E×E)(mR:Measurable R)
    (U Z F:A→ℝ){β χ p h:ℝ}(hv:0<var β χ p h)(q o:E)
    (eq:β*(post μ R β χ p h o Z+(1+h)*post μ R β χ p h o F)=
      inner ℝ q o+normal μ R β χ p h q o):
    mass μ R U β χ p h o*(inner ℝ q o+normal μ R β χ p h q o)=
      β*weightedPair μ R β χ p h o U Z F:=by
  have n:0<num μ R β χ p h o (fun _=>1):=denom R mR hv o
  rw [←eq]
  unfold mass weightedPair dens post
  field_simp [n.ne']
end
end ColdStartV13.VisitTerminalMassPhysicalNormalization
#print axioms ColdStartV13.VisitTerminalMassPhysicalNormalization.actual

/- Exact source component VisitTerminalPhysicalPairMeas. -/
namespace ColdStartV13.VisitTerminalPhysicalPairMeas
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood (var num post w residual)
open ColdStartV13.VisitTerminalPairedRow (weightedPair dens)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalPosteriorMixedMass (s)
open ColdStartV13.VisitTerminalKernelContinuity (sp)
open ColdStartV13.HeatEquation (prefactor)
open scoped ProbabilityTheory RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {Θ A E:Type*}[MeasurableSpace Θ][MeasurableSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
local notation "Q" => ℝ×(Θ×E)

/-- Both literal original scalar product carrier versions jointly
measurable in h and in the same side/row coordinates. Only then may one
use fixed-time a.e. identities to compare their h derivatives. -/
theorem actual (κ:Kernel Θ A)[IsMarkovKernel κ](R:A→E×E)(mR:Measurable R)
    (β χ p:ℝ)(q:E)(U Z F:A→ℝ)(mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F):
    let X:=fun h (x:Θ×E)=>mass (κ x.1) R U β χ p h x.2*(inner ℝ q x.2+normal (κ x.1) R β χ p h q x.2)
    let Y:=fun h (x:Θ×E)=>β*weightedPair (κ x.1) R β χ p h x.2 U Z F
    Measurable (Function.uncurry X) ∧ Measurable (Function.uncurry Y):=by
  intro X Y
  let k:Kernel Q A:=κ.comap (fun x:Q=>x.2.1) (measurable_fst.comp measurable_snd)
  let W:=fun z:Q×A=>w β χ p z.1.1 (R z.2) z.1.2.2
  have mW:Measurable W:=by dsimp [W,w,VisitTerminalRowLikelihood.residual,var];fun_prop
  have G (D:Q×A→ℝ)(mD:Measurable D):
      Measurable (fun x:Q=>num (κ x.2.1) R β χ p x.1 x.2.2 (fun a=>D (x,a))) :=by
    have f:=((mW.mul mD).stronglyMeasurable.integral_kernel_prod_right' (κ:=k)).measurable
    simpa only [num,W,k,Kernel.comap_apply,Pi.mul_apply] using f
  have N:=G (fun _=>1) measurable_const
  have postM(D:Q×A→ℝ)(mD:Measurable D):
      Measurable (fun x:Q=>post (κ x.2.1) R β χ p x.1 x.2.2 (fun a=>D (x,a))) :=by
    let L:=fun x:Q=>num (κ x.2.1) R β χ p x.1 x.2.2 (fun a=>D (x,a))
    let B:=fun x:Q=>num (κ x.2.1) R β χ p x.1 x.2.2 (fun _=>1)
    change Measurable (L/B)
    exact (G D mD).div N
  have mS:Measurable (fun z:Q×A=>s β χ p z.1.1 z.1.2.2 q (R z.2)):=by
    unfold s sp VisitTerminalRowLikelihood.residual var
    fun_prop
  have P:=postM _ mS
  have mPref:Measurable (fun x:Q=>prefactor E (var β χ p x.1)):=by
    unfold prefactor var;fun_prop
  have mCoord:Measurable (fun x:Q=>inner ℝ q x.2.2):=by fun_prop
  have mShift:Measurable (fun x:Q=>1+x.1):=measurable_const.add measurable_fst
  have H0:=G (U ∘ Prod.snd) (mU.comp measurable_snd)
  have H1:=postM (U ∘ Prod.snd) (mU.comp measurable_snd)
  have H2:=postM (Z ∘ Prod.snd) (mZ.comp measurable_snd)
  have H3:=postM (F ∘ Prod.snd) (mF.comp measurable_snd)
  constructor
  · exact (mPref.mul H0).mul (mCoord.add P)
  · exact ((mPref.mul N).mul (H1.mul (H2.add (mShift.mul H3)))).const_mul β
end
end ColdStartV13.VisitTerminalPhysicalPairMeas
#print axioms ColdStartV13.VisitTerminalPhysicalPairMeas.actual
