import ColdStartV13.V0903ClockOriginalTransverse
import ColdStartV13.V0903ClockProjectedEnergy
import ColdStartV13.V0903QuantitativeBody
import ColdStartV13.VisitStackAuxiliaryBPActualUpperMoments
import ColdStartV13.VisitStackAuxiliaryBPSamePhysicalCE
import ColdStartV13.VisitStackAuxiliaryBPPackedDensityLaw

/-! Every old physical transverse row has the actual full-tree finite-p
array Eβ as its conditional vector, not merely an equally priced test.
Both densities are on the same measured old/spare-observed law. -/
namespace ColdStartV13.V0903ClockRemainderActualE
open MeasureTheory ProbabilityTheory Real ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack unpack equiv)
open ColdStartV13.VisitTerminalCalibratedDirect (hi)
open ColdStartV13.VisitTerminalPaddedFrame (C act ldir rho rho_price)
open ColdStartV13.VisitSparePhysical (precisionGain spareGain observedColumn)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.V0903ClockTransverseRows (transverse coord coefficient)
open ColdStartV13.V0903ClockOriginalTransverse (bodyRow)
open ColdStartV13.V0903QuantitativeArray (E)
open ColdStartV13.VisitStackAuxiliaryBPPackMarks (haar)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalNativeUpperScores (read)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section
variable {d n:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "B" => Block d n
local notation "γ" => stdGaussian X

set_option maxHeartbeats 1000000 in
theorem actual (μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)(df:ContDiff ℝ 2 f)(pf:∀x,0<f x)
    (muf:μ=densityLaw (vol d (n+1)) f)
    (J:X→ℝ)(hJ:Differentiable ℝ J)(η:Fin n→ℝ)(hm:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)(C₁:S≃S)(hc:ContDiff ℝ 3 C₁)
    (hiC:ContDiff ℝ 3 C₁.symm)(hs:∀y,peek (Fin.last n) (C₁ y)=peek (Fin.last n) y)
    (ht:∀y w,C₁ (y+atom (Fin.last n) w)=C₁ y+atom (Fin.last n) w)(r:C n):
    let e:=spareCompletion η
    let _σ:=spareGain e (Fin.last n) (precisionGain p)
    let b:=observedColumn e (Fin.last n) (precisionGain p)
    let g:=obs C₁ (raw k b)
    let ν:=densityLaw (vol d (n+1)) g
    let O:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last n)) η p
    let Z:=fun y=>momentum f r y-inner ℝ r (act η) • momentum f (ldir η) y
    let a:=bodyRow r
    let W:=fun x:B=>(lift (Fin.snoc a 0)).adjoint (E g J k p b C₁ (unpack x))
    (μ.prod γ).map O=ν.map pack →
    Integrable Z μ → Integrable W (ν.map pack) →
    MemLp (id:B→B) 2 (ν.map pack) →
    (μ.prod γ)[Z ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ] W ∘ O:=by
  intro e σ b g ν O Z a W law iZ iW hId
  let j:=Fin.last n
  let τ:=sqrt (1-σ^2)
  let R:=rho η*σ
  have hf0:=raw_jets k hk pk b
  let m:=vol d (n+1)
  let :m.IsAddHaarMeasure:=by dsimp [m,vol];infer_instance
  have hg0:=VisitFullArrayChart.positive_C2_density_of_chart m C₁ hc hiC _ hf0.1 hf0.2
  have hg:ContDiff ℝ 2 g:=hg0.2.1
  have pg:∀x,0<g x:=hg0.2.2
  have hβ:=precisionGain_bounds hp
  have hr:0<rho η:=(rho_price η hm).1
  have hr2:(rho η)^2=1-∑i,(η i)^2:=by
    simp only [rho,spareCompletion,Fin.snoc_last];rw [sq_sqrt (by linarith)]
  have rad:0<(precisionGain p)^2-(1-(rho η)^2):=by rw [hr2];linarith only [hβ.2.1,hm]
  have hs0:0<σ:=div_pos (sqrt_pos.mpr rad) hr
  have hsEq:σ=sqrt ((precisionGain p)^2-(1-(rho η)^2))/rho η:=rfl
  have hs2:σ^2≤1:=by
    rw [hsEq,div_pow,sq_sqrt rad.le,div_le_iff₀ (pow_pos hr 2)]
    linarith only [hβ.2.2]
  have hst:σ^2+τ^2=1:=by dsimp only [τ];rw [sq_sqrt (sub_nonneg.mpr hs2)];ring
  let P:=f ∘ unpack (d:=d) (m:=n)
  let Q:=g ∘ unpack (d:=d) (m:=n)
  let M:=densityLaw (haar d n) P
  let N:=densityLaw (haar d n) Q
  have hM:μ.map pack=M:=by rw [muf];exact VisitStackAuxiliaryBPPackMarks.density f df.continuous.measurable
  have hN:ν.map pack=N:=VisitStackAuxiliaryBPPackMarks.density g hg.continuous.measurable
  let :IsProbabilityMeasure M:=hM ▸ ((Measure.isProbabilityMeasure_map_iff
    (equiv d n).continuous.measurable.aemeasurable).2 (inferInstance:IsProbabilityMeasure μ))
  let T:B×X→L[ℝ]B:=read σ τ
  have hT:(M.prod γ).map T=N:=VisitStackAuxiliaryBPPackedDensityLaw.packed μ ν f g
    df.continuous.measurable hg.continuous.measurable muf rfl η p law
  have lo(q:X)(x:B):transverse P a η (rho η) q x=inner ℝ (Z (unpack x)) q:=
    (V0903ClockOriginalTransverse.tested f df pf η hm r x q).symm
  have hi(q:X)(x:B):transverse Q a η R q x=inner ℝ (W x) q:=by
    change _=inner ℝ ((lift (Fin.snoc a 0)).adjoint (E g J k p b C₁ (unpack x))) q
    rw [adjoint_inner_left]
    exact (V0903QuantitativeBody.actual C₁ hc hiC hs ht J hJ η a hp k hk pk x q (mul_ne_zero hr.ne' hs0.ne')).symm
  have cZ:Continuous Z:=by
    apply V0903ClockTransverseRows.continuous_of_tests
    intro q
    have c:Continuous ((transverse P a η (rho η) q) ∘ pack):=
      (V0903ClockTransverseRows.continuous_transverse P (df.comp (equiv d n).symm.contDiff)
        (fun z=>pf _) a η (rho η) q).comp (equiv d n).continuous
    apply c.congr
    intro z
    simpa only [Function.comp_apply,show unpack (pack z)=z from (equiv d n).left_inv z] using lo q (pack z)
  have cW:Continuous W:=by
    apply V0903ClockTransverseRows.continuous_of_tests
    intro q
    exact (V0903ClockTransverseRows.continuous_transverse Q (hg.comp (equiv d n).symm.contDiff)
      (fun z=>pg _) a η R q).congr (hi q)
  apply VisitStackAuxiliaryBPSamePhysicalCE.actual μ η p Z W cZ cW iZ
  intro q
  let S' := innerSL ℝ q
  have ibot:Integrable (transverse P a η (rho η) q) M:=by
    rw [←hM]
    have cc := V0903ClockTransverseRows.continuous_transverse P (df.comp (equiv d n).symm.contDiff)
      (fun z=>pf _) a η (rho η) q
    have mp : Measurable (pack (d:=d) (m:=n)) := (equiv d n).continuous.measurable
    apply (integrable_map_measure cc.stronglyMeasurable.aestronglyMeasurable mp.aemeasurable).2
    apply (S'.integrable_comp iZ).congr
    filter_upwards with z
    change inner ℝ q (Z z) = transverse P a η (rho η) q (pack z)
    rw [lo,show unpack (pack z)=z from (equiv d n).left_inv z]
    exact real_inner_comm (Z z) q
  have itop:Integrable (transverse Q a η R q) N:=by
    rw [←hN]
    apply (S'.integrable_comp iW).congr
    filter_upwards with z
    change inner ℝ q (W z) = transverse Q a η R q z
    rw [hi]; exact real_inner_comm (W z) q
  let d₀:=(-coefficient a η/R) • q
  let Y:=X×(Fin n→X)
  let D:B→L[ℝ]ℝ:=(∑i,a i • ((innerSL ℝ q).comp
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ X (Fin n→X)).comp (ContinuousLinearMap.fst ℝ Y X)))))+
    (innerSL ℝ d₀).comp (ContinuousLinearMap.snd ℝ Y X)
  let : IsProbabilityMeasure (ν.map pack) := hN.symm ▸ (hT ▸
    ((Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).2 (inferInstance:IsProbabilityMeasure (M.prod γ))))
  have iD:Integrable (fun x:B=>coord a q x.1+inner ℝ x.2 d₀) N:=by
    rw [←hN]
    apply ((hId.continuousLinearMap_comp D).integrable (by norm_num)).congr
    filter_upwards with x
    simp only [D,coord,_root_.add_apply,sum_apply,smul_apply,
      ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd',innerSL_apply_apply,smul_eq_mul,id_eq]
    exact congrArg₂ (·+·) (Finset.sum_congr rfl (fun i _=>congrArg (fun z:ℝ=>a i*z)
      (real_inner_comm (x.1.2 i) q))) (real_inner_comm x.2 d₀)
  have c:=V0903ClockTransverseRows.tested (haar d n) P Q (df.comp (equiv d n).symm.contDiff)
    (fun z=>pf _) (hg.comp (equiv d n).symm.contDiff) (fun z=>pg _) a η q hr.ne' hs0.ne' hst hT ibot itop iD
  change (M.prod γ)[(fun z:B×X => transverse P a η (rho η) q z.1)|MeasurableSpace.comap T inferInstance]
    =ᵐ[M.prod γ] fun z:B×X=>transverse Q a η R q (T z) at c
  rw [←hM] at c
  simpa only [lo,hi] using c

private theorem packedBody_memLp {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (G:Fin n→Ω→X) (hG:∀i,MemLp (G i) 2 μ):
    MemLp (fun y=>V0903ClockBodyTensor.pack (fun i=>G i y)) 2 μ:=by
  let L:Fin n→X→L[ℝ]VisitTerminalComplementLift.vec (Option (Fin (n+1))×Fin d):=
    fun i=>VisitTerminalComplementLift.lift (J:=Fin d) (VisitTerminalPaddedFrame.init i)
  have each(i:Fin n):MemLp ((L i) ∘ G i) 2 μ:=(L i).comp_memLp' (hG i)
  change MemLp (fun y=>∑i:Fin n, L i (G i y)) 2 μ
  exact memLp_finsetSum Finset.univ (f:=fun i=>(L i) ∘ G i) (fun i _=>each i)

set_option maxHeartbeats 900000 in
/-- At each actual finite precision, the cost of the *simultaneous* old
transverse field is paid by the square of the one full upper array.
The source fourth moment is used only to justify conditional expectations. -/
theorem upper (μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)(df:ContDiff ℝ 2 f)(pf:∀x,0<f x)
    (muf:μ=densityLaw (vol d (n+1)) f)
    (hM:ExponentialSquareMoment.HasMoment μ)(h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (J:X→ℝ)(hJ:Differentiable ℝ J)(η:Fin n→ℝ)(hm:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)(C₁:S≃S)(hc:ContDiff ℝ 3 C₁)
    (hiC:ContDiff ℝ 3 C₁.symm)(hs:∀y,peek (Fin.last n) (C₁ y)=peek (Fin.last n) y)
    (ht:∀y w,C₁ (y+atom (Fin.last n) w)=C₁ y+atom (Fin.last n) w):
    let e:=spareCompletion η
    let b:=observedColumn e (Fin.last n) (precisionGain p)
    let g:=obs C₁ (raw k b)
    let ν:=densityLaw (vol d (n+1)) g
    let O:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last n)) η p
    let Z:=fun i:Fin n=>fun y:S=>momentum f (VisitTerminalPaddedFrame.init i) y-
      inner ℝ (VisitTerminalPaddedFrame.init i) (act η) • momentum f (ldir η) y
    let D:=fun y:S=>V0903ClockBodyTensor.pack fun i=>Z i y
    let U:=E g J k p b C₁
    (μ.prod γ).map O=ν.map pack →
    Measurable U → Integrable U ν →
    ENNReal.ofReal (VisitTerminalProjectedLaw.cost (μ.prod γ) O (D ∘ Prod.fst))≤
      ∫⁻ y,ENNReal.ofReal (‖U y‖^2) ∂ν:=by
  intro e b g ν O Z D U law mU iU
  let em:S≃ᵐB:=(equiv d n).toHomeomorph.toMeasurableEquiv
  let P:=μ.prod γ
  let T:=fun z:S×X=>U (unpack (O z))
  have mo:Measurable O:=by unfold O hi;fun_prop
  have hId:MemLp (id:B→B) 2 (ν.map pack):=by
    rw [←law]
    have l4:MemLp O 4 (μ.prod γ):=VisitStackAuxiliaryBPActualUpperMoments.actual μ hM η p
    have l2:MemLp O 2 (μ.prod γ):=l4.mono_exponent (by norm_num)
    exact (memLp_map_measure_iff (g:=(id:B→B)) (f:=O) (μ:=μ.prod γ) continuous_id.aestronglyMeasurable mo.aemeasurable).2 l2
  have ha:=VisitTerminalOriginalPhaseVectors.actual μ hM f df pf h4 (fun _:X=>(0:ℝ))
    (K:=0) (by simpa only [gradient_fun_const'] using (LipschitzWith.const (0:X):LipschitzWith 0 (fun _:X=>(0:X))))
  have lp(i:Fin n):MemLp (Z i) 2 μ:=
    ((ha.1 (VisitTerminalPaddedFrame.init i)).2.sub ((ha.1 (ldir η)).2.const_smul (inner ℝ (VisitTerminalPaddedFrame.init i) (act η)))).mono_exponent (by norm_num)
  have dlp:MemLp D 2 μ:=packedBody_memLp μ Z lp
  have proj(i:Fin n)(w:A):
      (lift (Fin.snoc (bodyRow (VisitTerminalPaddedFrame.init i)) 0)).adjoint w=
        ComparisonPhysicalDraws.readBlock i.castSucc w:=by
    change (lift (Fin.snoc (fun j:Fin n=>(VisitTerminalPaddedFrame.init i) (some j.castSucc)) 0)).adjoint w=_
    rw [←V0903ClockBodyTensor.native_read (VisitTerminalPaddedFrame.init i) w,V0903ClockBodyTensor.read]
    simp [VisitTerminalPaddedFrame.init,VisitTerminalPaddedFrame.ax,PiLp.single_apply,ite_smul]
  have scalar (i:Fin n):P[Z i ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[P]
      fun z=>ComparisonPhysicalDraws.readBlock i.castSucc (T z):=by
    have iw:Integrable (fun x:B=>ComparisonPhysicalDraws.readBlock i.castSucc (U (unpack x))) (ν.map pack):=by
      apply (integrable_map_equiv em _).2
      change Integrable (fun y=>ComparisonPhysicalDraws.readBlock i.castSucc (U (em.symm (em y)))) ν
      simp only [MeasurableEquiv.symm_apply_apply]
      exact (ComparisonPhysicalDraws.readBlock i.castSucc).integrable_comp iU
    have ei:=actual μ f df pf muf J hJ η hm hp k hk pk C₁ hc hiC hs ht (VisitTerminalPaddedFrame.init i)
    have eqw:(fun x:B=>(lift (Fin.snoc (bodyRow (VisitTerminalPaddedFrame.init i)) 0)).adjoint (U (unpack x)))=
        fun x:B=>ComparisonPhysicalDraws.readBlock i.castSucc (U (unpack x)):=funext (fun x=>proj i _)
    have iw':Integrable (fun x:B=>(lift (Fin.snoc (bodyRow (VisitTerminalPaddedFrame.init i)) 0)).adjoint (U (unpack x))) (ν.map pack):=by
      rw [eqw];exact iw
    have v:=ei law ((lp i).integrable (by norm_num : 1≤(2:ENNReal))) iw' hId
    exact v.mono (fun z hz=>hz.trans (proj i _))
  have ce:=V0903ClockBodyTensor.ce P (MeasurableSpace.comap O inferInstance) (fun i=>Z i ∘ Prod.fst)
    T (fun i=>((lp i).integrable (by norm_num)).comp_fst γ) scalar
  let F:=fun y:S=>V0903ClockBodyTensor.pack fun i:Fin n=>ComparisonPhysicalDraws.readBlock i.castSucc (U y)
  have mF:Measurable F:=by unfold F V0903ClockBodyTensor.pack;fun_prop
  have eF:=V0903ClockProjectedEnergy.actual P ν O mo em (D ∘ Prod.fst) (dlp.comp_fst γ) F mF law ce
  rw [eF]
  exact lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (V0903ClockBodyTensor.bounded (U y)))

end
end ColdStartV13.V0903ClockRemainderActualE
#assert_standard_axioms ColdStartV13.V0903ClockRemainderActualE.actual
#assert_standard_axioms ColdStartV13.V0903ClockRemainderActualE.upper

#print axioms ColdStartV13.V0903ClockRemainderActualE.upper
