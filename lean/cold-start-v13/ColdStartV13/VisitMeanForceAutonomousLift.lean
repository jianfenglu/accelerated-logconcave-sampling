import ColdStartV13.GainLinearGrowthFlow

/-! Nonautonomous characteristics by adjoining the time coordinate.
The inverse is restricted to the true time tag; no projection of an
arbitrary augmented inverse is assumed to be a raw-array bijection. -/
namespace ColdStartV13.VisitMeanForceAutonomousLift
open Set ContinuousLinearMap
open ColdStartV13.GainLinearGrowthFlow
open scoped Topology NNReal
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem actual (V:ℝ×E→E) (hV:ContDiff ℝ 1 V) (C B:ℝ≥0)
    (hB:∀q:ℝ×E,‖V q‖≤(C:ℝ)*‖q‖+B):
    let I:=Ioo (-1:ℝ) 2
    ∃ F:ℝ→E≃E, (∀x,F 0 x=x) ∧
      (∀t∈I,∀x,HasDerivAt (fun s=>F s x) (V (t,F t x)) t) ∧
      ContDiffOn ℝ 1 (fun q:ℝ×E=>F q.1 q.2) (I×ˢuniv) ∧
      ContDiffOn ℝ 1 (fun q:ℝ×E=>(F q.1).symm q.2) (I×ˢuniv):=by
  intro I
  let U:=fun q:ℝ×E=>((1:ℝ),V q)
  have hU:ContDiff ℝ 1 U:=contDiff_const.prodMk hV
  have hUB (q:ℝ×E):‖U q‖≤(C:ℝ)*‖q‖+(B+1:ℝ≥0):=by
    change max ‖(1:ℝ)‖ ‖V q‖≤(C:ℝ)*‖q‖+(B+1:ℝ≥0)
    rw [norm_one,max_le_iff,NNReal.coe_add,NNReal.coe_one]
    exact ⟨by linarith [(show 0≤(C:ℝ)*‖q‖ by positivity),B.coe_nonneg], (hB q).trans (by linarith)⟩
  obtain ⟨e,_,heD,heF,heI⟩:=autonomous_linear_growth_characteristics U hU C (B+1) hUB
    (a:=(-1:ℝ)) (b:=2) (by norm_num)
  let A:=fun t (y:ℝ×E)=>e t ((e 0).symm y)
  let R:=fun t (y:ℝ×E)=>e 0 ((e t).symm y)
  have h0:(0:ℝ)∈I:=by norm_num [I]
  have hA0 (q:ℝ×E):A 0 q=q:=(e 0).apply_symm_apply q
  have hAR (t:ℝ) (q:ℝ×E):A t (R t q)=q:=by simp [A,R]
  have hRA (t:ℝ) (q:ℝ×E):R t (A t q)=q:=by simp [A,R]
  have hI:IsOpen I:=isOpen_Ioo
  have hDer (t:ℝ) (ht:t∈I) (q:ℝ×E):
      HasDerivAt (fun s=>A s q) (U (A t q)) t:=
    (heD ((e 0).symm q) t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hTagA (t:ℝ) (ht:t∈I) (q:ℝ×E):(A t q).1=q.1+t:=by
    let f:=fun s=>(A s q).1
    have hf (s:ℝ) (hs:s∈I):HasDerivAt f 1 s:=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt s (hDer s hs q)
    obtain ⟨c,hc⟩:=hI.exists_eq_add_of_deriv_eq (f:=f) (g:=id) isPreconnected_Ioo
      (fun s hs=>(hf s hs).differentiableAt.differentiableWithinAt)
      differentiable_id.differentiableOn
      (fun s hs=>(hf s hs).deriv.trans (hasDerivAt_id s).deriv.symm)
    have h₀:=hc h0
    change (A 0 q).1=0+c at h₀
    rw [hA0,zero_add] at h₀
    have ht':(A t q).1=t+c:=hc ht
    rw [←h₀,add_comm] at ht'
    exact ht'
  have hTagR (t:ℝ) (ht:t∈I) (q:ℝ×E):(R t q).1=q.1-t:=by
    have hh:=hTagA t ht (R t q)
    rw [hAR] at hh
    linarith
  let F:ℝ→E≃E:=fun t=>if ht:t∈I then
    ⟨fun x=>(A t (0,x)).2,fun y=>(R t (t,y)).2,
    fun x=>by
      have ha:A t ((0:ℝ),x)=(t,(A t (0,x)).2):=
        Prod.ext (by simpa only [zero_add] using hTagA t ht (0,x)) rfl
      exact congrArg Prod.snd ((congrArg (R t) ha.symm).trans (hRA t (0,x))),
    fun y=>by
      have hr:R t (t,y)=((0:ℝ),(R t (t,y)).2):=
        Prod.ext (by simpa only [sub_self] using hTagR t ht (t,y)) rfl
      exact congrArg Prod.snd ((congrArg (A t) hr.symm).trans (hAR t (t,y)))⟩
    else Equiv.refl E
  have hF (t:ℝ) (ht:t∈I) (x:E):F t x=(A t (0,x)).2:=by simp [F,ht]
  have hRi (t:ℝ) (ht:t∈I) (x:E):(F t).symm x=(R t (t,x)).2:=by simp [F,ht]
  have hcE (t:ℝ) (ht:t∈I):ContDiff ℝ 1 (e t:ℝ×E→ℝ×E):=by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact ((heF (t,x) ⟨ht,trivial⟩).contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).comp x
      (contDiff_const.prodMk contDiff_id).contDiffAt
  have hcI (t:ℝ) (ht:t∈I):ContDiff ℝ 1 (e t).symm:=by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact ((heI (t,x) ⟨ht,trivial⟩).contDiffAt ((hI.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).comp x
      (contDiff_const.prodMk contDiff_id).contDiffAt
  refine ⟨F,fun x=>by rw [hF 0 h0,hA0],fun t ht x=>?_,?_,?_⟩
  · have hA: A t ((0:ℝ),x)=(t,F t x):=
      Prod.ext (by simpa only [zero_add] using hTagA t ht (0,x)) (hF t ht x).symm
    have hd:HasDerivAt (fun s=>(A s (0,x)).2) (V (t,F t x)) t:=by
      have hd:=(ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t (hDer t ht (0,x))
      change HasDerivAt (fun s=>(A s (0,x)).2) (V (A t (0,x))) t at hd
      rwa [hA] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds ht] with s hs
    exact hF s hs x
  · let Z:=fun q:ℝ×E=>(q.1,(e 0).symm (0,q.2))
    have hZ:ContDiff ℝ 1 Z:=contDiff_fst.prodMk ((hcI 0 h0).comp
      (contDiff_const.prodMk contDiff_snd))
    have hMaps:MapsTo Z (I×ˢ univ) (I×ˢ univ):=fun _ hq=>⟨hq.1,trivial⟩
    apply (contDiff_snd.comp_contDiffOn (heF.comp hZ.contDiffOn hMaps)).congr
    intro q hq
    exact hF q.1 hq.1 q.2
  · let Z:=fun q:ℝ×E=>(q.1,q)
    have hZ:ContDiff ℝ 1 Z:=contDiff_fst.prodMk contDiff_id
    have hMaps:MapsTo Z (I×ˢ univ) (I×ˢ univ):=fun _ hq=>⟨hq.1,trivial⟩
    apply (contDiff_snd.comp_contDiffOn ((hcE 0 h0).comp_contDiffOn
      (heI.comp hZ.contDiffOn hMaps))).congr
    intro q hq
    exact hRi q.1 hq.1 q.2

end
end ColdStartV13.VisitMeanForceAutonomousLift
#print axioms ColdStartV13.VisitMeanForceAutonomousLift.actual
