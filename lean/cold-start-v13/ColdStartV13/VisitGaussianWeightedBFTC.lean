import ColdStartV13.V13SignedAngularIntervalDivergence

open Set Filter MeasureTheory
open scoped Topology ContDiff
open ColdStartV13.SignedAngularIntervalDivergence
namespace ColdStartV13.VisitGaussianWeightedBFTC
noncomputable section
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
local notation "I"=>Icc (0:ℝ) 1

/-- A genuine material derivative with one continuous spatial derivative
updates the full vector spatial derivative on the whole closed clock.
Only C¹ of the actual mixed material field is used, rather than a C²
assumption about a separately chosen orbit. -/
theorem within_spatial_B (Q M:ℝ→X→Y)
    (hM:ContinuousOn (fun p:ℝ×X=>M p.1 p.2) (I ×ˢ univ))
    (hDx:ContinuousOn (fun p:ℝ×X=>fderiv ℝ (M p.1) p.2) (I ×ˢ univ))
    (hMD:∀t∈I,Differentiable ℝ (M t)) (hQ₀:Differentiable ℝ (Q 0))
    (hTime:∀t∈I,∀p,HasDerivWithinAt (fun v=>Q v p) (M t p) I t)
    (u:ℝ) (hu:u∈I) (x:X):
    HasDerivWithinAt (fun t=>fderiv ℝ (Q t) x) (fderiv ℝ (M u) x) I u:=by
  let c:=fun t:ℝ=>(projIcc (0:ℝ) 1 zero_le_one t:ℝ)
  let L:=fun t=>M (c t)
  have hc:Continuous c:=continuous_subtype_val.comp continuous_projIcc
  have hci(t:ℝ):c t∈I:=(projIcc (0:ℝ) 1 zero_le_one t).2
  have hce(t:ℝ)(ht:t∈I):c t=t:=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  let P:=fun q:ℝ×X=>(c q.1,q.2)
  have hP:Continuous P:=(hc.comp continuous_fst).prodMk continuous_snd
  have hPi:MapsTo P univ (I ×ˢ (univ:Set X)):=fun q _=>⟨hci q.1,mem_univ _⟩
  have hL:Continuous (fun p:ℝ×X=>L p.1 p.2):=
    continuousOn_univ.mp (hM.comp hP.continuousOn hPi)
  have hLD:Continuous (fun p:ℝ×X=>fderiv ℝ (L p.1) p.2):=
    continuousOn_univ.mp (hDx.comp hP.continuousOn hPi)
  have hLs(t:ℝ):Differentiable ℝ (L t):=hMD (c t) (hci t)
  have hQe(t:ℝ)(ht:t∈I):Q t=fun p=>Q 0 p+∫s in (0:ℝ)..t,L s p:=by
    funext p
    have hsub:Icc (0:ℝ) t ⊆ I:=fun s hs=>⟨hs.1,hs.2.trans ht.2⟩
    have hcont₀:ContinuousOn (fun s=>Q s p) I:=fun s hs=>(hTime s hs p).continuousWithinAt
    have hcont:ContinuousOn (fun s=>Q s p) (Icc (0:ℝ) t):=hcont₀.mono hsub
    have hd(s:ℝ)(hs:s∈Ioo (0:ℝ) t):HasDerivWithinAt (fun v=>Q v p) (L s p) (Ioi s) s:=by
      have hsi:s∈I:=⟨hs.1.le,hs.2.le.trans ht.2⟩
      have hd':HasDerivAt (fun v=>Q v p) (M s p) s:=
        (hTime s hsi p).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
      simpa only [L,hce s hsi] using (hd'.hasDerivWithinAt (s:=Ioi s))
    have hi:∫s in (0:ℝ)..t,L s p=Q t p-Q 0 p:=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont hd
        ((hL.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
    rw [hi]
    abel
  let T:=fun t=>fderiv ℝ (L t) x
  have hT:Continuous T:=hLD.comp (continuous_id.prodMk continuous_const)
  have hBe(t:ℝ)(ht:t∈I):
      fderiv ℝ (Q t) x=fderiv ℝ (Q 0) x+∫s in (0:ℝ)..t,T s:=by
    rw [hQe t ht]
    exact (((hQ₀ x).hasFDerivAt).add (c1_interval L hL hLD hLs x)).fderiv
  have hTI:HasDerivAt (fun t=>∫s in (0:ℝ)..t,T s) (T u) u:=
    intervalIntegral.integral_hasDerivAt_right (hT.intervalIntegrable _ _)
      hT.stronglyMeasurable.stronglyMeasurableAtFilter hT.continuousAt
  have he:T u=fderiv ℝ (M u) x:=by change fderiv ℝ (M (c u)) x=_;rw [hce u hu]
  exact (he ▸ ((hTI.const_add (fderiv ℝ (Q 0) x)).hasDerivWithinAt (s:=I)).congr_of_mem
    (fun t ht=>hBe t ht) hu)
/-- Joint C¹ of the exact material velocity on any open tube gives
the closed-clock transfer, including center as a spatial direction. -/
theorem of_joint_velocity (Q M:ℝ→X→Y) (J:Set ℝ) (hJ:IsOpen J) (hIJ:I⊆J)
    (hM:ContDiffOn ℝ 1 (fun p:ℝ×X=>M p.1 p.2) (J ×ˢ univ))
    (hQ₀:Differentiable ℝ (Q 0))
    (hT:∀t∈I,∀x,HasDerivWithinAt (fun v=>Q v x) (M t x) I t)
    (u:ℝ) (hu:u∈I) (x:X):
    HasDerivWithinAt (fun t=>fderiv ℝ (Q t) x) (fderiv ℝ (M u) x) I u:=by
  let F:=fun p:ℝ×X=>M p.1 p.2
  let R:X→L[ℝ](ℝ×X):=ContinuousLinearMap.inr ℝ ℝ X
  have hO:IsOpen (J ×ˢ (univ:Set X)):=hJ.prod isOpen_univ
  have hE(p:ℝ×X)(hp:p∈J ×ˢ (univ:Set X)):
      fderiv ℝ (M p.1) p.2=(fderiv ℝ F p).comp R:=by
    have hAt:DifferentiableAt ℝ F p:=(hM.contDiffAt (hO.mem_nhds hp)).differentiableAt one_ne_zero
    have hIn:HasFDerivAt (fun z:X=>(p.1,z)) R p.2:=hasFDerivAt_prodMk_right p.1 p.2
    have hDF:HasFDerivAt F (fderiv ℝ F p) (p.1,p.2):=hAt.hasFDerivAt
    exact (hDF.comp p.2 hIn).fderiv
  have hDx:ContinuousOn (fun p:ℝ×X=>fderiv ℝ (M p.1) p.2) (J ×ˢ univ):=
    ((hM.continuousOn_fderiv_of_isOpen hO le_rfl).clm_comp continuousOn_const).congr hE
  have hSub:(I ×ˢ (univ:Set X))⊆J ×ˢ univ:=fun p hp=>⟨hIJ hp.1,hp.2⟩
  exact within_spatial_B Q M (hM.continuousOn.mono hSub) (hDx.mono hSub)
    (fun t ht p=>(hM.contDiffAt (hO.mem_nhds ⟨hIJ ht,mem_univ _⟩)).differentiableAt one_ne_zero
      |>.comp p ((hasFDerivAt_prodMk_right t p).differentiableAt))
    hQ₀ hT u hu x
end
end ColdStartV13.VisitGaussianWeightedBFTC
#print axioms ColdStartV13.VisitGaussianWeightedBFTC.within_spatial_B
#print axioms ColdStartV13.VisitGaussianWeightedBFTC.of_joint_velocity
