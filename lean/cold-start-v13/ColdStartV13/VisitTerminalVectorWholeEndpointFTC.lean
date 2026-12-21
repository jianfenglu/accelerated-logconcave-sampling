import ColdStartV13.VisitTerminalOriginalPairWholeSide
import ColdStartV13.VisitTerminalOriginalFixedHCarrier
import ColdStartV13.VisitTerminalGlobalEndpointFTC
namespace ColdStartV13.VisitTerminalVectorWholeEndpointFTC
open Set Filter Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalFrozenSide
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalOriginalMarks (pos raw)
open ColdStartV13.VisitTerminalOriginalPhaseVectors
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open ColdStartV13.VisitTerminalRowMarkMoments (idFour)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ComparisonMomentStep
open ColdStartV13.RelativeDeBruijn (densityLaw)
open scoped ENNReal NNReal ContDiff ProbabilityTheory MeasureTheory RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 2100000

/-- The original vector C_h difference is the signed integral of the
whole original raw basis test. The finite sum is put inside the original
law before taking any absolute or pricing p. -/
theorem actual {m d:ℕ}(μ:Measure (State d (m+1)))[IsProbabilityMeasure μ](hm:HasMoment μ)
    (f:State d (m+1)→ℝ)(_hμ:μ=densityLaw (vol d (m+1)) f)(hf:ContDiff ℝ 2 f)(hf₀:∀z,0<f z)
    (h4:fourth μ f≠⊤)(η:Fin m→ℝ)(i:Fin m)(hη:∑j,(η j)^2≤1/128)
    (J:Space d→ℝ){K:NNReal}(hJK:LipschitzWith K (gradient J)){p:ℝ}(hp:10≤p):
    let X:=Space d
    let γ:=stdGaussian X
    let τ:=μ.prod γ
    let ν:=τ.prod γ
    let e:=act η
    let l:=ldir η
    let R:=pair (d:=d) e l
    let S:=side (d:=d) (ncol η i)
    let κ:=condDistrib id S τ
    let b:=gain p
    let χ:=(rho η)⁻¹^2
    let P:=τ.map S
    let M:=fun h:ℝ=>MeasurableSpace.comap (fun z:Z m d×X=>(S z.1,
      VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2)) inferInstance
    let U:=fun z:Z m d=>position f J z.1
    let Z₀:=fun z:Z m d=>momentum f l z.1
    let F:=fun z:Z m d=>momentum f (e-l) z.1
    let CE:=fun h (G:Z m d→X)=>ν[(G ∘ Prod.fst)|M h]
    let C:=fun h=>∫z,⟪CE h U z,CE h Z₀ z+(1+h) • CE h F z⟫_ℝ ∂ν
    let D:=fun h j (z:(X×X)×X)=>dens (κ z.1) R b χ p h z.2*
      VisitTerminalPairVariation.price (κ z.1) R b χ p h z.2
        (fun x=>pos f (std j) (fun y=>fderiv ℝ J y (std j)) x.1)
        (fun x=>raw f l (std j) x.1) (fun x=>raw f (e-l) (std j) x.1)
    C (1/p)-C 0=∫h in Ioo 0 (1/p),∫z,∑j:Fin d,D h j z ∂P.prod (volume:Measure X):=by
  intro X γ τ ν e l R S κ b χ P M U Z₀ F CE C D
  let A:=Z m d
  let B:OrthonormalBasis (Fin d) ℝ X:=std
  let u:=fun (j:Fin d) (x:A)=>pos f (B j) (fun y=>fderiv ℝ J y (B j)) x.1
  let z₀:=fun (j:Fin d) (x:A)=>raw f l (B j) x.1
  let w:=fun (j:Fin d) (x:A)=>raw f (e-l) (B j) x.1
  let ρ:Measure ((X×X)×X):=P.prod volume
  let hMeasure:=volume.restrict (Ioc (0:ℝ) (1/p))
  have p₀:0<p:=by linarith
  have end₀:0≤1/p:=by positivity
  have hb:0<b:=VisitTerminalJointFactor.gain_pos p₀
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  obtain ⟨hv,hw⟩:=VisitTerminalGaussianHPrice.physical_window hp hb hχ hχ'
  obtain ⟨im,_,_,uC,u4⟩:=VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJK
  have ru:MemLp U 4 τ:=u4.comp_fst γ
  have rz:MemLp Z₀ 4 τ:=((im l).2).comp_fst γ
  have rw:MemLp F 4 τ:=((im (e-l)).2).comp_fst γ
  have mu:Continuous U:=uC.comp continuous_fst
  have mz:Continuous Z₀:=(im l).1.comp continuous_fst
  have mf:Continuous F:=(im (e-l)).1.comp continuous_fst
  have hU(j:Fin d):u j=(fun x=>⟪U x,B j⟫_ℝ):=by
    funext x
    unfold u U
    rw [position_test]
    have test(y:X):⟪gradient J y,B j⟫_ℝ=fderiv ℝ J y (B j):=toDual_symm_apply
    simp only [test]
  have hZ(j:Fin d):z₀ j=(fun x=>⟪Z₀ x,B j⟫_ℝ):=funext fun x=>(momentum_test f l x.1 (B j)).symm
  have hF(j:Fin d):w j=(fun x=>⟪F x,B j⟫_ℝ):=funext fun x=>(momentum_test f (e-l) x.1 (B j)).symm
  have su(j:Fin d):MemLp (u j) 4 τ:=(hU j).symm ▸ ru.inner_const (B j)
  have sz(j:Fin d):MemLp (z₀ j) 4 τ:=(hZ j).symm ▸ rz.inner_const (B j)
  have sw(j:Fin d):MemLp (w j) 4 τ:=(hF j).symm ▸ rw.inner_const (B j)
  have um(j:Fin d):Measurable (u j):=(hU j).symm ▸ (mu.inner continuous_const).measurable
  have zm(j:Fin d):Measurable (z₀ j):=(hZ j).symm ▸ (mz.inner continuous_const).measurable
  have wm(j:Fin d):Measurable (w j):=(hF j).symm ▸ (mf.inner continuous_const).measurable
  have mO(h:ℝ):Measurable (fun z:A×X=>(S z.1,
      VisitTerminalMarkedBayes.center b h (R z.1)+sqrt (var b χ p h) • z.2)):=by
    unfold VisitTerminalMarkedBayes.center
    fun_prop
  let ce:=fun h (g:A→ℝ)=>ν[(g ∘ Prod.fst)|M h]
  let Cj:=fun h j=>∫x,ce h (u j) x*(ce h (z₀ j) x+(1+h)*ce h (w j) x) ∂ν
  have cE (h:ℝ)(G:A→X)(g:A→ℝ)(iG:MemLp G 4 τ)(j:Fin d)(eq:g=fun x=>⟪G x,B j⟫_ℝ):
      (fun x=>⟪CE h G x,B j⟫_ℝ)=ᵐ[ν] ce h g:=by
    let T:=innerSL ℝ (B j)
    have H:=T.comp_condExp_comm (m:=M h) ((iG.comp_fst γ).integrable (by norm_num))
    have e₁:(T:X→ℝ) ∘ CE h G=(fun x:A×X=>⟪CE h G x,B j⟫_ℝ):=by
      funext x
      change ⟪B j,CE h G x⟫_ℝ=⟪CE h G x,B j⟫_ℝ
      exact real_inner_comm (CE h G x) (B j)
    have e₂:(T:X→ℝ) ∘ (G ∘ (Prod.fst:A×X→A))=g ∘ Prod.fst:=by
      funext x
      change ⟪B j,G x.1⟫_ℝ=g x.1
      rw [eq]
      exact real_inner_comm _ _
    change (T:X→ℝ) ∘ CE h G=ᵐ[ν] ν[(T:X→ℝ) ∘ (G ∘ (Prod.fst:A×X→A))|M h] at H
    rw [e₁,e₂] at H
    exact H
  have sc2(h:ℝ)(G:A→ℝ)(HG:MemLp G 4 τ):MemLp (ce h G) 2 ν:=
    OUProjection.memLp_condExp (mO h).comap_le ((HG.comp_fst γ).mono_exponent (by norm_num))
  have Csum(h:ℝ):C h=∑j:Fin d,Cj h j:=by
    have lhs:C h=∫x,∑j:Fin d,ce h (u j) x*(ce h (z₀ j) x+(1+h)*ce h (w j) x) ∂ν:=by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.2 (fun j=>cE h U (u j) ru j (hU j)),
        ae_all_iff.2 (fun j=>cE h Z₀ (z₀ j) rz j (hZ j)),
        ae_all_iff.2 (fun j=>cE h F (w j) rw j (hF j))] with x hu hz hw'
      rw [←B.sum_inner_mul_inner]
      refine Finset.sum_congr rfl (fun j _=>?_ )
      have e:⟪B j,CE h Z₀ x+(1+h) • CE h F x⟫_ℝ=
          ⟪CE h Z₀ x+(1+h) • CE h F x,B j⟫_ℝ:=real_inner_comm _ _
      rw [e,inner_add_left,real_inner_smul_left,hu j,hz j,hw' j]
    refine lhs.trans (integral_finsetSum Finset.univ (fun j _=>?_ ))
    exact (sc2 h (u j) (su j)).integrable_mul ((sc2 h (z₀ j) (sz j)).add
      ((sc2 h (w j) (sw j)).const_mul (1+h)))
  have r4:MemLp R 4 τ:=(idFour (prod_hasMoment hm (std_hasMoment (E:=X)))).continuousLinearMap_comp R
  let cs:=fun h j θ=>VisitTerminalPairedFTC.C (κ θ) R b χ p h (u j) (z₀ j) (w j)
  have csEq(h:ℝ)(hh:h∈Icc 0 (1/p))(j:Fin d):Integrable (cs h j) P ∧ Cj h j=∫y,cs h j y ∂P:=
    VisitTerminalOriginalPairWholeSide.actual τ S S.continuous.measurable R R.continuous.measurable (hv.trans_le (hw h hh).1)
      (u j) (z₀ j) (w j) (um j) (zm j) (wm j)
      ((su j).mono_exponent (by norm_num)) ((sz j).mono_exponent (by norm_num))
      ((sw j).mono_exponent (by norm_num))
  have ft(j:Fin d):Cj (1/p) j-Cj 0 j=∫h in Ioo 0 (1/p),∫z,D h j z ∂ρ:=by
    obtain ⟨_,H⟩:=VisitTerminalGlobalEndpointFTC.actual τ S S.continuous.measurable R R.continuous.measurable r4
      hp hb hχ hχ' (u j) (z₀ j) (w j) (um j) (zm j) (wm j) (su j) (sz j) (sw j)
    have h0:=csEq 0 ⟨le_rfl,end₀⟩ j
    have h1:=csEq (1/p) ⟨end₀,le_rfl⟩ j
    change (∫θ,cs (1/p) j θ-cs 0 j θ ∂P)=∫h in (0:ℝ)..(1/p),∫z,D h j z ∂ρ at H
    rw [integral_sub h1.1 h0.1,←h1.2,←h0.2,intervalIntegral.integral_of_le end₀,integral_Ioc_eq_integral_Ioo] at H
    exact H
  have iPrice(j:Fin d):Integrable (fun h=>∫z,D h j z ∂ρ) hMeasure:=
    (VisitTerminalActualGlobalHIntegrable.actual τ S S.continuous.measurable R R.continuous.measurable r4
      hp hb hχ hχ' (u j) (z₀ j) (w j) (um j) (zm j) (wm j) (su j) (sz j) (sw j)).integral_prod_left
  rw [Csum,Csum,←Finset.sum_sub_distrib]
  simp_rw [ft]
  simp only [←integral_Ioc_eq_integral_Ioo]
  rw [←integral_finsetSum Finset.univ (fun j _=>iPrice j)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro h ht
  have iL(j:Fin d):Integrable (D h j) ρ:=
    VisitTerminalActualFixedHIntegrable.actual τ S S.continuous.measurable R R.continuous.measurable r4
      hp hb hχ hχ' ⟨ht.1.le,ht.2⟩ (u j) (z₀ j) (w j) (um j) (zm j) (wm j)
      (su j) (sz j) (sw j)
  exact (integral_finsetSum Finset.univ (fun j _=>iL j)).symm
end
end ColdStartV13.VisitTerminalVectorWholeEndpointFTC
#print axioms ColdStartV13.VisitTerminalVectorWholeEndpointFTC.actual
