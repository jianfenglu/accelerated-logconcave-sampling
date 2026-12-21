import ColdStartV13.VisitTerminalTrueCurvaturePrice
namespace ColdStartV13.VisitTerminalCombinedRoughCap
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalProjectedLaw (cost)
open scoped ENNReal ProbabilityTheory
noncomputable section
set_option maxHeartbeats 650000
variable {X Q E:Type*}[MeasurableSpace X][MeasurableSpace Q]
    [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
    [MeasurableSpace E][BorelSpace E]

def rms (μ:Measure X)(u:X→E):ℝ:=∫x,‖u x‖^2 ∂μ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem add_sq (u v:E):‖u+v‖^2≤2*‖u‖^2+2*‖v‖^2:=by
  have h:=pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  nlinarith only [h,sq_nonneg (‖u‖-‖v‖)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem sub_smul_sq {b:ℝ}(hb:|b|≤1)(u v:E):‖u-b • v‖^2≤2*‖u‖^2+2*‖v‖^2:=by
  have hn:‖b • v‖≤‖v‖:=by
    rw [norm_smul,Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (norm_nonneg v)
  have h:=add_sq u (-(b • v))
  rw [←sub_eq_add_neg,norm_neg] at h
  have hs:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  linarith only [h,hs]

theorem same_law (μ:Measure X)[IsProbabilityMeasure μ](T:X→Q)(mT:Measurable T)
    (K:Q→E→L[ℝ]E)(mK:StronglyMeasurable K){a b:ℝ}(ha:0≤a)(ha₁:a≤1)
    (bK:∀x,‖K x‖≤√a)(hb:|b|≤1)
    (U F Z:X→E)(mZ:Measurable Z)(iZ:MemLp Z 2 μ)
    (u δ h z:X→E)(iu:MemLp u 2 μ)(iδ:MemLp δ 2 μ)(ih:MemLp h 2 μ)
    (eU:μ[U|MeasurableSpace.comap T inferInstance]=ᵐ[μ] fun x=>u x+δ x)
    (eF:μ[F|MeasurableSpace.comap T inferInstance]=ᵐ[μ] fun x=>h x-b • (u x+δ x))
    (eZ:μ[Z|MeasurableSpace.comap T inferInstance]=ᵐ[μ] z):
    cost μ T U+cost μ T F+2*cost μ T (fun x=>K (T x) (Z x))+3*a*cost μ T F
      ≤18*(rms μ u+rms μ δ+rms μ h+rms μ z):=by
  let w:=fun x=>u x+δ x
  let f:=fun x=>h x-b • w x
  have h0:cost μ T U=rms μ w:=integral_congr_ae (eU.mono (fun _ e=>congrArg (fun q:E=>‖q‖^2) e))
  have h1:cost μ T F=rms μ f:=integral_congr_ae (eF.mono (fun _ e=>congrArg (fun q:E=>‖q‖^2) e))
  have h2:cost μ T Z=rms μ z:=integral_congr_ae (eZ.mono (fun _ e=>congrArg (fun q:E=>‖q‖^2) e))
  have h3:cost μ T (fun x=>K (T x) (Z x))≤a*cost μ T Z:=
    VisitTerminalTrueCurvaturePrice.source_bound μ T mT id measurable_id K mK ha bK Z mZ iZ
  have iw:MemLp w 2 μ:=iu.add iδ
  have iF:MemLp f 2 μ:=ih.sub (iw.const_smul _)
  have sq (g:X→E)(ig:MemLp g 2 μ):Integrable (fun x=>‖g x‖^2) μ:=
    ig.integrable_norm_pow (by norm_num : (2:ℕ)≠0)
  have nu(g:X→E):0≤rms μ g:=integral_nonneg (fun _=>sq_nonneg _)
  have H0:rms μ w≤2*rms μ u+2*rms μ δ:=by
    unfold rms
    rw [←integral_const_mul,←integral_const_mul,←integral_add ((sq _ iu).const_mul 2) ((sq _ iδ).const_mul 2)]
    exact integral_mono (sq _ iw) (((sq _ iu).const_mul 2).add ((sq _ iδ).const_mul 2)) (fun x=>add_sq (u x) (δ x))
  have H1:rms μ f≤2*rms μ h+2*rms μ w:=by
    unfold rms
    rw [←integral_const_mul,←integral_const_mul,←integral_add ((sq _ ih).const_mul 2) ((sq _ iw).const_mul 2)]
    exact integral_mono (sq _ iF) (((sq _ ih).const_mul 2).add ((sq _ iw).const_mul 2))
      (fun x=>sub_smul_sq hb (h x) (w x))
  rw [h0,h1]
  rw [h2] at h3
  have H2:(1+3*a)*rms μ f≤4*rms μ f:=
    mul_le_mul_of_nonneg_right (by linarith) (nu f)
  have H3:a*rms μ z≤rms μ z:=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right ha₁ (nu z)
  nlinarith only [H0,H1,H2,H3,h3,nu u,nu δ,nu h,nu z]
end
end ColdStartV13.VisitTerminalCombinedRoughCap
#print axioms ColdStartV13.VisitTerminalCombinedRoughCap.same_law
