import ColdStartV13.VisitMeanForceWeightedHeatCore
import Mathlib.Analysis.Convex.Deriv

namespace ColdStartV13.VisitMeanForceHeatCoupling
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.HeatEquation ColdStartV13.HeatFlowVelocity ColdStartV13.HeatTail
open ColdStartV13.SourceShiftedPlane ColdStartV13.ScoreAlgebra ColdStartV13.ShiftedPlaneAlgebra
open ColdStartV13.VisitMeanForceWeightedGap ColdStartV13.VisitMeanForceHeatReference
open ColdStartV13.PosteriorFisherEnvelope
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Supporting slope for the real-space heat force, obtained along the
literal segment from differentiability and convexity. -/
theorem support {V : E→ℝ} (hV : Differentiable ℝ V) (hc : ConvexOn ℝ univ V)
    (x y : E) : V x+inner ℝ (gradient V x) (y-x)≤V y := by
  let v := y-x
  let f := fun t : ℝ=>V (x+t • v)
  have hcf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ,?_⟩
    intro a _ b _ r s hr hs hrs
    have he : r • (x+a • v)+s • (x+b • v)=x+(r*a+s*b) • v := by
      calc
        _ = (r • x+s • x)+(r*a+s*b) • v := by
          rw [smul_add,smul_add,smul_smul,smul_smul,add_smul]
          abel
        _ = _ := by rw [←add_smul,hrs,one_smul]
    have hh := hc.2 (mem_univ (x+a • v)) (mem_univ (x+b • v)) hr hs hrs
    rw [he] at hh
    exact hh
  have hh₀ : HasDerivAt (fun t : ℝ=>x+t • v) v 0 :=
    by simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have hh : HasDerivAt f (fderiv ℝ V x v) 0 := by
    have hd := (hV x).hasFDerivAt
    have hx : x+(0:ℝ) • v=x := by simp
    rw [←hx] at hd
    have h := hd.comp_hasDerivAt 0 hh₀
    simpa only [hx,f,Function.comp_def] using h
  have hs := hcf.le_slope_of_hasDerivAt (mem_univ (0:ℝ)) (mem_univ 1) zero_lt_one hh
  rw [slope_def_field] at hs
  have h₀ : f 0=V x := by simp [f]
  have h₁ : f 1=V y := by
    have hxy : x+(1:ℝ) • v=y := by
      dsimp [v]
      rw [one_smul]
      abel
    exact congrArg V hxy
  rw [h₀,h₁,sub_zero,div_one,←inner_gradient_left] at hs
  linarith only [hs]

/-- For a real leaf-center coupling, the heat-gap integrability hypotheses
are derived from the actual transported force RMS cost, not assumed
separately. The scaling below is exactly the cancellation of the factor
two in (gap-heat) against 2 ξ in (gap-force). -/
theorem leaf {μ : Measure Ω} [IsProbabilityMeasure μ] (ρ : Measure E) [IsProbabilityMeasure ρ]
    {s v ξ : ℝ} (hs : 0<s) (hv : 0<v) (hξ : 0<ξ) (hwindow : 2*ξ*v≤1)
    (z : E) (X Y : Ω→E) (hX : Measurable X) (hY : Measurable Y)
    {m : ℝ} {L : NNReal} (hm : 0<m)
    (hSC : StrongConvexOn (univ : Set E) m (heatPotential ρ s))
    (hLip : LipschitzWith L (fderiv ℝ (heatPotential ρ s)))
    (hLaw : μ.map X=posterior (heatLaw ρ s) v z)
    (hQ : Integrable (fun ω=>gradient (heatPotential ρ s) (Y ω)) μ)
    (hCost : MemLp (fun ω=>ξ • Y ω+gradient (heatPotential ρ s) (Y ω)-
      ξ • X ω-gradient (heatPotential ρ s) (X ω)) 2 μ) :
    let J := heatPotential ρ (s+v)
    let q := ∫ ω,gradient (heatPotential ρ s) (Y ω) ∂μ
    finiteConjugate J q ∧
      ξ*forceGap J z (gradient J z) q ξ≤∫ ω,
        ‖ξ • Y ω+gradient (heatPotential ρ s) (Y ω)-ξ • X ω-gradient (heatPotential ρ s) (X ω)‖^2 ∂μ := by
  intro J q
  let V := heatPotential ρ s
  let G := fun ω=>gradient V (Y ω)
  let H := fun ω=>gradient V (X ω)
  let B := fun ω=>forceGap V (X ω) (H ω) (G ω) ξ
  let C := fun ω=>ξ • Y ω+G ω-ξ • X ω-H ω
  let N := fun ω=>‖C ω‖^2
  have hvC : ContDiff ℝ 1 V := by
    have hd := gaussian_density_contDiff_pos ρ hs
    exact ((hd.1.log (fun x=>(hd.2 x).ne')).neg).of_le (by norm_num)
  have hvI : Integrable (fun x=>Real.exp (-V x)) (volume : Measure E) := by
    rw [show (fun x=>Real.exp (-V x))=density ρ s from funext (fun x=>by
      change Real.exp (-(-Real.log (density ρ s x)))=density ρ s x
      rw [neg_neg,Real.exp_log ((gaussian_density_contDiff_pos ρ hs).2 x)])]
    exact density_integrable_volume ρ hs
  have hconv : ConvexOn ℝ (univ : Set E) V := (hSC.strictConvexOn hm).convexOn
  have hSup (u w : E) : V u+inner ℝ (gradient V u) (w-u)≤V w :=
    support (E:=E) (V:=V) hvC.differentiable_one hconv u w
  have hGc : Continuous (gradient V) := gradient_continuous_of_C1 hvC
  have hG : Measurable G := hGc.measurable.comp hY
  have hH : Measurable H := hGc.measurable.comp hX
  have hId (ω : Ω) : B ω=V (X ω)-V (Y ω)-inner ℝ (G ω) (X ω-Y ω)+
      ‖G ω-H ω‖^2/(2*ξ) :=
    supported_formula V (X ω) (Y ω) (H ω) (G ω) ξ (hSup (Y ω))
  have hMeasB : Measurable B := by
    rw [show B=(fun ω=>V (X ω)-V (Y ω)-inner ℝ (G ω) (X ω-Y ω)+
      ‖G ω-H ω‖^2/(2*ξ)) from funext hId]
    have hv : Measurable V := hvC.continuous.measurable
    fun_prop
  have hGapN (ω : Ω) : 0≤B ω := by
    rw [hId]
    have h := hSup (Y ω) (X ω)
    change V (Y ω)+inner ℝ (G ω) (X ω-Y ω)≤V (X ω) at h
    exact add_nonneg (by linarith only [h]) (by positivity)
  have hUpper (ω : Ω) : 2*ξ*B ω≤N ω := gap_force hξ (hSup (X ω)) (hSup (Y ω))
  have hNI : Integrable N μ := (memLp_two_iff_integrable_sq_norm hCost.aestronglyMeasurable).mp hCost
  have hBI : Integrable B μ := by
    refine (hNI.const_mul ((2*ξ)⁻¹)).mono' hMeasB.aestronglyMeasurable (ae_of_all _ (fun ω=>?_))
    rw [Real.norm_of_nonneg (hGapN ω),mul_comm,←div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hUpper ω)
  have hErrM : Measurable (fun ω=>G ω-H ω) := hG.sub hH
  have hErr : MemLp (fun ω=>G ω-H ω) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hErrM.aestronglyMeasurable).mpr
    refine (hBI.const_mul (2*ξ)).mono' (hErrM.norm.pow_const 2).aestronglyMeasurable
      (ae_of_all _ (fun ω=>?_))
    rw [Real.norm_of_nonneg (sq_nonneg _),hId,mul_add,mul_div_cancel₀ _ (by positivity : 2*ξ≠0)]
    have h := hSup (Y ω) (X ω)
    change V (Y ω)+inner ℝ (G ω) (X ω-Y ω)≤V (X ω) at h
    have h' : 0≤V (X ω)-V (Y ω)-inner ℝ (G ω) (X ω-Y ω) := by linarith only [h]
    linarith only [mul_nonneg (by positivity : 0≤2*ξ) h']
  have hPost : μ.map X=posterior (gibbs V) v z := by
    rw [gibbs_heat ρ hs]
    exact hLaw
  obtain ⟨hFin,hGap⟩ := gap_heat_of_source_reference hvC hvI hm hSC hLip hv hξ hwindow z hX hPost
    hQ hErr hBI
  have hRef : heatPotential (gibbs V) v=J := semigroup ρ hs hv
  rw [hRef] at hFin hGap
  refine ⟨hFin,?_⟩
  have hInt : (2*ξ)*(∫ ω,B ω ∂μ)≤∫ ω,N ω ∂μ := by
    rw [←integral_const_mul]
    exact integral_mono_ae (hBI.const_mul (2*ξ)) hNI (ae_of_all _ hUpper)
  calc
    _ ≤ ξ*(2*(∫ ω,B ω ∂μ)) := mul_le_mul_of_nonneg_left hGap hξ.le
    _ = (2*ξ)*(∫ ω,B ω ∂μ) := by ring
    _ ≤ _ := hInt

#print axioms support
#print axioms leaf
end
end ColdStartV13.VisitMeanForceHeatCoupling
