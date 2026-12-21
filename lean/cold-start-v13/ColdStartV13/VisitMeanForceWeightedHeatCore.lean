import ColdStartV13.SourceShiftedPlane
import ColdStartV13.ScoreAlgebra
import Mathlib.Analysis.Convex.Jensen
import ColdStartV13.HeatLawSemigroup
import ColdStartV13.VisitRawLogPrice

namespace ColdStartV13.VisitMeanForceWeightedGap
open Set Finset MeasureTheory InnerProductSpace
open ColdStartV13.ScoreAlgebra ColdStartV13.ShiftedPlaneAlgebra
open scoped RealInnerProductSpace
noncomputable section

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

private theorem norm_square_convex : ConvexOn ℝ (univ : Set E) (fun z=>‖z‖^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  have h₀ : ‖a • x+b • y‖≤a*‖x‖+b*‖y‖ := by
    simpa only [norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb] using norm_add_le (a • x) (b • y)
  have h₁ : a*‖x‖^2+b*‖y‖^2-(a*‖x‖+b*‖y‖)^2=a*b*(‖x‖-‖y‖)^2 := by
    calc
      _ = (a*‖x‖^2+b*‖y‖^2)*(a+b)-(a*‖x‖+b*‖y‖)^2 := by rw [hab,mul_one]
      _ = _ := by ring
  change ‖a • x+b • y‖^2≤a*‖x‖^2+b*‖y‖^2
  refine (pow_le_pow_left₀ (norm_nonneg _) h₀ 2).trans ?_
  linarith only [h₁,mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖-‖y‖))]

/-- Convexity in the comparison slope on the original finite weighted
leaf family, proving boundedness of the mean slope's Fenchel conjugate
from the actual individual conjugate bounds. -/
theorem weighted (J : E→ℝ) (x g : E) {ξ : ℝ} (hξ : 0<ξ)
    (w : I→ℝ) (hw : ∀i,0≤w i) (hw₁ : ∑i,w i=1)
    (q : I→E) (hq : ∀i,finiteConjugate J (q i)) :
    let qbar := ∑i,w i • q i
    finiteConjugate J qbar ∧
      forceGap J x g qbar ξ≤∑i,w i*forceGap J x g (q i) ξ := by
  classical
  intro qbar
  let U := fun v : E=>sSup (Set.range (fun z : E=>inner ℝ v z-J z))
  have hIn (y : E) : inner ℝ qbar y=∑i,w i*inner ℝ (q i) y := by
    unfold qbar
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have hShift (c : ℝ) : ∑i,w i*c=c := by rw [←Finset.sum_mul,hw₁,one_mul]
  have hV (y : E) : inner ℝ qbar y-J y=∑i,w i*(inner ℝ (q i) y-J y) := by
    simp only [mul_sub,Finset.sum_sub_distrib,hShift,hIn]
  have hBound (y : E) : inner ℝ qbar y-J y≤∑i,w i*U (q i) := by
    rw [hV]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (le_csSup (hq i) ⟨y,rfl⟩) (hw i)
  have hC : U qbar≤∑i,w i*U (q i) := by
    change sSup (Set.range (fun y : E=>inner ℝ qbar y-J y))≤_
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨y,rfl⟩
    exact hBound y
  have hEq : ∑i,w i • (q i-g)=qbar-g := by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,hw₁,one_smul,qbar]
  have hN := (norm_square_convex (E:=E)).map_sum_le (t:=Finset.univ) (w:=w)
    (p:=fun i=>q i-g) (fun i _=>hw i) hw₁ (fun _ _=>mem_univ _)
  simp only [hEq,smul_eq_mul] at hN
  have hNd : ‖qbar-g‖^2/(2*ξ)≤(∑i,w i*‖q i-g‖^2)/(2*ξ) :=
    div_le_div_of_nonneg_right hN (by positivity)
  refine ⟨?_,?_⟩
  · change BddAbove (Set.range (fun y : E=>inner ℝ qbar y-J y))
    refine ⟨∑i,w i*U (q i),?_⟩
    rintro _ ⟨y,rfl⟩
    exact hBound y
  · have hSum : ∑i,w i*forceGap J x g (q i) ξ=
        J x+(∑i,w i*U (q i))-inner ℝ qbar x+(∑i,w i*‖q i-g‖^2)/(2*ξ) := by
      change (∑i,w i*(J x+U (q i)-inner ℝ (q i) x+‖q i-g‖^2/(2*ξ)))=_
      simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,hShift,←hIn]
      rw [Finset.sum_div]
      apply congrArg (fun u : ℝ=>J x+(∑i,w i*U (q i))-inner ℝ qbar x+u)
      refine Finset.sum_congr rfl (fun i _=>?_ )
      exact (mul_div_assoc _ _ _).symm
    rw [hSum]
    change J x+U qbar-inner ℝ qbar x+‖qbar-g‖^2/(2*ξ)≤_
    linarith only [hC,hNd]

/-- The actual force gap of a gradient slope equals the Bregman
quantity at its supporting point, with its original quadratic term. -/
theorem supported_formula (V : E→ℝ) (x y g q : E) (ξ : ℝ)
    (hy : ∀z,V y+inner ℝ q (z-y)≤V z) :
    forceGap V x g q ξ=V x-V y-inner ℝ q (x-y)+‖q-g‖^2/(2*ξ) := by
  have hs : IsGreatest (Set.range (fun z=>inner ℝ q z-V z)) (inner ℝ q y-V y) := by
    refine ⟨⟨y,rfl⟩,?_⟩
    rintro _ ⟨z,rfl⟩
    have h := hy z
    rw [inner_sub_right] at h
    linarith only [h]
  rw [forceGap,hs.csSup_eq,inner_sub_right]
  ring

#print axioms weighted
#print axioms supported_formula
end
end ColdStartV13.VisitMeanForceWeightedGap


namespace ColdStartV13.VisitMeanForceHeatReference
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.HeatEquation ColdStartV13.HeatFlowVelocity ColdStartV13.HeatLawSemigroup
open ColdStartV13.RelativeDeBruijn ColdStartV13.FisherHeatPointwise ColdStartV13.VisitRawLogPrice
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The leaf potential is the normalized negative log of the actual
heat law, so its Gibbs prior is that same heat law exactly. -/
theorem gibbs_heat (ρ : Measure E) [IsProbabilityMeasure ρ] {s : ℝ} (hs : 0<s) :
    gibbs (heatPotential ρ s)=heatLaw ρ s := by
  let f := density ρ s
  let μ := (volume : Measure E)
  let : IsProbabilityMeasure (heatLaw ρ s) := isProbabilityMeasure_heatLaw ρ s
  have hp (x : E) : 0<f x := (gaussian_density_contDiff_pos ρ hs).2 x
  have hi : Integrable f μ := density_integrable_volume ρ hs
  have hmu : heatLaw ρ s=μ.withDensity (fun x=>ENNReal.ofReal (f x)) :=
    gaussian_observation_density ρ hs
  have hL : (∫⁻ x,ENNReal.ofReal (f x) ∂μ)=1 := by
    have hM : heatLaw ρ s univ=1 := measure_univ
    rw [hmu,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hM
    exact hM
  have hNN : 0≤∫x,f x ∂μ := integral_nonneg (fun x=>(hp x).le)
  have hF : (∫x,f x ∂μ)=1 := by
    have h := (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x=>(hp x).le))).trans hL
    have x := congrArg ENNReal.toReal h
    simpa only [ENNReal.toReal_ofReal hNN,ENNReal.toReal_one] using x
  have hE : (fun x=>Real.exp (-heatPotential ρ s x))=f := by
    funext x
    change Real.exp (-(-Real.log (f x)))=f x
    rw [neg_neg,Real.exp_log (hp x)]
  have hP : partition (heatPotential ρ s)=1 := by
    unfold partition
    rw [hE]
    exact hF
  rw [gibbs_eq_withDensity,hmu]
  congr 1
  funext x
  unfold normalizedDensity
  rw [hP,div_one]
  exact congrArg ENNReal.ofReal (congrFun hE x)

/-- Same pointwise final potential for every leaf: variance composes as
s+t in the actual normalized Gaussian densities, not just almost
everywhere on a possibly different conditional version. -/
theorem semigroup (ρ : Measure E) [IsProbabilityMeasure ρ] {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    heatPotential (gibbs (heatPotential ρ s)) t=heatPotential ρ (s+t) := by
  rw [gibbs_heat ρ hs]
  let P := heatLaw ρ s
  let : IsProbabilityMeasure P := isProbabilityMeasure_heatLaw ρ s
  have hM : heatLaw P t=heatLaw ρ (s+t) := heatLaw_add ρ hs.le ht.le
  have hF : densityLaw volume (density P t)=densityLaw volume (density ρ (s+t)) :=
    (gaussian_observation_density P ht).symm.trans
      (hM.trans (gaussian_observation_density ρ (add_pos hs ht)))
  have h₀ := gaussian_density_contDiff_pos P ht
  have h₁ := gaussian_density_contDiff_pos ρ (add_pos hs ht)
  have hEq := density_unique (volume : Measure E) (density P t) (density ρ (s+t))
    h₀.1.continuous h₁.1.continuous (fun x=>(h₀.2 x).le) (fun x=>(h₁.2 x).le) hF
  change (fun x=>-Real.log (density P t x))=(fun x=>-Real.log (density ρ (s+t) x))
  rw [hEq]

#print axioms gibbs_heat
#print axioms semigroup
end
end ColdStartV13.VisitMeanForceHeatReference
