import ColdStartV13.V0903TimeMarginal
import ColdStartV13.VisitTerminalBetaEntropyAbsoluteDomain
import ColdStartV13.VisitTerminalBetaEntropyDCT
import ColdStartV13.VisitFiniteGaussianProjection

namespace ColdStartV13.V0903TimeMarginalKL
open Set MeasureTheory ProbabilityTheory InformationTheory Real Filter
open ColdStartV13.RelativeDeBruijn (densityLaw logRatio klDiv_densityLaw_finite)
open ColdStartV13.VisitTerminalBetaGaussianMassMeasure (HasGaussianMass)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open scoped ENNReal Topology
noncomputable section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y] [OpensMeasurableSpace (X×Y)]

/-- KL time derivative of the literal retained projection of a moving Haar
density, not of a reweighted comparison law. The tangent is integrated
before pairing it with the retained logarithmic likelihood. -/
theorem actual (m : Measure X) [m.IsAddHaarMeasure] [SFinite m] (hm : HasGaussianMass m)
    (μ : Measure Y) [SFinite μ] (hμ : HasGaussianMass μ)
    (hp : ∀a:ℝ,0<a→0<∫y:Y,exp (-a*‖y‖^2) ∂μ) (F J : ℝ→X×Y→ℝ)
    (D : Set ℝ) (hD : IsOpen D) {s : ℝ} (hs : s∈D) {L U H a b : ℝ} (hL : 0<L) (hU : 0<U)
    (hH : 0≤H) (ha : 0<a) (hb : 0<b)
    (hc : ∀t∈D,Continuous (F t) ∧ Continuous (J t))
    (hR : ∀t∈D,∀z,HasDerivAt (fun u=>F u z) (J t z) t)
    (hEnv : ∀t∈D,∀z,L*exp (-b*‖z‖^2)≤F t z ∧ F t z≤U*exp (-a*‖z‖^2) ∧
      ‖J t z‖≤H*exp (-a*‖z‖^2))
    (g : X→ℝ) (hg : TameRatio g 1) :
    let P := fun t=>(densityLaw (m.prod μ) (F t)).fst
    let f := fun t x=>∫y,F t (x,y) ∂μ
    let j := fun t x=>∫y,J t (x,y) ∂μ
    klDiv (P s) (densityLaw m g)≠⊤ ∧
    HasDerivAt (fun t=>(klDiv (P t) (densityLaw m g)).toReal)
      (∫x,j s x*logRatio (f s) g x ∂m) s := by
  intro P f j
  obtain ⟨L',hL',U',hU',H',hH',h⟩ := V0903TimeMarginal.actual μ hμ hp F J D hD hL hU hH ha hb hc hR hEnv
  have law (t) (ht:t∈D) : P t=densityLaw m (f t) := by
    change (densityLaw (m.prod μ) (F t)).map Prod.fst=densityLaw m (f t)
    have meas := (hc t ht).1.measurable.ennreal_ofReal
    ext B hB
    unfold densityLaw
    rw [Measure.map_apply measurable_fst hB,withDensity_apply _ (measurable_fst hB),withDensity_apply _ hB]
    change (∫⁻z in Prod.fst ⁻¹' B,ENNReal.ofReal (F t z) ∂m.prod μ)=_
    rw [show Prod.fst ⁻¹' B=B ×ˢ univ by ext; simp,setLIntegral_prod (μ:=m) (ν:=μ) (s:=B) (t:=univ) _ meas.aemeasurable]
    apply lintegral_congr
    intro x
    rw [Measure.restrict_univ]
    have pf (y) : 0≤F t (x,y) := (mul_pos hL (exp_pos _)).le.trans (hEnv t ht (x,y)).1
    have iF : Integrable (fun y=>F t (x,y)) μ := by
      apply ((hμ a ha).const_mul U).mono' (((hc t ht).1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      apply ae_of_all;intro y
      change ‖F t (x,y)‖≤U*exp (-a*‖y‖^2)
      rw [norm_of_nonneg (pf y)]
      exact (hEnv t ht (x,y)).2.1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (x,y)) 2) (by linarith))) hU.le)
    exact (ofReal_integral_eq_lintegral_ofReal iF (ae_of_all _ pf)).symm
  obtain ⟨cg,Ug,Lg,ag,bg,_,hUg,hLg,hag,hbg,_,hGU,hGL,_⟩ := hg
  have hme := VisitTerminalBetaEntropyAbsoluteDomain.actual m hm f j g D (fun t ht=>(h t ht).1) cg.continuous
    hL' hU' hH' (show 0<a/2 from by positivity) hb hLg hUg hag hbg (fun t ht x=>(h t ht).2.2 x |>.2)
    (fun x=>⟨hGL x,hGU x⟩)
  obtain ⟨hg₀,ig,iF,B,hB,dom⟩ := hme
  have hn := iF s hs
  refine ⟨by rw [law s hs]; exact klDiv_densityLaw_finite m (f s) g (h s hs).1 cg.continuous hn.1 hg₀ hn.2.1 ig hn.2.2,?_⟩
  have hd := VisitTerminalBetaEntropyDCT.actual m f j g cg.continuous hg₀ ig (hD.mem_nhds hs) (fun t ht=>(h t ht).1)
    (fun t ht=>(iF t ht).1) (fun t ht=>(iF t ht).2.1) hn.2.2 (h s hs).2.1.measurable
    B hB (fun x t ht=>(h t ht).2.2 x |>.1) (ae_of_all _ dom)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hD.mem_nhds hs] with t ht
  rw [law t ht]

end
end ColdStartV13.V0903TimeMarginalKL
#print axioms ColdStartV13.V0903TimeMarginalKL.actual
