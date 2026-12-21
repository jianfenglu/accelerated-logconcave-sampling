import ColdStartV13.VisitTerminalNativeGaussianReference
import ColdStartV13.VisitTerminalShearActualDensity
import ColdStartV13.VisitTerminalDiscardedDensity
import ColdStartV13.VisitTerminalSecondProjectionKLLoss
import ColdStartV13.VisitTerminalShearFibreScore
import ColdStartV13.ExactLMCMixing
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

namespace ColdStartV13.VisitTerminalSecondProjectionActual
open Set Real MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.GibbsCurvature
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitTerminalShearReferenceLaw (potential shear)
open ColdStartV13.VisitTerminalShearActualDensity (move move_apply move_symm_apply)
open ColdStartV13.VisitTerminalShearFibreScore (relativeJoint fibreDensity)
open scoped ENNReal ContDiff
noncomputable section
variable {E O : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup O] [InnerProductSpace ℝ O] [FiniteDimensional ℝ O]
  [MeasurableSpace O] [BorelSpace O]

def Q (c : ℝ) : E→L[ℝ](E×(E×O)) :=
  (((-c) • ContinuousLinearMap.id ℝ E).prod
    ((ContinuousLinearMap.id ℝ E).prod (0:E→L[ℝ]O)))

/-- If P is the actual (Y,N,O₀) law, the exact second discarded
entropy is paid by the original u_N-cu₀ on P itself, with literal
position shear and original Gibbs-Gaussian reference. The observed
density hypotheses are pointwise controls of that same input law. -/
theorem actual (P : Measure (E×(E×O))) [IsProbabilityMeasure P]
    (f : E×(E×O)→ℝ) (hf : ContDiff ℝ 1 f) (hfP : ∀ z,0<f z)
    (hP : P=densityLaw ((volume : Measure E).prod (volume.prod (volume : Measure O))) f)
    {C a : ℝ} (ha : 0<a) (hUp : ∀ z,f z≤C*exp (-a*‖z‖^2))
    (V : E→ℝ) (hV : ContDiff ℝ 1 V) (hVC : ConvexOn ℝ univ V)
    (hI : Integrable (fun y=>exp (-V y)) volume) (c : ℝ) :
    let R := (gibbs V).prod ((stdGaussian E).prod (stdGaussian O))
    let p₀ := (P.map (move c)).fst
    let r₀ := (R.map (move c)).fst
    let Z := fun z=>(fderiv ℝ (relativeJoint f V) z).comp (Q (O:=O) c)
    ∃ D : ℝ≥0∞, klDiv P R=klDiv p₀ r₀+D ∧
      D≤ENNReal.ofReal (1/2)*(∫⁻ z,ENNReal.ofReal (‖Z z‖^2) ∂P) ∧
      ∀ z u,Z z u=fderiv ℝ (relativeJoint f V) z (0,u,0)-
        c*fderiv ℝ (relativeJoint f V) z (u,0,0) := by
  intro R p₀ r₀ Z
  let A := fun q : (E×O)×E=>f ((move c).symm q)
  let S := P.map (move c)
  let r := ((gibbs V).prod (stdGaussian E)).map (shear c)
  let ζ := stdGaussian O
  let : IsProbabilityMeasure (gibbs V) := gibbs_probability hI
  let : IsProbabilityMeasure S :=
    (Measure.isProbabilityMeasure_map_iff (move c).measurable.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure r :=
    (Measure.isProbabilityMeasure_map_iff (shear c).measurable.aemeasurable).2 inferInstance
  have hS : S=densityLaw (((volume : Measure E).prod (volume : Measure O)).prod volume) A := by
    rw [show S=P.map (move c) from rfl,hP]
    exact VisitTerminalShearActualDensity.actual c volume f hf.continuous.measurable
  have hC (x : E×O) : ContDiff ℝ 1 (fun n : E=>A (x,n)) := by
    dsimp only [A,move_symm_apply]
    exact hf.comp (by fun_prop)
  have hA : ∀ q,0<A q := fun q=>hfP _
  have hmass (x : E×O) : Integrable (fun n : E=>A (x,n)) volume := by
    have ht : Integrable (fun n:E=>exp (-a*‖n‖^2)) volume := by
      convert ColdStartV13.ExactLMCMixing.quadratic_integrable (E:=E)
        (m:=2*a) (by positivity) using 1
      funext n
      unfold ColdStartV13.ExactLMCMixing.quadratic
      congr 1;ring
    have hC₀ : 0≤C := by
      exact le_of_not_gt (fun hc=>(hfP (0:E×(E×O))).not_ge
        ((hUp _).trans (mul_nonpos_of_nonpos_of_nonneg hc.le (exp_pos _).le)))
    refine (ht.const_mul C).mono' (hC x).continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun n=>?_ )
    rw [norm_of_nonneg (hA (x,n)).le]
    have hN : ‖n‖≤‖(move c).symm (x,n)‖ := by
      rw [move_symm_apply]
      exact (norm_fst_le (n,x.2)).trans (norm_snd_le (x.1-c • n,n,x.2))
    have hn₂ : ‖n‖^2≤‖(move c).symm (x,n)‖^2 :=
      (sq_le_sq₀ (norm_nonneg n) (norm_nonneg _)).2 hN
    exact (hUp _).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hn₂ (neg_nonpos.mpr ha.le))) hC₀)
  let N := fun x : E×O=>∫ n,A (x,n) ∂(volume : Measure E)
  obtain ⟨hκ,hLaw,hN,hKD⟩ := VisitTerminalDiscardedDensity.actual
    ((volume : Measure E).prod (volume : Measure O)) S A
    (hf.continuous.measurable.comp (move c).symm.measurable) (fun x=>(hC x).continuous)
    hA hmass hS
  let κ := (Kernel.const (E×O) (volume : Measure E)).withDensity
    (fun x n=>ENNReal.ofReal (A (x,n)/N x))
  let : IsMarkovKernel κ := hκ
  obtain ⟨η,hη,hRef,hR⟩ :=
    VisitTerminalNativeGaussianReference.actual (O:=O) V hV hVC hI c ζ
  let : IsMarkovKernel η := hη
  have hRmap : R.map (move c)=(r.fst.prod ζ) ⊗ₘ η := by
    change R.map (VisitTerminalShearReferenceObserved.read ∘
      (Prod.map (shear c) (id:O→O) ∘ ⇑(MeasurableEquiv.prodAssoc :
        (E×E)×O≃ᵐ E×(E×O)).symm))=_
    rw [←Measure.map_map VisitTerminalShearReferenceObserved.read_measurable
        ((shear c).measurable.prodMap measurable_id |>.comp (MeasurableEquiv.prodAssoc.symm).measurable),
      ←Measure.map_map ((shear c).measurable.prodMap measurable_id) (MeasurableEquiv.prodAssoc.symm).measurable]
    have h₁ := (MeasurePreserving.symm _
      (measurePreserving_prodAssoc (gibbs V) (stdGaussian E) ζ)).map_eq
    change R.map (MeasurableEquiv.prodAssoc.symm : E×(E×O)→(E×E)×O)=_ at h₁
    rw [h₁,←Measure.map_prod_map _ _ (shear c).measurable measurable_id,Measure.map_id]
    exact hR
  have hrf : r₀=r.fst.prod ζ := by change (R.map (move c)).fst=_; rw [hRmap,Measure.fst_compProd]
  have hZ : Continuous Z := by
    have hL : ContDiff ℝ 1 (relativeJoint f V) :=
      ((hf.log (fun y=>(hfP y).ne')).add (hV.comp contDiff_fst)).add
        (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)))
    exact (hL.continuous_fderiv (by norm_num)).clm_comp continuous_const
  have hTest (q : E×O) (n : E) : Z ((move c).symm (q,n))=
      fderiv ℝ (fun m=>log (A (q,m)/N q)+potential V c q.1 m) n := by
    ext u
    change Z ((move c).symm (q,n)) u=_
    have hs := VisitTerminalShearFibreScore.actual f hf hfP V hV c q.1 q.2 (hN q) n u
    change fderiv ℝ (fun m=>log (A (q,m)/N q)+potential V c q.1 m) n u=_ at hs
    rw [hs]
    change (fderiv ℝ (relativeJoint f V) (q.1-c • n,n,q.2)) ((-c) • u,u,0)=_
    rw [show ((-c) • u,u,(0:O))=(0,u,0)+(-c) • (u,0,0) by simp,map_add,map_smul,smul_eq_mul]
    ring
  obtain ⟨hh,hD⟩ := VisitTerminalSecondProjectionKLLoss.actual p₀ (r.fst.prod ζ)
    κ η V hV hVC c (VisitTerminalNativeGaussianReference.shear_integrable V hV hVC c)
    hRef (fun q=>A q/N q.1) (fun x=>(hC x).div_const (N x))
    (fun q=>div_pos (hA q) (hN q.1)) hKD (Z ∘ (move c).symm) (hZ.measurable.comp (move c).symm.measurable) hTest
  let D := ∫⁻ x,klDiv (κ x) (η x) ∂p₀
  refine ⟨D,?_ ,?_ ,?_⟩
  · have hm : klDiv (P.map (move c)) (R.map (move c))=klDiv P R := by
      refine le_antisymm (klDiv_map_le P R (move c).measurable) ?_
      have hback := klDiv_map_le (P.map (move c)) (R.map (move c)) (move c).symm.measurable
      simpa only [Measure.map_map (move c).symm.measurable (move c).measurable,
        MeasurableEquiv.symm_comp_self,Measure.map_id] using hback
    rw [←hm,hRmap,show P.map (move c)=p₀ ⊗ₘ κ from hLaw,hrf]
    exact hh
  ·
    have hmP := lintegral_map ((hZ.measurable.norm.pow_const 2).ennreal_ofReal.comp (move c).symm.measurable)
      (move c).measurable (μ:=P)
    simp only [Function.comp_apply,MeasurableEquiv.symm_apply_apply] at hmP
    rw [←hmP]
    change D≤ENNReal.ofReal (1/2)*(∫⁻ x,ENNReal.ofReal (‖Z ((move c).symm x)‖^2) ∂S)
    rw [hLaw]
    exact hD
  · intro z u
    change fderiv ℝ (relativeJoint f V) z ((-c) • u,u,0)=_
    rw [show ((-c) • u,u,(0:O))=(0,u,0)+(-c) • (u,0,0) by simp,map_add,map_smul,smul_eq_mul]
    ring

end
end ColdStartV13.VisitTerminalSecondProjectionActual
#print axioms ColdStartV13.VisitTerminalSecondProjectionActual.actual
