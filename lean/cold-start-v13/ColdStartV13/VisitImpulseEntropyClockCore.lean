import ColdStartV13.VisitImpulseEntropyFollow
import ColdStartV13.ClockJacobi
import ColdStartV13.LocalZeroGainLag
import ColdStartV13.ExponentialSquareMoment
import ColdStartV13.VisitInitialMarkedReadWeights
import ColdStartV13.VisitPostChartGatedManuscript
import ColdStartV13.VisitComplementDensity

namespace ColdStartV13.VisitImpulseNativeClockEnvelope
open MeasureTheory Finset Set Real ContinuousLinearMap InnerProductSpace
open ColdStartV13.ClockJacobi ColdStartV13.LocalZeroGainLag ColdStartV13.LocalZeroGainRN
open ColdStartV13.ExponentialSquareMoment
open scoped Topology ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def traceCLM : (E→L[ℝ]E)→L[ℝ]ℝ :=
  (show (E→L[ℝ]E)→ₗ[ℝ]ℝ from {
    toFun := fun L=>LinearMap.trace ℝ E L.toLinearMap
    map_add' := fun A B=>by
      change LinearMap.trace ℝ E (A.toLinearMap+B.toLinearMap)=_
      rw [map_add]
    map_smul' := fun c A=>by
      change LinearMap.trace ℝ E (c • A.toLinearMap)=_
      exact map_smul (LinearMap.trace ℝ E) c A.toLinearMap }).toContinuousLinearMap

theorem trace_bound (A : E≃L[ℝ]E) (D : E→L[ℝ]E) :
    |LinearMap.trace ℝ E (A.symm.toContinuousLinearMap.comp D).toLinearMap|≤
      ‖traceCLM (E:=E)‖*‖A.symm.toContinuousLinearMap‖*‖D‖ := by
  let L : (E→L[ℝ]E)→L[ℝ]ℝ := traceCLM
  let K : E→L[ℝ]E := A.symm.toContinuousLinearMap
  change ‖L (K.comp D)‖≤‖L‖*‖K‖*‖D‖
  calc
    _ ≤ ‖L‖*‖K.comp D‖ := L.le_opNorm (K.comp D)
    _ ≤ ‖L‖*(‖K‖*‖D‖) := mul_le_mul_of_nonneg_left (K.opNorm_comp_le D) (norm_nonneg L)
    _ = _ := (mul_assoc _ _ _).symm

/-- Positive clock determinant: the exact integrand is trace(J⁻¹J̇),
and no differentiation of an independently chosen inverse enters. -/
theorem logJacobi {J : ℝ→E→L[ℝ]E} {D : E→L[ℝ]E} {t : ℝ}
    (hD : HasDerivAt J D t) (A : E≃L[ℝ]E)
    (hA : J t=A.toContinuousLinearMap) (hp : 0<(J t).det) :
    HasDerivAt (fun u=>Real.log (J u).det)
      (LinearMap.trace ℝ E (A.symm.toContinuousLinearMap.comp D).toLinearMap) t := by
  have hd := (det_differentiable (E:=E) (J t)).hasFDerivAt.comp_hasDerivAt t hD
  have hl := (Real.hasDerivAt_log hp.ne').comp t hd
  have hEq : (J t).det⁻¹ * fderiv ℝ (fun L : E→L[ℝ]E=>L.det) (J t) D =
      LinearMap.trace ℝ E (A.symm.toContinuousLinearMap.comp D).toLinearMap := by
    rw [hA,det_fderiv_apply,←hA,←mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  exact hEq ▸ hl

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {p : ℕ} {q L r : ℝ}

/-- Literal zero-gain defect from the already verified physical RN
law, at the very same fitted numerical clock. -/
theorem local_rate (F : ColdStartV13.ComparisonTableTree.Frame p q L X)
    (hr : 0<r) (hr1 : r≤1) (x : X) (z : X×X)
    {t : ℝ} (V : X×X) (D : (X×X)→L[ℝ](X×X)) (A : (X×X)≃L[ℝ](X×X)) :
    let T := fun u w=>ColdStartV13.LocalZeroGainBlock.phi0 F hr hr1 u (x,w)
    let J := fun u=>fderiv ℝ (T u) z
    HasDerivAt (fun u=>T u z) V t →
    HasDerivAt J D t →
    J t=A.toContinuousLinearMap → 0<(J t).det →
    HasDerivAt
      (fun u=>Real.log (referenceDensity z)-Real.log (referenceDensity (T u z))-Real.log (J u).det)
      (referenceCovector (T t z) V-LinearMap.trace ℝ (X×X) (A.symm.toContinuousLinearMap.comp D).toLinearMap) t := by
  intro T J hV hD hA hp
  have hQ := (refPotential_derivative (T t z)).comp_hasDerivAt t hV
  have hJac := logJacobi hD A hA hp
  convert (hQ.sub (hasDerivAt_const t (referencePotential z))).sub hJac using 1
  · funext u
    change Real.log (referenceDensity z)-Real.log (referenceDensity (T u z))-Real.log (J u).det =
      referencePotential (T u z)-referencePotential z-Real.log (J u).det
    simp only [logReferenceDensity_eq]
    ring
  · ring

omit [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Direct envelope for the exact fixed-input clock derivative.
The determinant contributes only the finite trace constant and the
same actual inverse/spatial derivative. -/
theorem local_envelope (P V : X×X) (A : (X×X)≃L[ℝ](X×X))
    (D : (X×X)→L[ℝ](X×X)) {M S : ℝ}
    (hM : 0≤M) (hS : 1≤S) (hP : ‖P‖≤M*S) (hV : ‖V‖≤M*S)
    (hA : ‖A.symm.toContinuousLinearMap‖≤M) (hD : ‖D‖≤M) :
    |referenceCovector P V-LinearMap.trace ℝ (X×X) (A.symm.toContinuousLinearMap.comp D).toLinearMap|≤
      (2+‖traceCLM (E:=X×X)‖)*M^2*S^2 := by
  have h₁ : |inner ℝ P.1 V.1| ≤ (M*S)*(M*S) :=
    (abs_real_inner_le_norm P.1 V.1).trans
      (mul_le_mul ((norm_fst_le P).trans hP) ((norm_fst_le V).trans hV) (norm_nonneg _) (by positivity))
  have h₂ : |inner ℝ P.2 V.2| ≤ (M*S)*(M*S) :=
    (abs_real_inner_le_norm P.2 V.2).trans
      (mul_le_mul ((norm_snd_le P).trans hP) ((norm_snd_le V).trans hV) (norm_nonneg _) (by positivity))
  have hp : |referenceCovector P V|≤2*(M*S)^2 := by
    change |inner ℝ P.1 V.1+inner ℝ P.2 V.2|≤_
    have hx := abs_add_le (inner ℝ P.1 V.1) (inner ℝ P.2 V.2)
    nlinarith only [hx,h₁,h₂]
  have ht := (trace_bound A D).trans
    (show ‖traceCLM (E:=X×X)‖*‖A.symm.toContinuousLinearMap‖*‖D‖≤‖traceCLM (E:=X×X)‖*M*M by gcongr)
  have hp' : 1≤S^2 := one_le_pow₀ hS
  have hm' : ‖traceCLM (E:=X×X)‖*M*M≤(‖traceCLM (E:=X×X)‖*M*M)*S^2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp'
      (by positivity : 0≤‖traceCLM (E:=X×X)‖*M*M)
  calc
    _ ≤ |referenceCovector P V|+|LinearMap.trace ℝ (X×X) (A.symm.toContinuousLinearMap.comp D).toLinearMap| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (referenceCovector P V)
        (-(LinearMap.trace ℝ (X×X) (A.symm.toContinuousLinearMap.comp D).toLinearMap))
    _ ≤ 2*(M*S)^2+‖traceCLM (E:=X×X)‖*M*M := add_le_add hp ht
    _ ≤ 2*(M*S)^2+(‖traceCLM (E:=X×X)‖*M*M)*S^2 := add_le_add le_rfl hm'
    _ = _ := by ring

omit [CompleteSpace X] in
/-- A finite polynomial clock needs only the true raw quadratic
moment for the derivative-in-mean envelope. -/
theorem quadraticMoment {μ : Measure X} [IsFiniteMeasure μ] (hμ : HasMoment μ) :
    Integrable (fun x=> (1+‖x‖)^2) μ := by
  obtain ⟨a,ha,hExp⟩ := hμ
  have hw := (integrable_const (2:ℝ)).add (hExp.const_mul (2/a))
  apply hw.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have he : a*‖x‖^2≤Real.exp (a*‖x‖^2) := by linarith [Real.add_one_le_exp (a*‖x‖^2)]
  have ha' : 0≤2/a := by positivity
  have h := mul_le_mul_of_nonneg_left he ha'
  have hc : (2/a)*(a*‖x‖^2)=2*‖x‖^2 := by
    rw [←mul_assoc,div_mul_cancel₀ _ ha.ne']
  rw [hc] at h
  exact (show (1+‖x‖)^2≤2+2*‖x‖^2 by nlinarith [sq_nonneg (‖x‖-1)]).trans (add_le_add le_rfl h)

section Readout
variable {I S : Type*} [Fintype I]

def numerical (F : I→S→E→E) (w : ℝ→I→ℝ) (u : ℝ) (s : S) (y : E) : E :=
  y+∑ i,w u i • F i s y

omit [FiniteDimensional ℝ E] in
/-- The table is frozen in the clock derivative. This computes
the two actual differentiations in the right order from the finite
coefficient readout, without assuming a separate mixed-partial law. -/
theorem finite_fibre (F : I→S→E→E) (w dw : ℝ→I→ℝ)
    (s : S) (x : E) (u : ℝ) (hW : ∀ i,HasDerivAt (fun t=>w t i) (dw u i) u)
    (hF : ∀ i,DifferentiableAt ℝ (F i s) x) :
    HasDerivAt (fun t=>numerical F w t s x) (∑ i,dw u i • F i s x) u ∧
      HasDerivAt (fun t=>fderiv ℝ (numerical F w t s) x) (∑ i,dw u i • fderiv ℝ (F i s) x) u := by
  have h₁ : HasDerivAt (fun t=>∑ i,w t i • F i s x) (∑ i,dw u i • F i s x) u :=
    HasDerivAt.fun_sum fun i _=>(hW i).smul_const _
  have h₂ : HasDerivAt (fun t=>∑ i,w t i • fderiv ℝ (F i s) x) (∑ i,dw u i • fderiv ℝ (F i s) x) u :=
    HasDerivAt.fun_sum fun i _=>(hW i).smul_const _
  have hJ (t : ℝ) : fderiv ℝ (numerical F w t s) x=
        ContinuousLinearMap.id ℝ E+∑ i,w t i • fderiv ℝ (F i s) x := by
    exact ((hasFDerivAt_id x).add
      (HasFDerivAt.fun_sum fun i _ =>(hF i).hasFDerivAt.const_smul (w t i))).fderiv
  exact ⟨h₁.const_add x,by simpa only [hJ] using h₂.const_add (ContinuousLinearMap.id ℝ E)⟩

omit [FiniteDimensional ℝ E] in
theorem read_bound (F : I→E) (w : I→ℝ) {b : ℝ} (hF : ∀ i,‖F i‖≤b) :
    ‖∑ i,w i • F i‖≤(∑ i,|w i|)*b := by
  apply (norm_sum_le _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hF i) (abs_nonneg _)

end Readout

open ColdStartV13.VisitInitialMarkedReadWeights ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.VisitController ColdStartV13.ComparisonTableTree ColdStartV13.VisitGrid

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The actual initial fitted clock has this time derivative of its
array Jacobian on the original force nodes. Here every individual
quadrature weight derivative is already verified, not assumed. -/
theorem initial_native (F : ColdStartV13.ComparisonTableTree.Frame p q L X) (x z : X) (t : ℝ)
    (hF : ∀ j : Clock p,DifferentiableAt ℝ
      (fun y=>F.force (rootRadius p j) (F.rootSolve x y j)) z) :
    let B := fun u y=>initialB F (identityReads p X) (2*u) (x,y)
    let G := fun j y=>F.force (rootRadius p j) (F.rootSolve x y j)
    HasDerivAt (fun u=>fderiv ℝ (B u) z) (∑ j,rate p t j • fderiv ℝ (G j) z) t := by
  intro B G
  have h := finite_fibre (fun (j : Clock p) (_ : Unit)=>G j)
    (fun u j=>initialWeight p (2*u) j) (rate p) () z t
    (fun j=>initialWeight_time_derivative p t j) hF
  exact h.2

end
end ColdStartV13.VisitImpulseNativeClockEnvelope

#print axioms ColdStartV13.VisitImpulseNativeClockEnvelope.local_rate
#print axioms ColdStartV13.VisitImpulseNativeClockEnvelope.quadraticMoment
#print axioms ColdStartV13.VisitImpulseNativeClockEnvelope.finite_fibre


namespace ColdStartV13.VisitImpulseInitialShearRN
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.SignedReferenceDefect ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitPostChartTranslated ColdStartV13.VisitTerminalUnitTaggedDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.FisherHeatPointwise ColdStartV13.HeatEquation
open scoped ENNReal
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- A comparison between two different positive densities is merely
the log ratio on their original common base. This avoids computing
a second full-array determinant for the root shear. -/
theorem positive_pair (base : Measure X) [SigmaFinite base]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (g f : X→ℝ) (hg : Measurable g) (hf : Measurable f)
    (hg₀ : ∀x,0<g x) (hf₀ : ∀x,0<f x)
    (hP : P=base.withDensity (fun x=>ENNReal.ofReal (g x)))
    (hQ : Q=base.withDensity (fun x=>ENNReal.ofReal (f x))) :
    P≪Q ∧ llr P Q=ᵐ[P] (fun x=>Real.log (g x)-Real.log (f x)) := by
  have hPb : P≪base := hP ▸ withDensity_absolutelyContinuous _ _
  have hQb : Q≪base := hQ ▸ withDensity_absolutelyContinuous _ _
  have hbQ : base≪Q := hQ ▸ withDensity_absolutelyContinuous' hf.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x=>(ENNReal.ofReal_pos.mpr (hf₀ x)).ne')
  have hp := base.rnDeriv_withDensity hg.ennreal_ofReal
  have hq := base.rnDeriv_withDensity hf.ennreal_ofReal
  rw [←hP] at hp
  rw [←hQ] at hq
  have hPQ := hPb.trans hbQ
  have hr := llr_ref_trans P Q base hPQ hQb
  refine ⟨hPQ,?_⟩
  filter_upwards [hPb.ae_eq hp,hPb.ae_eq hq,hr] with x h₁ h₂ h₃
  change Real.log (P.rnDeriv base x).toReal =
    llr P Q x+Real.log (Q.rnDeriv base x).toReal at h₃
  rw [h₁,h₂,ENNReal.toReal_ofReal (hg₀ x).le,ENNReal.toReal_ofReal (hf₀ x).le] at h₃
  linarith

variable {d n : ℕ}
local notation "S" => State d n
local notation "Pos" => Space d
local notation "A" => ArraySpace n d

/-- Exact initial contribution. The fixed-X Gaussian block defect
is reused; the Hamiltonian shear changes the reference by the
literal two heat-position densities in the manuscript. -/
theorem initial (P : Measure Pos) [IsProbabilityMeasure P] {c : ℝ} (hc : 0<1-c^2)
    (J : Pos→L[ℝ]A) (B : S≃ᵐS) (dB : S→ℝ) :
    let R := (heatLaw P 1).prod (stdGaussian A)
    let RY := (heatLaw P (1-c^2)).prod (stdGaussian A)
    let b := fun a : A=>c • J.adjoint a
    let T := shift b (by dsimp only [b];fun_prop)
    R.map B ≪ R →
    (fun z=>llr (R.map B) R (B z)) =ᵐ[R] dB →
    let C := B.trans T
    R.map C ≪ RY ∧
      (fun z=>llr (R.map C) RY (C z)) =ᵐ[R] fun z=>
        dB z+(logDensity P 1 (B z).1-logDensity P (1-c^2) (T (B z)).1) := by
  intro R RY b T hB hD C
  let ref := RY.map T.symm
  let g := pairDensity (E:=A) (density P 1)
  let f := pairDensity (E:=A) (density P (1-c^2)) ∘ T
  have hgP : ContDiff ℝ 2 (density P 1) ∧ ∀ x,0<density P 1 x :=
    gaussian_density_contDiff_pos P (by norm_num)
  have hfP := gaussian_density_contDiff_pos P hc
  have hg : Measurable g := (pairDensity_contDiff _ hgP.1).continuous.measurable
  have hf₁ : Measurable (pairDensity (E:=A) (density P (1-c^2))) :=
    (pairDensity_contDiff _ hfP.1).continuous.measurable
  have hf : Measurable f := hf₁.comp T.measurable
  have hg₀ : ∀ z,0<g z := fun z=>mul_pos (hgP.2 _) (stdDensity_pos _)
  have hf₀ : ∀ z,0<f z := fun z=>mul_pos (hfP.2 _) (stdDensity_pos _)
  have hR : R=densityLaw (vol d n) g := by
    dsimp only [R]
    rw [heatLaw_eq_densityLaw P (by norm_num : (0:ℝ)<1)]
    exact densityLaw_prod_stdGaussian _ hgP.1.continuous.measurable (fun x=>(hgP.2 x).le)
  have hRY : RY=densityLaw (vol d n) (pairDensity (E:=A) (density P (1-c^2))) := by
    dsimp only [RY]
    rw [heatLaw_eq_densityLaw P hc]
    exact densityLaw_prod_stdGaussian _ hfP.1.continuous.measurable (fun x=>(hfP.2 x).le)
  have hb : Measurable b := by dsimp only [b];fun_prop
  have hTb : (T.symm : S→S)=shift (fun a=>-b a) hb.neg := by
    funext z
    simp [T,shift,sub_eq_add_neg]
  have hTs : ((shift (fun a=>-b a) hb.neg).symm : S→S)=T := by
    funext z
    simp [T,shift,sub_eq_add_neg]
  have href : ref=densityLaw (vol d n) f := by
    dsimp only [ref]
    rw [hTb,translated_law hRY hf₁ (fun a=>-b a) hb.neg,hTs]
  let : IsProbabilityMeasure (heatLaw P 1) := isProbabilityMeasure_heatLaw P _
  let : IsProbabilityMeasure (heatLaw P (1-c^2)) := isProbabilityMeasure_heatLaw P _
  let : IsProbabilityMeasure R := inferInstanceAs (IsProbabilityMeasure ((heatLaw P 1).prod (stdGaussian A)))
  let : IsProbabilityMeasure RY := inferInstanceAs (IsProbabilityMeasure ((heatLaw P (1-c^2)).prod (stdGaussian A)))
  let : IsProbabilityMeasure ref := (Measure.isProbabilityMeasure_map_iff T.symm.measurable.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (R.map B) := (Measure.isProbabilityMeasure_map_iff B.measurable.aemeasurable).2 inferInstance
  let : SigmaFinite (vol d n) :=
    inferInstanceAs (SigmaFinite ((volume : Measure Pos).prod (volume : Measure A)))
  obtain ⟨hRref,hRat⟩ := positive_pair (vol d n) R ref g f hg hf hg₀ hf₀ hR href
  have hCmap : R.map C=(R.map B).map T := (Measure.map_map T.measurable B.measurable).symm
  have hrefmap : ref.map T=RY := by
    dsimp only [ref]
    rw [Measure.map_map T.measurable T.symm.measurable,
      show (T:S→S) ∘ T.symm=id from funext T.apply_symm_apply,Measure.map_id]
  have hA : R.map B≪ref := hB.trans hRref
  have hPush := llr_push_ae (R.map B) ref T hA
  have hSum := llr_ref_trans (R.map B) R ref hB hRref
  have hFinal := ae_of_ae_map B.measurable.aemeasurable hPush
  have hComp := ae_of_ae_map B.measurable.aemeasurable hSum
  have hRatio := ae_of_ae_map B.measurable.aemeasurable (hB.ae_eq hRat)
  refine ⟨by rw [hCmap,←hrefmap];exact hA.map T.measurable,?_⟩
  filter_upwards [hD,hFinal,hComp,hRatio] with z hd hp hComp hRatio
  change llr ((R.map B).map T) (ref.map T) (T (B z))=llr (R.map B) ref (B z) at hp
  change llr (R.map B) ref (B z)=llr (R.map B) R (B z)+llr R ref (B z) at hComp
  change llr R ref (B z)=Real.log (g (B z))-Real.log (f (B z)) at hRatio
  change llr (R.map C) RY (T (B z))=_
  rw [hCmap,←hrefmap,hp,hComp,hd,hRatio]
  dsimp [g,f,pairDensity]
  rw [Real.log_mul (hgP.2 _).ne' (stdDensity_pos _).ne',
    Real.log_mul (hfP.2 _).ne' (stdDensity_pos _).ne']
  change _+((_+Real.log (stdDensity (B z).2))-(_+Real.log (stdDensity (B z).2)))=_
  simp only [logDensity]
  ring

end
end ColdStartV13.VisitImpulseInitialShearRN

#print axioms ColdStartV13.VisitImpulseInitialShearRN.initial

