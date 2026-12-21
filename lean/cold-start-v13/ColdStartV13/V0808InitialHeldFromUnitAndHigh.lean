import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldSideDerived
import ColdStartV13.V0808InitialHeldConditional
import ColdStartV13.VisitParametricRetainedMap

set_option maxHeartbeats 1500000

namespace ColdStartV13.V0808InitialHeldActualCanonicalUpper
open Set Filter MeasureTheory ProbabilityTheory
open scoped Gradient ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.HeatEquation (density gaussian_density_contDiff_pos)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw ell)
open ColdStartV13.V0808InitialHeldSideHaar (face restore)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "Z" => (X×X)
local notation "M" => (X×A)

theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (i j : Fin n) (hij : i≠j) (t : ℝ)
    (f : M→ℝ) (hf : Continuous f) (hp : ∀y,0<f y)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (hEnv : ∀y,f y≤C*Real.exp (-b*‖y‖^2))
    (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A Z) [IsMarkovKernel K]
    (H κ : A→Kernel X X) (hH : ∀ a,IsMarkovKernel (H a)) (hκ : ∀a,IsMarkovKernel (κ a))
    {β : ℝ} (hβ : β^2<1) (hObs : ∀ a x,H a x=retainedLaw (κ a x) β)
    (A₀ : A→X→ℝ) (mA : ∀a,Measurable (A₀ a))
    (mEll : ∀a,Measurable (fun z : Z=>ell (κ a z.1) β z.2)) :
    let R := lift (d:=d) (basis i)
    let Γ := densityLaw ((volume : Measure X).prod (volume : Measure A)) f
    let V := (volume : Measure X)
    let J := fun (a : A) (x : X)=>-Real.log (density P r (x+t • R.adjoint a))
    let U := fun (a : A) (z : Z)=>A₀ a z.1+ell (κ a z.1) β z.2
    let γ := fun (a : A) (z : Z)=>density P r (z.1+t • R.adjoint a)*stdDensity z.2
    let B := fun a : A=>∫ z : Z,f (restore j (a,z)) ∂(V.prod V)
    Γ.map (face j)=ν ⊗ₘ K →
    (∀ᵐ a ∂ν, K a=(densityLaw V (fun x=>Real.exp (A₀ a x-J a x))) ⊗ₘ H a) →
    (∀ᵐ a ∂ν,Continuous (fun z=>γ a z*Real.exp (U a z))) →
    ∀ᵐ y ∂Γ,
      gradient (fun x=>U (face j y).1 (x,readBlock j y.2)) y.1 =
      gradient (fun x=>Real.log ((f (x,y.2)/B (face j y).1)/
        (density P r (x+t • R.adjoint y.2)*stdDensity (readBlock j y.2)))) y.1 := by
  intro R Γ V J U γ B hΓ hComp hCont
  have hMass (a : A) := V0808InitialHeldSideMass.actual j f hf hp hC hb hEnv a
  have hD := V0808InitialHeldSideDensity.actual j f hf.measurable hp
    (fun a=>(hMass a).1) (fun a=>(hMass a).2) ν K hΓ
  have hJ (a : A) : Measurable (J a) :=
    (((gaussian_density_contDiff_pos P hr).1.continuous.measurable.comp
      (measurable_id.add measurable_const)).log).neg
  have hs : ∀ᵐ a ∂ν,
      Continuous (fun z=>γ a z*Real.exp (U a z)) ∧
      densityLaw (V.prod V) (fun z=>f (restore j (a,z))/B a)=
        densityLaw (V.prod V) (fun z=>γ a z*Real.exp (U a z)) := by
    filter_upwards [hComp,hD,hCont] with a ha hd hc
    let : IsMarkovKernel (κ a) := hκ a
    let : IsMarkovKernel (H a) := hH a
    refine ⟨hc,hd.symm.trans (ha.trans ?_)⟩
    have hU := V0808InitialCanonicalUpperHaar.actual (κ a) (H a) hβ (hObs a)
      (J a) (A₀ a) (hJ a) (mA a) (mEll a)
    change _=densityLaw (V.prod V) (fun z=>(Real.exp (-J a z.1)*stdDensity z.2)*Real.exp (U a z)) at hU
    have hEq : (fun z : Z=>(Real.exp (-J a z.1)*stdDensity z.2)*Real.exp (U a z))=
        (fun z=>γ a z*Real.exp (U a z)) := by
      funext z
      dsimp only [γ,J]
      rw [neg_neg,Real.exp_log ((gaussian_density_contDiff_pos P hr).2 _)]
    rw [hEq] at hU
    exact hU
  have hm : Γ.map (fun y=>(face j y).1)=ν := by
    change Γ.map (Prod.fst ∘ face j)=ν
    rw [←Measure.map_map measurable_fst (V0808InitialHeldSideHaar.face_meas j),hΓ]
    exact Measure.fst_compProd ν K
  rw [←hm] at hs
  have hAt := ae_of_ae_map (measurable_fst.comp (V0808InitialHeldSideHaar.face_meas j)).aemeasurable hs
  filter_upwards [hAt] with y hy
  have he : (face j y).1=y.2-lift (basis j) (readBlock j y.2) :=
    congrArg Prod.fst (V0808InitialHeldSideHaar.literal_face j y)
  have hB : 0<B (face j y).1 := (hMass (face j y).1).2
  have h0 := V0808InitialHeldConditional.actual P hr i j hij t f hf hp y.2 hB (U (face j y).1) y.1
  dsimp only at h0
  rw [←he] at h0
  exact h0 hy.1 hy.2

end
end ColdStartV13.V0808InitialHeldActualCanonicalUpper

namespace ColdStartV13.V0808InitialHeldUnitPosition
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0808InitialHeldSideHaar (face restore)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob swapSpare)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "Z" => (X×X)
local notation "M" => (X×A)

private theorem density_fst (f : Z→ℝ) (hf : Measurable f) (hp : ∀z,0≤f z)
    (hInt : ∀x,Integrable (fun z : X=>f (x,z)) volume) :
    let V := (volume : Measure X)
    let g := fun x=>∫ y : X,f (x,y) ∂V
    (densityLaw (V.prod V) f).fst=densityLaw V g := by
  intro V g
  let q := fun z : Z=>ENNReal.ofReal (f z)
  let w := fun x : X=>∫⁻ y,q (x,y) ∂V
  have mq : Measurable q := hf.ennreal_ofReal
  have hgw : (fun x=>ENNReal.ofReal (g x))=w := funext (fun x=>
    ofReal_integral_eq_lintegral_ofReal (hInt x) (ae_of_all _ fun y=>hp (x,y)))
  change ((V.prod V).withDensity q).fst=V.withDensity (fun x=>ENNReal.ofReal (g x))
  rw [hgw]
  apply Measure.ext_of_lintegral
  intro h mh
  rw [Measure.fst,lintegral_map mh measurable_fst]
  change (∫⁻ a,(h ∘ Prod.fst) a ∂(V.prod V).withDensity q)=∫⁻a,h a ∂V.withDensity w
  rw [lintegral_withDensity_eq_lintegral_mul _ mq (mh.comp measurable_fst),
    lintegral_withDensity_eq_lintegral_mul _ mq.lintegral_prod_right' mh,
    lintegral_prod _ (mq.mul (mh.comp measurable_fst)).aemeasurable]
  apply lintegral_congr
  intro x
  let qx : X→ℝ≥0∞ := fun y=>q (x,y)
  have mqx : Measurable qx := mq.comp measurable_prodMk_left
  change (∫⁻ y,qx y*h x ∂V)=(∫⁻ y,qx y ∂V)*h x
  exact lintegral_mul_const (μ:=V) (h x) mqx

theorem actual (j : Fin n) (f₁ : M→ℝ) (hf : Continuous f₁) (hp : ∀y,0<f₁ y)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (hG : ∀y,f₁ y≤C*Real.exp (-b*‖y‖^2))
    (hRowInt : ∀(a : A) (x : X),Integrable (fun z : X=>f₁ (restore j (a,(x,z)))) volume)
    (ν : Measure M) [IsProbabilityMeasure ν] (κ₁ : Kernel M X) [IsMarkovKernel κ₁]
    (hUnit : (densityLaw ((volume : Measure X).prod volume) f₁).map (split j)=ν ⊗ₘ κ₁) :
    let R := retainedSwap ν
    letI := retainedSwap_prob ν
    let B := fun a : A=>∫ z : Z,f₁ (restore j (a,z)) ∂((volume : Measure X).prod volume)
    ∀ᵐ a ∂R.fst,R.condKernel a=densityLaw volume (fun x=>row j a f₁ x/B a) := by
  intro R
  let : IsProbabilityMeasure R := retainedSwap_prob ν
  intro B
  let V := (volume : Measure X)
  let K := R.condKernel ⊗ₖ swapSpare κ₁
  have hFace := V0808InitialHeldSideFactor.actual j (densityLaw (V.prod volume) f₁) ν κ₁ hUnit
  have hM (a : A) := V0808InitialHeldSideMass.actual j f₁ hf hp hC hb hG a
  have hD := V0808InitialHeldSideDensity.actual j f₁ hf.measurable hp
    (fun a=>(hM a).1) (fun a=>(hM a).2) R.fst K hFace
  filter_upwards [hD] with a ha
  let F := fun z : Z=>f₁ (restore j (a,z))/B a
  have mF : Measurable F :=
    (hf.measurable.comp ((V0808InitialHeldSideHaar.restore_meas j).comp measurable_prodMk_left)).div_const _
  have hF (z : Z) : 0≤F z := (div_pos (hp _) (hM a).2).le
  have hFi (x : X) : Integrable (fun y : X=>F (x,y)) V := (hRowInt a x).div_const _
  have hm := congrArg Measure.fst ha
  have hLeft : (K a).fst=R.condKernel a := by
    change ((R.condKernel ⊗ₖ swapSpare κ₁) a).fst=R.condKernel a
    rw [Kernel.compProd_apply_eq_compProd_sectR,Measure.fst_compProd]
  have hR : (densityLaw (V.prod V) F).fst=densityLaw V (fun x=>row j a f₁ x/B a) := by
    rw [density_fst F mF hF hFi]
    congr 1
    funext x
    exact integral_div (B a) (fun y : X=>f₁ (restore j (a,(x,y))))
  exact hLeft.symm.trans (hm.trans hR)

end
end ColdStartV13.V0808InitialHeldUnitPosition

namespace ColdStartV13.V0808InitialHeldFromUnitAndHigh
open Set Filter MeasureTheory ProbabilityTheory
open scoped Gradient ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (retainedLaw ell)
open ColdStartV13.V0808InitialHeldSideHaar (face restore)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideFactor (retainedSwap retainedSwap_prob swapSpare)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.VisitParametricRetainedMap (retainingMap retainingMap_apply retainingMap_markov)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => (X×A)
local notation "Z" => (X×X)

def observe {E : Type*} [MeasurableSpace E] (K : Kernel E X) (β : ℝ) : Kernel E X :=
  retainingMap (K.prod (Kernel.const E (stdGaussian X)))
    (fun y : E×Z=>β • y.2.1+Real.sqrt (1-β^2) • y.2.2)

instance observe_markov {E : Type*} [MeasurableSpace E] (K : Kernel E X) [IsMarkovKernel K] (β : ℝ) :
    IsMarkovKernel (observe K β) := by unfold observe; exact retainingMap_markov _ (by fun_prop)

theorem observe_apply {E : Type*} [MeasurableSpace E] (K : Kernel E X) [IsMarkovKernel K]
    (β : ℝ) (a : E) : observe K β a=retainedLaw (K a) β := by
  have hM : Measurable (fun y : E×Z=>β • y.2.1+Real.sqrt (1-β^2) • y.2.2) := by fun_prop
  rw [observe,retainingMap_apply _ hM,Kernel.prod_apply,Kernel.const_apply]
  rfl

theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (i j : Fin n) (hij : i≠j) (t : ℝ) {β : ℝ} (hβ : β^2<1)
    (f₁ f : M→ℝ) (hF₁ : Continuous f₁) (hF : Continuous f)
    (hP₁ : ∀y,0<f₁ y) (hP : ∀y,0<f y) {C₁ C b₁ b : ℝ}
    (hC₁ : 0<C₁) (hC : 0<C) (hb₁ : 0<b₁) (hb : 0<b)
    (h₁ : ∀y,f₁ y≤C₁*Real.exp (-b₁*‖y‖^2)) (hEnv : ∀y,f y≤C*Real.exp (-b*‖y‖^2))
    (ν : Measure M) [IsProbabilityMeasure ν] (κ₁ : Kernel M X) [IsMarkovKernel κ₁]
    (hRowInt : ∀(a : A) (x : X),Integrable (fun z : X=>f₁ (restore j (a,(x,z)))) volume)
    (hRow : ∀(a : A) (x : X),0<row j a f₁ x)
    (hκ₁ : ∀(a : A) (x : X),κ₁ (x,a)=densityLaw volume
      (fun z=>f₁ (restore j (a,(x,z)))/row j a f₁ x)) :
    let R := lift (d:=d) (basis i)
    let V := (volume : Measure X)
    let Γ₁ := densityLaw (V.prod volume) f₁
    let Γ := densityLaw (V.prod volume) f
    let κ := fun a : A=>Kernel.sectR (swapSpare κ₁) a
    let B₁ := fun a : A=>∫z : Z,f₁ (restore j (a,z)) ∂(V.prod V)
    let B := fun a : A=>∫z : Z,f (restore j (a,z)) ∂(V.prod V)
    let J := fun (a : A) (x : X)=>-Real.log (density P r (x+t • R.adjoint a))
    let A₀ := fun (a : A) (x : X)=>Real.log (row j a f₁ x/B₁ a)+J a x
    let U := fun (a : A) (z : Z)=>A₀ a z.1+ell (κ a z.1) β z.2
    Γ₁.map (split j)=ν ⊗ₘ κ₁ →
    Γ.map (split j)=ν ⊗ₘ observe κ₁ β →
    ∀ᵐ y ∂Γ,
      gradient (fun x=>U (face j y).1 (x,readBlock j y.2)) y.1 =
      gradient (fun x=>Real.log ((f (x,y.2)/B (face j y).1)/
        (density P r (x+t • R.adjoint y.2)*stdDensity (readBlock j y.2)))) y.1 := by
  intro R V Γ₁ Γ κ B₁ B J A₀ U hUnit hHigh
  let S := retainedSwap ν
  let : IsProbabilityMeasure S := retainedSwap_prob ν
  let H := fun a : A=>Kernel.sectR (swapSpare (observe κ₁ β)) a
  let K := S.condKernel ⊗ₖ swapSpare (observe κ₁ β)
  have hFace : Γ.map (face j)=S.fst ⊗ₘ K := V0808InitialHeldSideFactor.actual j Γ ν _ hHigh
  have hUnitPos := V0808InitialHeldUnitPosition.actual j f₁ hF₁ hP₁ hC₁ hb₁ h₁ hRowInt ν κ₁ hUnit
  have hB (a : A) : 0<B₁ a := (V0808InitialHeldSideMass.actual j f₁ hF₁ hP₁ hC₁ hb₁ h₁ a).2
  have hSlice (a : A) (x : X) : κ a x=κ₁ (x,a) := rfl
  have hObs (a : A) (x : X) : H a x=retainedLaw (κ a x) β := observe_apply κ₁ β (x,a)
  have hContinuous (a : A) := V0808InitialCanonicalUpperContinuous.actual j a f₁ hF₁ hP₁ hC₁ hb₁ h₁ (κ a)
    hβ (hB a) (hRow a) (fun x=>(hSlice a x).trans (hκ₁ a x)) (J a)
  have mA (a : A) : Measurable (A₀ a) := by
    have hJ : Measurable (J a) := by
      unfold J
      exact (((HeatEquation.gaussian_density_contDiff_pos P hr).1.continuous.measurable.comp
        (measurable_id.add measurable_const)).log).neg
    exact (((hContinuous a).2.1.measurable.div_const _).log).add hJ
  have hComp : ∀ᵐ a ∂S.fst, K a=
      (densityLaw V (fun x=>Real.exp (A₀ a x-J a x))) ⊗ₘ H a := by
    filter_upwards [hUnitPos] with a ha
    change (S.condKernel ⊗ₖ swapSpare (observe κ₁ β)) a=_
    rw [Kernel.compProd_apply_eq_compProd_sectR]
    change S.condKernel a ⊗ₘ H a=_
    have hx : (fun x=>row j a f₁ x/B₁ a)=(fun x=>Real.exp (A₀ a x-J a x)) := by
      funext x
      dsimp only [A₀]
      rw [add_sub_cancel_right,Real.exp_log (div_pos (hRow a x) (hB a))]
    rw [ha,hx]
  have hCont : ∀ᵐ a ∂S.fst, Continuous (fun z : Z=>
      (density P r (z.1+t • R.adjoint a)*stdDensity z.2)*Real.exp (U a z)) := by
    refine ae_of_all _ fun a=>?_
    have hc := (hContinuous a).1
    change Continuous (fun z : Z=>(Real.exp (-J a z.1)*stdDensity z.2)*Real.exp (U a z)) at hc
    have hD : (fun z : Z=>(Real.exp (-J a z.1)*stdDensity z.2)*Real.exp (U a z))=
      (fun z=>(density P r (z.1+t • R.adjoint a)*stdDensity z.2)*Real.exp (U a z)) := by
      funext z
      dsimp only [J]
      rw [neg_neg,Real.exp_log ((HeatEquation.gaussian_density_contDiff_pos P hr).2 _)]
    rwa [hD] at hc
  exact V0808InitialHeldActualCanonicalUpper.actual P hr i j hij t f hF hP hC hb hEnv
    S.fst K H κ (fun _=>inferInstance) (fun _=>inferInstance) hβ hObs A₀ mA
    (fun a=>(hContinuous a).2.2.measurable) hFace hComp hCont

end
end ColdStartV13.V0808InitialHeldFromUnitAndHigh

namespace ColdStartV13.V0808InitialHeldUnitRows
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open scoped ENNReal RealInnerProductSpace MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift_isometry)
open ColdStartV13.VisitSparePhysical (basis_unit)
open ColdStartV13.V0808InitialHeldSideHaar (restore rootLift)
open ColdStartV13.V0808InitialThinNormalizedFibre (mass fibre fibre_markov fibre_apply)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => (X×A)

def unitSpare (j : Fin n) (f : M→ℝ) : Kernel M X :=
  fibre volume (fun z=>ENNReal.ofReal (f (restore j (z.1.2,(z.1.1,z.2)))))

theorem row_data (j : Fin n) (f : M→ℝ) (hf : Continuous f) (hp : ∀y,0<f y)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (hEnv : ∀y,f y≤C*Real.exp (-b*‖y‖^2))
    (a : A) (x : X) :
    Integrable (fun z : X=>f (restore j (a,(x,z)))) volume ∧ 0<row j a f x := by
  let L := rootLift (d:=d) j
  let C₀ := C*Real.exp (b*‖a‖^2)
  have hL : L.adjoint.comp L=ContinuousLinearMap.id ℝ X := lift_isometry _ (basis_unit j)
  have hn (z : X) : ‖L z‖=‖z‖ := by
    have hz : L.adjoint (L z)=z := DFunLike.congr_fun hL z
    have hq : ‖L z‖^2=‖z‖^2 := by
      rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,←L.adjoint_inner_right,hz]
    nlinarith [norm_nonneg (L z),norm_nonneg z,sq_nonneg (‖L z‖-‖z‖)]
  have hq : Integrable (fun s : X=>Real.exp (-(b/2)*‖s‖^2)) (volume : Measure X) := by
    have hb' : 0<b/2 := by positivity
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (b:=((b/2:ℝ):ℂ)) (by simpa using hb') 0 (0:X)
    have hR := Complex.reCLM.integrable_comp h
    simpa only [ContinuousLinearMap.coe_comp,Function.comp_apply,Complex.reCLM_apply,
      zero_mul,add_zero,←Complex.ofReal_pow,←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.exp_ofReal_re] using hR
  have hF : Continuous (fun s : X=>f (restore j (a,(x,s)))) :=
    hf.comp (continuous_const.prodMk (continuous_const.add L.continuous))
  have hI : Integrable (fun s : X=>f (restore j (a,(x,s)))) volume := by
    refine (hq.const_mul C₀).mono' hF.stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun s=>?_ )
    let Y := restore j (a,(x,s))
    have hs : ‖s‖≤‖Y‖+‖a‖ := by
      have h0 := norm_sub_le Y.2 a
      have he : Y.2-a=L s := by change a+L s-a=_; abel
      rw [he,hn] at h0
      exact h0.trans (add_le_add (norm_snd_le Y) le_rfl)
    have hs₂ : ‖s‖^2≤2*(‖Y‖^2+‖a‖^2) := by
      have h := pow_le_pow_left₀ (norm_nonneg s) hs 2
      nlinarith [sq_nonneg (‖Y‖-‖a‖)]
    rw [Real.norm_of_nonneg (hp Y).le]
    refine (hEnv Y).trans ?_
    change C*Real.exp (-b*‖Y‖^2)≤(C*Real.exp (b*‖a‖^2))*Real.exp (-(b/2)*‖s‖^2)
    rw [mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hs₂ hb.le])) hC.le
  exact ⟨hI,integral_pos_of_integrable_nonneg_nonzero (x:=(0:X)) hF hI
    (fun s=>(hp _).le) (hp _).ne'⟩

theorem actual (j : Fin n) (f : M→ℝ) (hf : Continuous f) (hp : ∀y,0<f y)
    {C b : ℝ} (hC : 0<C) (hb : 0<b) (hEnv : ∀y,f y≤C*Real.exp (-b*‖y‖^2)) :
    IsMarkovKernel (unitSpare j f) ∧ ∀(a : A) (x : X),
      unitSpare j f (x,a)=densityLaw volume (fun s=>f (restore j (a,(x,s)))/row j a f x) := by
  let q := fun z : M×X=>ENNReal.ofReal (f (restore j (z.1.2,(z.1.1,z.2))))
  have mQ : Measurable q :=
    (hf.measurable.comp ((V0808InitialHeldSideHaar.restore_meas j).comp
      (measurable_fst.snd.prodMk (measurable_fst.fst.prodMk measurable_snd)))).ennreal_ofReal
  have hm (y : M) : mass volume q y=ENNReal.ofReal (row j y.2 f y.1) :=
    (ofReal_integral_eq_lintegral_ofReal (row_data j f hf hp hC hb hEnv y.2 y.1).1
      (ae_of_all _ fun _=>(hp _).le)).symm
  have h0 (y : M) : mass volume q y≠0 := by
    rw [hm]
    exact (ENNReal.ofReal_pos.mpr (row_data j f hf hp hC hb hEnv y.2 y.1).2).ne'
  have hFin (y : M) : mass volume q y≠⊤ := by rw [hm]; exact ENNReal.ofReal_ne_top
  refine ⟨fibre_markov volume q mQ h0 hFin,?_⟩
  intro a x
  change fibre volume q (x,a)=_
  rw [fibre_apply volume q mQ,hm (x,a)]
  unfold densityLaw
  congr 1
  funext s
  have hP : 0<row j a f x := (row_data j f hf hp hC hb hEnv a x).2
  change (ENNReal.ofReal (row j a f x))⁻¹*ENNReal.ofReal (f (restore j (a,(x,s)))) =
    ENNReal.ofReal (f (restore j (a,(x,s)))/row j a f x)
  rw [←ENNReal.ofReal_inv_of_pos hP,
    ←ENNReal.ofReal_mul (inv_nonneg.2 hP.le),div_eq_mul_inv,mul_comm]

end
end ColdStartV13.V0808InitialHeldUnitRows

namespace ColdStartV13.V0808InitialHeldFromUnitAndHigh
open MeasureTheory ProbabilityTheory
open scoped Gradient ENNReal MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitSparePhysical (basis)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitComplementDensity (stdDensity)
open ColdStartV13.HeatEquation (density)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.RetainedWarmLikelihood (ell)
open ColdStartV13.V0808InitialHeldSideHaar (face restore)
open ColdStartV13.V0808InitialHeldSideAE (split)
open ColdStartV13.V0808InitialHeldSideFactor (swapSpare)
open ColdStartV13.V0808InitialCanonicalUpperContinuous (row)
open ColdStartV13.V0808InitialHeldUnitRows (unitSpare row_data)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace n d
local notation "M" => (X×A)
local notation "Z" => (X×X)

/-- The fixed-position differentiation on the physical finite source
follows from its two exact split laws and Gaussian density regularity.
The actual canonical unit row definition supplies all remaining ports. -/
theorem actual_from_two_splits (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (i j : Fin n) (hij : i≠j) (t : ℝ) {β : ℝ} (hβ : β^2<1)
    (f₁ f : M→ℝ) (hF₁ : Continuous f₁) (hF : Continuous f)
    (hP₁ : ∀y,0<f₁ y) (hP : ∀y,0<f y) {C₁ C b₁ b : ℝ}
    (hC₁ : 0<C₁) (hC : 0<C) (hb₁ : 0<b₁) (hb : 0<b)
    (h₁ : ∀y,f₁ y≤C₁*Real.exp (-b₁*‖y‖^2)) (hEnv : ∀y,f y≤C*Real.exp (-b*‖y‖^2))
    (ν : Measure M) [IsProbabilityMeasure ν] :
    let R := lift (d:=d) (basis i)
    let V := (volume : Measure X)
    let Γ₁ := densityLaw (V.prod volume) f₁
    let Γ := densityLaw (V.prod volume) f
    let κ₁ := unitSpare j f₁
    let κ := fun a : A=>Kernel.sectR (swapSpare κ₁) a
    let B₁ := fun a : A=>∫ z : Z,f₁ (restore j (a,z)) ∂(V.prod V)
    let B := fun a : A=>∫ z : Z,f (restore j (a,z)) ∂(V.prod V)
    let J := fun (a : A) (x : X)=>-Real.log (density P r (x+t • R.adjoint a))
    let A₀ := fun (a : A) (x : X)=>Real.log (row j a f₁ x/B₁ a)+J a x
    let U := fun (a : A) (z : Z)=>A₀ a z.1+ell (κ a z.1) β z.2
    Γ₁.map (split j)=ν ⊗ₘ κ₁ →
    Γ.map (split j)=ν ⊗ₘ observe κ₁ β →
    ∀ᵐ y ∂Γ,
      gradient (fun x=>U (face j y).1 (x,readBlock j y.2)) y.1 =
      gradient (fun x=>Real.log ((f (x,y.2)/B (face j y).1)/
        (density P r (x+t • R.adjoint y.2)*stdDensity (readBlock j y.2)))) y.1 := by
  intro R V Γ₁ Γ κ₁ κ B₁ B J A₀ U hUnit hHigh
  obtain ⟨hMark,hRow⟩ := V0808InitialHeldUnitRows.actual j f₁ hF₁ hP₁ hC₁ hb₁ h₁
  let : IsMarkovKernel κ₁ := hMark
  have hRows (a : A) (x : X) := row_data j f₁ hF₁ hP₁ hC₁ hb₁ h₁ a x
  exact actual P hr i j hij t hβ f₁ f hF₁ hF hP₁ hP hC₁ hC hb₁ hb h₁ hEnv ν κ₁
    (fun a x=>(hRows a x).1) (fun a x=>(hRows a x).2) hRow hUnit hHigh

end
end ColdStartV13.V0808InitialHeldFromUnitAndHigh

#assert_standard_axioms ColdStartV13.V0808InitialHeldActualCanonicalUpper.actual
#print axioms ColdStartV13.V0808InitialHeldActualCanonicalUpper.actual
#assert_standard_axioms ColdStartV13.V0808InitialHeldUnitPosition.actual
#print axioms ColdStartV13.V0808InitialHeldUnitPosition.actual
#assert_standard_axioms ColdStartV13.V0808InitialHeldUnitRows.actual
#print axioms ColdStartV13.V0808InitialHeldUnitRows.actual
#assert_standard_axioms ColdStartV13.V0808InitialHeldFromUnitAndHigh.actual
#print axioms ColdStartV13.V0808InitialHeldFromUnitAndHigh.actual
#assert_standard_axioms ColdStartV13.V0808InitialHeldFromUnitAndHigh.actual_from_two_splits
#print axioms ColdStartV13.V0808InitialHeldFromUnitAndHigh.actual_from_two_splits
