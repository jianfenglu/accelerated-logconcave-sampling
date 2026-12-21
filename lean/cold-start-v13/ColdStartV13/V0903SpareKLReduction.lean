import ColdStartV13.VisitTerminalSpareNativeLaw
import ColdStartV13.V0903SampledOU

namespace ColdStartV13.V0903SpareKLReduction
open MeasureTheory ProbabilityTheory InformationTheory Real
open ColdStartV13.VisitTerminalSpareRotation
open ColdStartV13.VisitTerminalSpareNativeLaw (join spareRead)
open ColdStartV13.V0903SampledOU (draw)
open ColdStartV13.V0903OUFibre (law rel observe)
open ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory Topology
noncomputable section

variable {A S E : Type*} [MeasurableSpace A] [MeasurableSpace S] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def upper (μ : Measure A) (s : A→S) (x : A→E) (p d : ℝ) : Measure (S×(E×E)) :=
  (μ.prod ((stdGaussian E).prod (stdGaussian E))).map (fun z=>(s z.1,
    upperSpare p d (x z.1) z.2.1 z.2.2,upperLast p d (x z.1) z.2.1 z.2.2))

private theorem white (a b : ℝ) (hu : a^2+b^2=1) :
    ((stdGaussian E).prod (stdGaussian E)).map (join a b)=(stdGaussian E).prod (stdGaussian E) := by
  let γ := stdGaussian E
  let N := Prod.map (id : E→E) (fun y : E=>-y)
  have mN : Measurable N := measurable_id.prodMap measurable_neg
  have eN : (γ.prod γ).map N=γ.prod γ := by
    rw [show (γ.prod γ).map N=(γ.map id).prod (γ.map (fun y : E=>-y)) from
      (Measure.map_prod_map γ γ measurable_id measurable_neg).symm,Measure.map_id]
    exact congrArg (Measure.prod γ) (stdGaussian_map (LinearIsometryEquiv.neg ℝ (E:=E)))
  have eq : join (E:=E) a b=GaussianObservationTwo.rotate a b ∘ N := by
    funext z
    change (a • z.1+b • z.2,b • z.1-a • z.2)=(a • z.1-b • (-z.2),b • z.1+a • (-z.2))
    simp [sub_eq_add_neg]
  rw [eq,←Measure.map_map (GaussianObservationTwo.rotate a b).continuous.measurable mN,eN]
  exact GaussianObservationTwo.stdGaussian_prod_rotate a b hu

/-- Entropy of the literal upper pair (with its two original noise
coordinates) equals entropy of the true spare OU and unchanged retained
side. The orthogonal unused Gaussian is removed by an exact KL identity. -/
theorem exact_kl (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure S) [IsProbabilityMeasure ν]
    (s : A→S) (x : A→E) (hs : Measurable s) (hx : Measurable x) {p d : ℝ}
    (hd : 0<d) (hp : d^2<p) :
    let γ := stdGaussian E
    klDiv (upper μ s x p d) (ν.prod (γ.prod γ)) =
      klDiv (draw μ s x (r p d)) (ν.prod γ) := by
  intro γ
  obtain ⟨⟨ht,hr,_,hrsq⟩,hu,_,_⟩ := numeric hp
  let a := u p d/r p d
  let b := v p d/r p d
  have hab : a^2+b^2=1 := by dsimp only [a,b]; rw [div_pow,div_pow,←add_div,hu,div_self (pow_ne_zero _ hr.ne')]
  have hnoise : sqrt (1-(r p d)^2)=d*t p := by
    rw [show 1-(r p d)^2=(d*t p)^2 by linarith only [hrsq],sqrt_sq (mul_nonneg hd.le ht.le)]
  let P := draw μ s x (r p d)
  let Q := ν.prod γ
  let Z := fun z : A×E=>(s z.1,observe (r p d) (x z.1,z.2))
  have mZ : Measurable Z := by dsimp [Z,observe]; fun_prop
  let B := Prod.map (id : S→S) (join (E:=E) a b)
  have mJoin : Measurable (join (E:=E) a b) := by unfold join; fun_prop
  have mB : Measurable B := measurable_id.prodMap mJoin
  have hB : B ∘ B=id := funext (fun z=>Prod.ext rfl (VisitTerminalSpareNativeLaw.invol a b hab z.2))
  let e := (MeasurableEquiv.prodAssoc : (S×E)×E≃ᵐS×(E×E))
  let C := B ∘ e
  let D := e.symm ∘ B
  have mC : Measurable C := mB.comp e.measurable
  have mD : Measurable D := e.symm.measurable.comp mB
  have inv : D ∘ C=id := by
    funext z
    change e.symm ((B ∘ B) (e z))=z
    rw [hB,id_eq,e.symm_apply_apply]
  have eP : (P.prod γ).map C=upper μ s x p d := by
    have hm : P.prod γ=((μ.prod γ).prod γ).map (Prod.map Z id) := by
      change ((μ.prod γ).map Z).prod γ=_
      simpa only [Measure.map_id] using Measure.map_prod_map (μ.prod γ) γ mZ measurable_id
    rw [hm,Measure.map_map mC (mZ.prodMap measurable_id)]
    have ha := (measurePreserving_prodAssoc μ γ γ).map_eq
    change _=(μ.prod (γ.prod γ)).map _
    rw [VisitTerminalSpareNativeLaw.law μ s x hs hx hp,←ha,Measure.map_map
      (by dsimp [join,spareRead]; fun_prop) MeasurableEquiv.prodAssoc.measurable]
    congr 1
    funext z
    change (s z.1.1,join a b (r p d • x z.1.1+sqrt (1-(r p d)^2) • z.1.2,z.2))=
      (s z.1.1,join a b (r p d • x z.1.1+(d*t p) • z.1.2,z.2))
    rw [hnoise]
  have eQ : (Q.prod γ).map C=ν.prod (γ.prod γ) := by
    rw [show C=B ∘ e from rfl,←Measure.map_map mB e.measurable,(measurePreserving_prodAssoc ν γ γ).map_eq,
      show (ν.prod (γ.prod γ)).map B=(ν.map id).prod ((γ.prod γ).map (join a b)) from
        (Measure.map_prod_map ν (γ.prod γ) measurable_id mJoin).symm,
      Measure.map_id,white a b hab]
  let : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff mZ.aemeasurable).2 inferInstance
  have fwd := klDiv_map_le (P.prod γ) (Q.prod γ) mC
  have back := klDiv_map_le ((P.prod γ).map C) ((Q.prod γ).map C) mD
  rw [Measure.map_map mD mC,Measure.map_map mD mC,inv,Measure.map_id,Measure.map_id] at back
  have simple : klDiv (P.prod γ) (Q.prod γ)=klDiv P Q := by
    rw [←Measure.compProd_const,←Measure.compProd_const,klDiv_compProd_eq_add_lintegral]
    simp
  rw [←eP,←eQ,fwd.antisymm back,simple]

/-- Precision derivative of the genuine lifted entropy on both old Gaussian
slots. The spare observation gain satisfies R²=1-d²/(1+p), and its normalized
momentum square carries exactly the prefactor d²/R². -/
theorem precision [Nontrivial E] (μ : Measure A) [IsProbabilityMeasure μ] (ν : Measure S)
    [IsProbabilityMeasure ν] (s : A→S) (x : A→E) (hs : Measurable s) (hx : Measurable x)
    (hK : klDiv (μ.map (fun z=>(s z,x z))) (ν.prod (stdGaussian E))≠⊤)
    {p d : ℝ} (hd : 0<d) (hp : d^2<p) :
    let R := r p d
    let γ := stdGaussian E
    let H := fun t=>(klDiv (upper μ s x t d) (ν.prod (γ.prod γ))).toReal
    let I := fun a=>∫o,‖fderiv ℝ (rel (condDistrib x s μ a) R) o‖^2 ∂law (condDistrib x s μ a) R
    DifferentiableAt ℝ H p ∧ 2*(1+p)^2*deriv H p=(d/R)^2*(∫a,I a ∂μ.map s) := by
  intro R γ H I
  have hpos : 0<1+p := by linarith [sq_nonneg d]
  obtain ⟨⟨ht,hR,_,h1⟩,_⟩ := numeric hp
  have hR1 : R<1 := by nlinarith only [hR,h1,sq_pos_of_pos (mul_pos hd ht)]
  have e (t₀ : ℝ) (ht₀ : d^2<t₀) : r t₀ d=sqrt (1-d^2/(1+t₀)) := by
    have h0 : 0<1+t₀ := by linarith [sq_nonneg d]
    obtain ⟨⟨_,h,_,eq⟩,_⟩ := numeric ht₀
    have hsq : (t t₀)^2=(1+t₀)⁻¹ := by rw [t,inv_pow,sq_sqrt h0.le]
    rw [mul_pow,hsq] at eq
    have hh : 1-d^2/(1+t₀)=(r t₀ d)^2 := by rw [div_eq_mul_inv]; linarith only [eq]
    rw [hh,sqrt_sq h.le]
  have ep : R=sqrt (1-d^2/(1+p)) := e p hp
  have hval : 0<1-d^2/(1+p) := sub_pos.mpr ((div_lt_one hpos).2 (by linarith))
  have hden := (hasDerivAt_id p).const_add (1:ℝ)
  have hvalD := ((hasDerivAt_const p (d^2)).div hden hpos.ne').const_sub (1:ℝ)
  have hrd := ((Real.hasDerivAt_sqrt hval.ne').comp p hvalD).congr_of_eventuallyEq
    (f₁:=fun t₀=>r t₀ d) (Filter.mem_of_superset (isOpen_Ioi.mem_nhds hp) (fun t₀ ht₀=>e t₀ ht₀))
  let K := fun t₀=>(klDiv (draw μ s x t₀) (ν.prod γ)).toReal
  have hr : HasDerivAt K (R⁻¹*(∫a,I a ∂μ.map s)) R :=
    (V0903SampledOU.rate μ ν s x hs hx hK ⟨hR,hR1⟩).2.2
  have heq : H =ᶠ[𝓝 p] (K ∘ fun t₀=>r t₀ d) := by
    filter_upwards [isOpen_Ioi.mem_nhds hp] with t₀ ht₀
    exact congrArg ENNReal.toReal (exact_kl μ ν s x hs hx hd ht₀)
  have hU := (hr.comp p hrd).congr_of_eventuallyEq heq
  refine ⟨hU.differentiableAt,?_⟩
  rw [hU.deriv]
  change 2*(1+p)^2*(R⁻¹*(∫a,I a ∂μ.map s)*(_*_))=_
  simp only [id_eq,zero_mul,zero_sub,mul_one]
  rw [←ep]
  field_simp [hR.ne',hpos.ne']

end
end ColdStartV13.V0903SpareKLReduction
#print axioms ColdStartV13.V0903SpareKLReduction.exact_kl

#print axioms ColdStartV13.V0903SpareKLReduction.precision
