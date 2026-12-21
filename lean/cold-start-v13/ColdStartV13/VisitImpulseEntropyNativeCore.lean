import ColdStartV13.VisitImpulseSourceEntropy
import ColdStartV13.SignedReferenceDefect
import ColdStartV13.LocalZeroGainRN
import Mathlib.Probability.Kernel.Composition.Prod
import ColdStartV13.HeatLawSemigroup
import ColdStartV13.VisitSparePhysical

namespace ColdStartV13.VisitImpulseEntropyChain
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.SignedReferenceDefect
open scoped ENNReal
noncomputable section
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

abbrev Step (X : Type*) [MeasurableSpace X] := (X≃ᵐX) × (X→ℝ)

/-- A reverse-topological implementation may list descendants before
ancestors: every defect is evaluated at the input of its own step. -/
def run : List (Step X)→(X→X)
  | [] => id
  | step::rest => run rest ∘ step.1

def defect : List (Step X)→(X→ℝ)
  | [] => fun _=>0
  | step::rest => fun x=>step.2 x+defect rest (step.1 x)

def valid (R : Measure X) : (P : Measure X)→List (Step X)→Prop
  | _,[] => True
  | P,step::rest =>
      R.map step.1 ≪ R ∧
      (fun x=>llr (R.map step.1) R (step.1 x)) =ᵐ[R] step.2 ∧
      Integrable step.2 P ∧ valid R (P.map step.1) rest

theorem run_measurable (steps : List (Step X)) : Measurable (run steps) := by
  induction steps with
  | nil => exact measurable_id
  | cons st rest ih => exact ih.comp st.1.measurable

theorem llr_int_of_finite {P R : Measure X} [IsFiniteMeasure P] [IsFiniteMeasure R]
    (h : klDiv P R≠⊤) : Integrable (llr P R) P := by
  by_contra e
  exact h (klDiv_of_not_integrable e)

theorem iterate (P R : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (steps : List (Step X)) (hPR : P≪R) (hI : Integrable (llr P R) P)
    (hv : valid R P steps) :
    P.map (run steps) ≪ R ∧ Integrable (defect steps) P ∧
    klDiv (P.map (run steps)) R ≠ ⊤ ∧
    (klDiv (P.map (run steps)) R).toReal =
      (klDiv P R).toReal+∫ x,defect steps x ∂P := by
  induction steps generalizing P with
  | nil =>
    simp only [run,defect,Measure.map_id,integral_zero,add_zero]
    exact ⟨hPR,integrable_zero _ _ _,klDiv_ne_top hPR hI,trivial⟩
  | cons st rest ih =>
    rcases hv with ⟨hRef,hdef,hdi,hrest⟩
    let P' := P.map st.1
    let : IsProbabilityMeasure P' :=
      (Measure.isProbabilityMeasure_map_iff st.1.measurable.aemeasurable).2 inferInstance
    have hPR' : P'≪R := (hPR.map st.1.measurable).trans hRef
    obtain ⟨hFin,hEq⟩ := realized_ref_defect P R R st.1 hPR hRef hI (hPR.ae_eq hdef) hdi
    obtain ⟨hAC,hDi,hT,hE⟩ := ih P' hPR' (llr_int_of_finite hFin) hrest
    have hd : Integrable (fun x=>defect rest (st.1 x)) P :=
      st.1.measurableEmbedding.integrable_map_iff.1 hDi
    simp only [run,defect]
    rw [←Measure.map_map (run_measurable rest) st.1.measurable]
    refine ⟨hAC,hdi.add hd,hT,?_⟩
    rw [hE,hEq,integral_add hdi hd,st.1.measurableEmbedding.integral_map]
    ring

/-- The root block and Y-shear are the last change of reference, after
the zero-gain local blocks. Data processing keeps the physical impulse
read exactly on that same pushed law. -/
theorem read_terminal (P R : Measure X) (S : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure R] [IsProbabilityMeasure S]
    (steps : List (Step X)) (hPR : P≪R) (hI : Integrable (llr P R) P)
    (hv : valid R P steps) (root : X≃ᵐY) (hRS : R.map root≪S)
    (j : X→ℝ) (hj : (fun x=>llr (R.map root) S (root x)) =ᵐ[R] j)
    (hJ : Integrable j (P.map (run steps))) (r : Y→Z) (hr : Measurable r) :
    let final := (P.map (root ∘ run steps)).map r
    klDiv final (S.map r) ≠ ⊤ ∧
      (klDiv final (S.map r)).toReal≤
        (klDiv P R).toReal+∫ x,(defect steps x+j (run steps x)) ∂P := by
  intro final
  let P' := P.map (run steps)
  have hm := run_measurable steps
  let : IsProbabilityMeasure P' := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  obtain ⟨ha,hd,hFin,hE⟩ := iterate P R steps hPR hI hv
  have hI' : Integrable (llr P' R) P' := llr_int_of_finite hFin
  obtain ⟨hf,hB⟩ := read_entropy_of_ref_defect P' R S root ha hRS hI' (ha.ae_eq hj) hJ r hr
  have hQ : final=(P'.map root).map r := by
    dsimp only [final,P'];rw [Measure.map_map root.measurable hm]
  rw [hQ]
  refine ⟨hf,hB.trans_eq ?_⟩
  have hjm : AEStronglyMeasurable j P' := hJ.aestronglyMeasurable
  have hJi : Integrable (fun x=>j (run steps x)) P := (integrable_map_measure hjm hm.aemeasurable).1 hJ
  rw [hE,integral_add hd hJi,integral_map hm.aemeasurable hjm]
  ring

end
end ColdStartV13.VisitImpulseEntropyChain

#print axioms ColdStartV13.VisitImpulseEntropyChain.iterate
#print axioms ColdStartV13.VisitImpulseEntropyChain.read_terminal


namespace ColdStartV13.VisitImpulseFibreRN
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Retain the original side x and push only its physical block.
The same kernel construction applies at a fixed outer clock value. -/
def after (κ : Kernel S A) (T : S×A→A) : Kernel S A :=
  (Kernel.id ×ₖ κ).map T

theorem after_apply (κ : Kernel S A) [IsMarkovKernel κ]
    (T : S×A→A) (hT : Measurable T) (x : S) :
    after κ T x = (κ x).map (fun a=>T (x,a)) := by
  have hf : Measurable (fun a=>T (x,a)) := hT.comp (measurable_const.prodMk measurable_id)
  ext1 t ht
  rw [after,Kernel.map_apply' _ hT _ ht,
    Kernel.id_prod_apply' _ _ (hT ht),Measure.map_apply hf ht]
  rfl

theorem pushed (ν₀ : Measure S) [IsFiniteMeasure ν₀] (κ : Kernel S A) [IsMarkovKernel κ]
    (T : S×A≃ᵐS×A) (hfix : ∀ z,(T z).1=z.1) :
    (ν₀ ⊗ₘ κ).map T = ν₀ ⊗ₘ after κ (fun z=>(T z).2) := by
  have ht : Measurable (fun z=>(T z).2) := measurable_snd.comp T.measurable
  let : IsMarkovKernel (after κ (fun z=>(T z).2)) := Kernel.IsMarkovKernel.map _ ht
  ext1 t ht'
  rw [Measure.map_apply T.measurable ht',Measure.compProd_apply (T.measurable ht'),Measure.compProd_apply ht']
  apply lintegral_congr
  intro x
  have hi : Measurable (fun a=>(T (x,a)).2) := ht.comp (measurable_const.prodMk measurable_id)
  rw [after_apply κ _ ht,Measure.map_apply hi (measurable_prodMk_left ht')]
  congr 1
  ext a
  simp only [Set.mem_preimage]
  rw [show T (x,a)=(x,(T (x,a)).2) from Prod.ext (hfix (x,a)) rfl]

/-- Product lifting of the true per-block density ratio. A moving
reference kernel is allowed (the initial clock); for Φ⁰ both reference
fibres are the original product Gaussian. No uniform conditional
entropy assumption is needed. -/
theorem lift [MeasurableSpace.CountableOrCountablyGenerated S A]
    (ν₀ : Measure S) [IsFiniteMeasure ν₀] (κ η : Kernel S A) [IsMarkovKernel κ] [IsMarkovKernel η]
    (T : S×A≃ᵐS×A) (hfix : ∀ z,(T z).1=z.1) (j : S×A→ℝ) (hj : Measurable j)
    (ha : ∀ᵐ x ∂ν₀,(κ x).map (fun a=>(T (x,a)).2) ≪ η x)
    (hJ : ∀ᵐ x ∂ν₀,
      (fun a=>llr ((κ x).map (fun b=>(T (x,b)).2)) (η x) ((T (x,a)).2)) =ᵐ[κ x]
      fun a=>j (x,a)) :
    (ν₀ ⊗ₘ κ).map T ≪ ν₀ ⊗ₘ η ∧
      (fun z=>llr ((ν₀ ⊗ₘ κ).map T) (ν₀ ⊗ₘ η) (T z)) =ᵐ[ν₀ ⊗ₘ κ] j := by
  let D := fun z=>(T z).2
  have hD : Measurable D := measurable_snd.comp T.measurable
  let κ' := after κ D
  let : IsMarkovKernel κ' := Kernel.IsMarkovKernel.map _ hD
  have hEq : (ν₀ ⊗ₘ κ).map T = ν₀ ⊗ₘ κ' := pushed ν₀ κ T hfix
  have hA : ν₀ ⊗ₘ κ' ≪ ν₀ ⊗ₘ η :=
    Measure.absolutelyContinuous_compProd_right_iff.mpr <| ha.mono fun x hx=>by
      simpa only [κ',after_apply κ D hD] using hx
  let f := fun z : S×A=>Real.log (κ'.rnDeriv η z.1 z.2).toReal
  have hf : Measurable f := (Kernel.measurable_rnDeriv κ' η).ennreal_toReal.log
  have hF : (fun z=>llr (ν₀ ⊗ₘ κ') (ν₀ ⊗ₘ η) z) =ᵐ[ν₀ ⊗ₘ κ'] f := by
    filter_upwards [hA.ae_eq (rnDeriv_measure_compProd_right ν₀ κ' η)] with z hz
    exact congrArg (fun x : ℝ≥0∞=>Real.log x.toReal) hz
  have hPull : (fun z=>llr (ν₀ ⊗ₘ κ') (ν₀ ⊗ₘ η) (T z)) =ᵐ[ν₀ ⊗ₘ κ] (f ∘ T) := by
    rw [←hEq] at hF
    change ∀ᵐ z ∂ν₀ ⊗ₘ κ, llr (ν₀ ⊗ₘ κ') (ν₀ ⊗ₘ η) (T z)=f (T z)
    have he := ae_of_ae_map T.measurable.aemeasurable hF
    rw [hEq] at he
    exact he
  have hSame : (f ∘ T) =ᵐ[ν₀ ⊗ₘ κ] j := by
    apply (Measure.ae_compProd_iff (measurableSet_eq_fun (hf.comp T.measurable) hj)).mpr
    filter_upwards [hJ,ha] with x hx hax
    have hDₓ : Measurable (fun a=>D (x,a)) := hD.comp (measurable_const.prodMk measurable_id)
    have hκ : κ' x=(κ x).map (fun a=>D (x,a)) := after_apply κ D hD x
    have ha' : κ' x≪η x := hκ.symm ▸ hax
    have he : (fun b=>κ'.rnDeriv η x b)=ᵐ[κ' x] (κ' x).rnDeriv (η x) :=
      ha'.ae_eq (Kernel.rnDeriv_eq_rnDeriv_measure (κ:=κ') (η:=η) (a:=x))
    rw [hκ] at he
    have hL := ae_of_ae_map hDₓ.aemeasurable he
    filter_upwards [hx,hL] with a hJx hRa
    change Real.log (κ'.rnDeriv η (T (x,a)).1 (D (x,a))).toReal = _
    rw [hfix,hRa]
    simpa only [hκ,D,llr] using hJx
  rw [hEq]
  exact ⟨hA,hPull.trans hSame⟩

end
end ColdStartV13.VisitImpulseFibreRN

#print axioms ColdStartV13.VisitImpulseFibreRN.pushed
#print axioms ColdStartV13.VisitImpulseFibreRN.lift


namespace ColdStartV13.VisitImpulseReferenceRead
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Real Finset
open ColdStartV13.VisitRankOneGaussian ColdStartV13.HeatLawSemigroup ColdStartV13.HeatTail ColdStartV13.HeatEndpoint
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open scoped ENNReal
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem two_reads (Q K : X→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X)
    (hK : K.adjoint.comp K=ContinuousLinearMap.id ℝ X) (horth : K.adjoint.comp Q=0) :
    (stdGaussian E).map (fun y=>(K.adjoint y,Q.adjoint y))=(stdGaussian X).prod (stdGaussian X) := by
  have hZ : K.adjoint ∘ remainder Q = K.adjoint := by
    funext x
    have hx : K.adjoint (Q (Q.adjoint x))=0 :=
      congrArg (fun M : X→L[ℝ]X=>M (Q.adjoint x)) horth
    simp [remainder,hx]
  have hI := (projection_indep_remainder Q hQ).comp measurable_id K.adjoint.continuous.measurable
  rw [Function.id_comp,hZ] at hI
  rw [hI.symm.map_prod_eq_prod_map_map K.adjoint.continuous.measurable.aemeasurable
    Q.adjoint.continuous.measurable.aemeasurable,projection_stdGaussian K hK,projection_stdGaussian Q hQ]

/-- From the true full Y/array reference, take the original W coordinate
and the independent perpendicular increment in Y, on the same bank. -/
theorem additive_read (μ : Measure X) [IsProbabilityMeasure μ]
    (Q K : X→L[ℝ]E)
    (hQ : Q.adjoint.comp Q=ContinuousLinearMap.id ℝ X)
    (hK : K.adjoint.comp K=ContinuousLinearMap.id ℝ X) (horth : K.adjoint.comp Q=0)
    {t : ℝ} (ht : 0≤t) :
    (μ.prod (stdGaussian E)).map (fun z=>(z.1+t • K.adjoint z.2,Q.adjoint z.2))=
      (heatLaw μ (t^2)).prod (stdGaussian X) := by
  let A := fun z : X×X => z.1+t • z.2
  let D := fun z : E=>(K.adjoint z,Q.adjoint z)
  have hA : Measurable A := by dsimp only [A];fun_prop
  have hD : Measurable D := K.adjoint.continuous.measurable.prodMk Q.adjoint.continuous.measurable
  have h1 : (μ.prod (stdGaussian E)).map (Prod.map id D)=μ.prod ((stdGaussian X).prod (stdGaussian X)) := by
    rw [←Measure.map_prod_map _ _ measurable_id hD,Measure.map_id,two_reads Q K hQ hK horth]
  rw [heatLaw,Real.sqrt_sq ht]
  let C : (X×X)×X≃ᵐX×(X×X) := MeasurableEquiv.prodAssoc
  have hC : ((μ.prod (stdGaussian X)).prod (stdGaussian X)).map C=
      μ.prod ((stdGaussian X).prod (stdGaussian X)) :=
    (measurePreserving_prodAssoc μ (stdGaussian X) (stdGaussian X)).map_eq
  have hInv : (μ.prod ((stdGaussian X).prod (stdGaussian X))).map C.symm =
      (μ.prod (stdGaussian X)).prod (stdGaussian X) := by
    rw [←hC,Measure.map_map C.symm.measurable C.measurable]
    rw [show (C.symm : X×(X×X)→(X×X)×X) ∘ C=id from funext C.symm_apply_apply,Measure.map_id]
  have h2 := congrArg (Measure.map (Prod.map A (id : X→X))) hInv
  rw [Measure.map_map (hA.prodMap measurable_id) C.symm.measurable,
    ←Measure.map_prod_map _ _ hA measurable_id,Measure.map_id] at h2
  rw [←h2,←h1,Measure.map_map ((hA.prodMap measurable_id).comp C.symm.measurable)
    (measurable_id.prodMap hD)]
  rfl

theorem lift_dot {n d : ℕ} (e v : Fin n→ℝ) :
    (lift (d:=d) e).adjoint.comp (lift v) =
      (∑ i,e i*v i) • ContinuousLinearMap.id ℝ (Space d) := by
  ext x i
  rw [ContinuousLinearMap.comp_apply,adjoint_apply_coord,smul_apply,
    ContinuousLinearMap.id_apply]
  change (∑ j,e j*lift v x (j,i))=(∑ j,e j*v j)*x i
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [lift_apply]
  ring

/-- Explicit perpendicular row (s e − f_*)/√(1−s²). A sign
change here would give the correct marginals but the wrong impulse map. -/
theorem actual_read {n d : ℕ} (P : Measure (Space d)) [IsProbabilityMeasure P]
    (e : Fin n→ℝ) (j : Fin n) (he : ∑ i,e i^2=1)
    {c s : ℝ} (hc : c∈Set.Icc 0 1) (hs : s∈Set.Ioo (-1:ℝ) 1) (hej : e j=s) :
    let b := c*s
    let Q := lift (d:=d) e
    let J := lift (d:=d) (basis j)
    ((heatLaw P (1-c^2)).prod (stdGaussian (ArraySpace n d))).map
        (fun z=>(z.1+b • Q.adjoint z.2-c • J.adjoint z.2,Q.adjoint z.2))=
      (heatLaw P (1-b^2)).prod (stdGaussian (Space d)) := by
  intro b Q J
  let t := √(1-s^2)
  let w := fun i=>s*e i-basis j i
  let v := fun i=>w i/t
  let K := lift (d:=d) v
  have ht : 0<t := Real.sqrt_pos.2 (by nlinarith [mul_pos (by linarith [hs.1] : 0<1+s) (by linarith [hs.2] : 0<1-s)])
  have ht₂ : t^2=1-s^2 := Real.sq_sqrt (by nlinarith [mul_pos (by linarith [hs.1] : 0<1+s) (by linarith [hs.2] : 0<1-s)])
  have hE : ∑ i,e i*basis j i=s := by simp [basis,hej]
  have hQ := lift_isometry (d:=d) e he
  have hW : ∑ i,w i^2=1-s^2 := by
    have heq (i : Fin n) : w i^2=s^2*e i^2-(2*s)*(e i*basis j i)+(basis j i)^2 := by
      dsimp only [w];ring
    simp_rw [heq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,he,hE,basis_unit]
    ring
  have hv : ∑ i,v i^2=1 := by
    simp only [v,div_pow]
    rw [←Finset.sum_div,hW,←ht₂,div_self (pow_ne_zero _ ht.ne')]
  have hK := lift_isometry (d:=d) v hv
  have horth : K.adjoint.comp Q=0 := by
    rw [show K.adjoint.comp Q=(lift (d:=d) v).adjoint.comp (lift e) from rfl,lift_dot]
    have hg (i : Fin n) : v i*e i=(s*e i^2-e i*basis j i)/t := by
      dsimp only [v,w]
      rw [div_mul_eq_mul_div];congr 1;ring
    have hz : ∑ i,v i*e i=0 := by
      calc
        _ = (s*(∑ i,e i^2)-(∑ i,e i*basis j i))/t := by
          simp_rw [hg]
          rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.mul_sum]
        _ = 0 := by rw [he,hE,mul_one,sub_self,zero_div]
    simpa only [hz] using (zero_smul ℝ (ContinuousLinearMap.id ℝ (Space d)))
  have hV (z : ArraySpace n d) : (c*t) • K.adjoint z=b • Q.adjoint z-c • J.adjoint z := by
    ext i
    change c*t*((lift v).adjoint z i)=b*((lift e).adjoint z i)-c*((lift (basis j)).adjoint z i)
    simp only [adjoint_apply_coord]
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [b,v,w]
    field_simp [ht.ne']
  let : IsProbabilityMeasure (heatLaw P (1-c^2)) := isProbabilityMeasure_heatLaw P _
  have h := additive_read (heatLaw P (1-c^2)) Q K hQ hK horth (t:=c*t) (mul_nonneg hc.1 ht.le)
  simp_rw [hV,←add_sub_assoc] at h
  rw [h]
  congr 1
  have hc₂ : 0≤1-c^2 := by nlinarith [mul_nonneg hc.1 (sub_nonneg.mpr hc.2),hc.1,hc.2]
  rw [heatLaw_add P hc₂ (sq_nonneg _)]
  congr 1
  dsimp [b]
  rw [mul_pow,ht₂]
  ring

end
end ColdStartV13.VisitImpulseReferenceRead

#print axioms ColdStartV13.VisitImpulseReferenceRead.actual_read

