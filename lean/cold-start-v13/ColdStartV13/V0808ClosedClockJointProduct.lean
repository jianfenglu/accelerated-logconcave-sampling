import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808ClosedClockGeometry
import ColdStartV13.V0808BorelSpatialJets
import ColdStartV13.VisitNativeAncestralDensity

/-! The same signed raw product is jointly measurable when the actual
likelihood varies with precision. The transport determinant and
reference are not differentiated in precision. -/
namespace ColdStartV13.V0808ClosedClockJointProduct
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitNativeAncestralDensity (vol)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808ClosedNativeChart (slice)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808ClosedNativeProduct (joint product output positionDir spareDir)
open ColdStartV13.V0808ClosedClockGeometry (shape shift)
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "S" => X×ArraySpace (n+1) d
local notation "I" => Icc (0:ℝ) (1/2)
local notation "J" => (ℝ×ℝ)×S

def test (C : Data d) (P : Measure X) (f : ℝ→S→ℝ) (u : ℝ→S) (z : J) : ℝ :=
  let a := shape C (z.1.1,z.2) (u z.1.2)
  (shift C P (z.1.1,z.2)) (0,a)+fderiv ℝ (Real.log ∘ f z.1.2) z.2 a

def row (C : Data d) (P : Measure X) (f : ℝ→S→ℝ) (α : ℝ→ℝ) (z : J) : ℝ :=
  ∑ i : Fin d,test C P f (fun _=>positionDir i) z*test C P f (fun p=>spareDir (α p) i) z

def mean (C : Data d) (P : Measure X) (f : ℝ→S→ℝ) (α : ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  ∫ y,f z.2 y*row C P f α (z,y) ∂vol d (n+1)

theorem test_measurable (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : ℝ→S→ℝ) (hf : Measurable (Function.uncurry f))
    (hs : ∀p,Differentiable ℝ (Real.log ∘ f p)) (u : ℝ→S) (hu : Measurable u) :
    Measurable (test C P f u) := by
  have hG := V0808ClosedClockGeometry.actual (n:=n) C P
  have h₁ : Measurable (fun z : J=>(z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h₂ : Measurable (fun z : J=>(z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have apply_meas {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace E] [BorelSpace E]
      [MeasurableSpace (E→L[ℝ]F)] [BorelSpace (E→L[ℝ]F)] [MeasurableSpace F] [BorelSpace F]
      [SecondCountableTopology E] {g : J→E→L[ℝ]F} {v : J→E}
      (hg : Measurable g) (hv : Measurable v) : Measurable (fun z=>g z (v z)) := by
    have he : Continuous (fun z : (E→L[ℝ]F) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    exact he.measurable.comp (hg.prodMk hv)
  have hA : Measurable (fun z : J=>shape C (z.1.1,z.2) (u z.1.2)) :=
    apply_meas (E:=S) (F:=S) (hG.1.measurable.comp h₁) (hu.comp (measurable_snd.comp measurable_fst))
  have hD := V0808BorelSpatialJets.fderiv_joint (fun p y=>Real.log (f p y))
    (Real.measurable_log.comp hf) hs
  exact (apply_meas (E:=ℝ×S) (F:=ℝ) (hG.2.measurable.comp h₁) (measurable_const.prodMk hA)).add
    (apply_meas (E:=S) (F:=ℝ) (hD.comp h₂) hA)

theorem mean_measurable (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : ℝ→S→ℝ) (hf : Measurable (Function.uncurry f))
    (hs : ∀p,Differentiable ℝ (Real.log ∘ f p)) (α : ℝ→ℝ) (hα : Measurable α) :
    Measurable (mean C P f α) := by
  have hR : Measurable (row C P f α) := by
    unfold row
    apply Finset.measurable_sum
    intro i _
    have hU : Measurable (fun p=>spareDir (α p) i : ℝ→S) := by
      unfold spareDir
      exact hα.smul measurable_const
    exact (test_measurable C P f hf hs (fun _=>positionDir i) measurable_const).mul
      (test_measurable C P f hf hs (fun p=>spareDir (α p) i) hU)
  have hK : Measurable (fun z : J=>f z.1.2 z.2) :=
    hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  have hPair : StronglyMeasurable (Function.uncurry (fun (z : ℝ×ℝ) (y : S)=>f z.2 y*row C P f α (z,y))) :=
    (hK.mul hR).stronglyMeasurable
  exact hPair.integral_prod_right.measurable

theorem row_exact (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : ℝ→S→ℝ) (α : ℝ→ℝ) (p t : ℝ) (ht : t∈I)
    (hf : ContDiff ℝ 2 (f p)) (hfP : ∀y,0<f p y) (y : S) :
    row C P f α ((t,p),y)=product C P (f p) (α p) (t,y) := by
  unfold row product
  apply Finset.sum_congr rfl
  intro i _
  simp only [test,← V0808ClosedClockGeometry.combine C P (f p) hf hfP _ (t,y) ht]

theorem exact_mean (C : Data d) (P : Measure X) [IsProbabilityMeasure P]
    (f : ℝ→S→ℝ) (α : ℝ→ℝ) (p t : ℝ) (ht : t∈I)
    (hf : ContDiff ℝ 2 (f p)) (hfP : ∀y,0<f p y)
    (e : S≃S) (he : ∀y,e y=slice C t y) (hS : ContDiff ℝ 3 e) (hInv : ContDiff ℝ 3 e.symm)
    (μ : Measure S) (hμ : μ=densityLaw (vol d (n+1)) (f p)) :
    mean C P f α (t,p) =∫y,output P (f p) (α p) t e y ∂μ.map (slice C t) := by
  let G := fun y=>product C P (f p) (α p) (t,y)
  have hG : Continuous G := continuousOn_univ.mp
    ((V0808ClosedNativeProduct.continuous C P (f p) hf hfP (α p)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _=>⟨ht,mem_univ _⟩))
  have hE : output P (f p) (α p) t e=G ∘ e.symm := by
    funext y
    have h := V0808ClosedNativeProduct.exact_product C P (f p) hf hfP (α p) ht e he hS hInv (e.symm y)
    rw [←he,Equiv.apply_symm_apply] at h
    exact h
  have hO := hE.symm ▸ (hG.comp hInv.continuous)
  have hT : Continuous (slice (n:=n) C t) := by
    rw [show slice (n:=n) C t=(e : S→S) from (funext he).symm]
    exact hS.continuous
  have hMap := integral_map (μ:=μ) hT.measurable.aemeasurable hO.aestronglyMeasurable
  rw [hMap]
  have hγ : (∫ y,G y ∂μ)=∫ y,f p y*G y ∂vol d (n+1) := by
    rw [hμ]
    change (∫ y,G y ∂(vol d (n+1)).withDensity (fun a=>(Real.toNNReal (f p a):ℝ≥0∞)))=_
    rw [integral_withDensity_eq_integral_smul hf.continuous.measurable.real_toNNReal]
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (hfP _).le,smul_eq_mul]
  calc
    _ = ∫ y,f p y*G y ∂vol d (n+1) :=
      integral_congr_ae (ae_of_all _ (fun y=>congrArg (f p y * ·) (row_exact C P f α p t ht hf hfP y)))
    _ = ∫ y,G y ∂μ := hγ.symm
    _ = _ := integral_congr_ae (ae_of_all _ (fun y=>
      (V0808ClosedNativeProduct.exact_product C P (f p) hf hfP (α p) ht e he hS hInv y).symm))

end
end ColdStartV13.V0808ClosedClockJointProduct

#assert_standard_axioms ColdStartV13.V0808ClosedClockJointProduct.test_measurable
#print axioms ColdStartV13.V0808ClosedClockJointProduct.test_measurable
#assert_standard_axioms ColdStartV13.V0808ClosedClockJointProduct.mean_measurable
#print axioms ColdStartV13.V0808ClosedClockJointProduct.mean_measurable
#assert_standard_axioms ColdStartV13.V0808ClosedClockJointProduct.row_exact
#print axioms ColdStartV13.V0808ClosedClockJointProduct.row_exact
#assert_standard_axioms ColdStartV13.V0808ClosedClockJointProduct.exact_mean
#print axioms ColdStartV13.V0808ClosedClockJointProduct.exact_mean
