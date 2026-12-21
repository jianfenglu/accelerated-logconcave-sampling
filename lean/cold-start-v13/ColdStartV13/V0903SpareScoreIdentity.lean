import ColdStartV13.V0903SampledOU
import ColdStartV13.VisitTerminalDiscardedDensity
import ColdStartV13.VisitTerminalGaussianScore
import ColdStartV13.VisitRawLogPrice
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import ColdStartV13.TwoNoiseScoreLaws
import Mathlib.Probability.Kernel.CompProdEqIff

namespace ColdStartV13.V0903SpareScoreIdentity

open Real MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos stdGaussian_eq_densityLaw)
open ColdStartV13.V0903OUFibre (observe law rel)
open ColdStartV13.VisitTerminalGaussianScore (log_normal)
open scoped ENNReal MeasureTheory ProbabilityTheory Topology
noncomputable section

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
    [MeasurableSpace S] [BorelSpace S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def kernel (κ : Kernel S E) (b : ℝ) : Kernel S E := (κ ×ₖ Kernel.const S (stdGaussian E)).map (observe b)

theorem measurable_observe_native (b : ℝ) : Measurable (observe (E:=E) b) := by
  change Measurable (fun z : E×E => b • z.1 + sqrt (1-b^2) • z.2)
  fun_prop

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
theorem kernel_apply (κ : Kernel S E) [IsMarkovKernel κ] (b : ℝ) (a : S) :
    kernel κ b a=law (κ a) b := by
  rw [kernel, Kernel.map_apply _ (by exact measurable_observe_native b), Kernel.prod_apply, Kernel.const_apply]
  rfl

instance {κ : Kernel S E} [IsMarkovKernel κ] {b : ℝ} : IsMarkovKernel (kernel κ b) :=
  ⟨fun a=>by rw [kernel_apply]; exact (Measure.isProbabilityMeasure_map_iff
    (show Measurable (observe (E:=E) b) by exact measurable_observe_native b).aemeasurable).2 inferInstance⟩

omit [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [BorelSpace S] in
/-- Retaining arbitrary (possibly correlated) source coordinates and then
attenuating the spare is exactly the iterated marginal/fibre law. -/
theorem original_law {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (s : A→S) (x : A→E) (hs : Measurable s) (hx : Measurable x) (b : ℝ) :
    (μ.map s) ⊗ₘ kernel (condDistrib x s μ) b=V0903SampledOU.draw μ s x b := by
  let q := μ.map s
  let : IsProbabilityMeasure q := (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 inferInstance
  let κ := condDistrib x s μ
  let J := fun z=>(s z,x z)
  let γ := stdGaussian E
  let R := (MeasurableEquiv.prodAssoc : (S×E)×E≃ᵐS×(E×E))
  have eJ : q ⊗ₘ κ=μ.map J := compProd_map_condDistrib hs.aemeasurable hx.aemeasurable
  have eP : (μ.map J).prod γ=(μ.prod γ).map (Prod.map J id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ γ (hs.prodMk hx) measurable_id
  let T := Prod.map (id : S→S) (observe (E:=E) b)
  have mO : Measurable (observe (E:=E) b) := by exact measurable_observe_native b
  have mT : Measurable T := measurable_id.prodMap mO
  change q ⊗ₘ kernel κ b=_
  rw [kernel,Measure.compProd_map mO,←TwoNoiseScoreLaws.compProd_prod_gaussian q κ,eJ,eP,
    Measure.map_map R.measurable ((hs.prodMk hx).prodMap measurable_id),
    Measure.map_map mT (R.measurable.comp ((hs.prodMk hx).prodMap measurable_id))]
  rfl

private theorem finiteDensity {X : Type*} [MeasurableSpace X] (v₀ : Measure X)
    (f : X→ℝ) (mf : Measurable f) (pf : ∀x,0≤f x) (ν : Measure X)
    [IsProbabilityMeasure ν] (hh : ν=densityLaw v₀ f) : Integrable f v₀ := by
  have mass := measure_univ (μ:=ν)
  rw [hh,densityLaw,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at mass
  exact ⟨mf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ pf)).2
    (lt_of_eq_of_lt mass ENNReal.one_lt_top)⟩

/-- In the smooth packed density of the *observed* spare draw, the native
vertical log score really is the fibrewise OU score in its Fisher identity.
The side-dependent normalizer is reconstructed from the actual Haar density
and cancels only in the vertical derivative. The Haar normalization of the
packed chart is not assumed to be one. -/
theorem vertical (q : Measure S) [IsProbabilityMeasure q] (κ : Kernel S E) [IsMarkovKernel κ]
    {b : ℝ} (hb : b∈Ioo (0:ℝ) 1)
    (h2 : ∀ᵐ a ∂q, MemLp id 2 (κ a)) (m : Measure (S×E)) [m.IsAddHaarMeasure]
    (Q : S×E→ℝ) (cQ : ContDiff ℝ 1 Q) (hpos : ∀ z,0<Q z)
    (hLaw : q ⊗ₘ kernel κ b=densityLaw m Q) :
    ∀ᵐ a ∂q, ∀ o v, fderiv ℝ (rel (κ a) b) o v=
      fderiv ℝ (log ∘ Q) (a,o) (0,v)+inner ℝ o v := by
  classical
  let P := q ⊗ₘ kernel κ b
  let vS := (Module.finBasis ℝ S).addHaar
  let M := vS.prod (volume : Measure E)
  let r := Measure.addHaarScalarFactor m M
  have hr : 0<(r:ℝ) := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m M)
  let F := fun z=>Q z*(r:ℝ)
  have hP : P=densityLaw M F := by
    refine hLaw.trans ?_
    unfold densityLaw
    rw [show m=(r:ℝ≥0∞) • M from Measure.isAddLeftInvariant_eq_smul _ _,withDensity_smul_measure]
    refine (withDensity_smul (μ:=M) (r:ℝ≥0∞) cQ.continuous.measurable.ennreal_ofReal).symm.trans ?_
    apply congrArg M.withDensity; funext x
    change (r:ℝ≥0∞)*ENNReal.ofReal (Q x)=ENNReal.ofReal (Q x*(r:ℝ))
    rw [show (r:ℝ≥0∞)=ENNReal.ofReal (r:ℝ) by simp,←ENNReal.ofReal_mul hr.le,mul_comm]
  have cF : Continuous F := cQ.continuous.mul_const _
  have fpos (z) : 0<F z := mul_pos (hpos z) hr
  let good := {a : S | Integrable (fun o=>F (a,o)) volume}
  have mg : MeasurableSet good := _root_.measurableSet_integrable cF.stronglyMeasurable
  have hInt := finiteDensity M F cF.measurable (fun z=>(fpos z).le) P hP
  have hG : ∀ᵐ a ∂vS,a∈good := hInt.prod_right_ae
  have hGood : ∀ᵐ z ∂M,z.1∈good := (Measure.quasiMeasurePreserving_fst (μ:=vS) (ν:=(volume : Measure E))).ae hG
  have hAbs : P ≪ M := hP ▸ withDensity_absolutelyContinuous _ _
  have hGoodP := hAbs.ae_le hGood
  have hGoodq : ∀ᵐ a ∂q,a∈good := by
    rw [←show P.map Prod.fst=q from Measure.fst_compProd q (kernel κ b)]
    exact (ae_map_iff measurable_fst.aemeasurable mg).2 hGoodP
  let D := fun z : S×E=>if z.1∈good then F z else stdDensity z.2
  have mD : Measurable D :=
    Measurable.ite (mg.preimage measurable_fst) cF.measurable (stdDensity_contDiff.continuous.measurable.comp measurable_snd)
  have cD (a : S) : Continuous (fun o=>D (a,o)) := by
    by_cases ha : a∈good
    · simp only [D,ha,ite_true]
      exact cF.comp (continuous_const (y:=a) |>.prodMk (continuous_id (X:=E)))
    · simpa [D,ha] using (stdDensity_contDiff (E:=E)).continuous
  have pD (z) : 0<D z := by by_cases hg : z.1∈good <;> simp [D,hg,fpos,stdDensity_pos]
  have iD (a : S) : Integrable (fun o=>D (a,o)) volume := by
    by_cases ha : a∈good
    · simpa [D,ha] using (show Integrable (fun o=>F (a,o)) volume from ha)
    · simpa [D,ha] using finiteDensity volume stdDensity stdDensity_contDiff.continuous.measurable
        (fun y=>(stdDensity_pos y).le) (stdGaussian E) stdGaussian_eq_densityLaw
  have sameD : P=densityLaw M D := hP.trans (withDensity_congr_ae
    (hGood.mono (fun z hz=>by simp [D,hz])))
  let Z := fun a : S=>∫o,D (a,o)
  let K := (Kernel.const S (volume : Measure E)).withDensity
    (fun a o=>ENNReal.ofReal (D (a,o)/Z a))
  obtain ⟨hK,hP',hZ,hDens⟩ := VisitTerminalDiscardedDensity.actual vS P D
    mD cD pD iD sameD
  let : IsMarkovKernel K := hK
  have hMarg : P.fst=q := Measure.fst_compProd q (kernel κ b)
  have hDis : (kernel κ b) =ᵐ[q] K :=
    Kernel.ae_eq_of_compProd_eq (by change P=q ⊗ₘ K; simpa only [hMarg] using hP')
  filter_upwards [hDis,h2,hGoodq] with a ha h2a hga
  have hSame := (kernel_apply κ b a).symm.trans (ha.trans (hDens a))
  simp only [D,hga,ite_true] at hSame
  have hDen : Z a=∫n, F (a,n) := by simp [Z,D,hga]
  rw [←hDen] at hSame
  obtain ⟨hl,hρ,_,_⟩ := V0903OUFibre.physical_rate (κ a) h2a hb
  let G := fun o=>stdDensity o*exp (rel (κ a) b o)
  have hEq : densityLaw volume G=densityLaw volume (fun o=>F (a,o)/Z a) := by
    rw [hρ,stdGaussian_eq_densityLaw] at hSame
    unfold densityLaw at hSame ⊢
    rw [←withDensity_mul _ stdDensity_contDiff.continuous.measurable.ennreal_ofReal
      hl.continuous.rexp.measurable.ennreal_ofReal] at hSame
    convert hSame using 2
    funext o
    exact ENNReal.ofReal_mul (stdDensity_pos o).le
  have gEq := ColdStartV13.VisitRawLogPrice.density_unique volume G (fun o=>F (a,o)/Z a)
    (stdDensity_contDiff.continuous.mul hl.continuous.rexp)
    ((cF.comp (continuous_const.prodMk continuous_id)).div_const _)
    (fun o=>(mul_pos (stdDensity_pos o) (exp_pos _)).le) (fun o=>(div_pos (fpos _) (hZ a)).le) hEq
  have logEq : rel (κ a) b = fun o=>log (Q (a,o))+(log (r:ℝ)-log (Z a))-log (stdDensity o) := by
    funext o
    have e := congrArg log (congrFun gEq o)
    change log (stdDensity o*exp (rel (κ a) b o))=log ((Q (a,o)*(r:ℝ))/Z a) at e
    rw [log_mul (stdDensity_pos o).ne' (exp_pos _).ne',log_exp,
      log_div (mul_pos (hpos _) hr).ne' (hZ a).ne',log_mul (hpos _).ne' hr.ne'] at e
    linarith only [e]
  intro o v
  have hLog := (cQ.log (fun x=>(hpos x).ne')).differentiable one_ne_zero
  have hL := (hLog (a,o)).hasFDerivAt.comp o (hasFDerivAt_prodMk_right a o)
  have hG : Differentiable ℝ (fun y : E => log (stdDensity y)) :=
    ((stdDensity_contDiff (E:=E)).log (fun x=>(stdDensity_pos x).ne')).differentiable (by decide)
  have hCalc := (hL.add_const (log (r:ℝ)-log (Z a))).sub (hG o).hasFDerivAt
  change HasFDerivAt (fun y : E=>log (Q (a,y))+(log (r:ℝ)-log (Z a))-log (stdDensity y)) _ o at hCalc
  rw [logEq,hCalc.fderiv]
  change fderiv ℝ (log ∘ Q) (a,o) (0,v)-fderiv ℝ (fun y=>log (stdDensity y)) o v=_
  rw [log_normal]
  ring

end
end ColdStartV13.V0903SpareScoreIdentity
#print axioms ColdStartV13.V0903SpareScoreIdentity.vertical

#assert_standard_axioms ColdStartV13.V0903SpareScoreIdentity.vertical
