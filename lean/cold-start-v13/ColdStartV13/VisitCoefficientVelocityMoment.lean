import ColdStartV13.VisitCoefficientHSContraction
import ColdStartV13.VisitCoefficientSourceBochner
import ColdStartV13.VisitCoefficientMaterialLaw
import ColdStartV13.RetainedWarmScore
import ColdStartV13.KineticMomentumEntropy
/-! The cutoff velocity is genuinely L² for finite conditional Gaussian KL.
All coefficient paths use the same one-observation law and the same score
second moment, independent of the number of retained columns. -/
namespace ColdStartV13.VisitCoefficientVelocityMoment
open MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.RetainedWarmScore
open ColdStartV13.VisitCoefficientHSContraction
open scoped ENNReal
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "γ" => stdGaussian X
local notation "Γ" => stdGaussian Y

theorem read_law (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hb : 0<β)
    (e : Fin m→ℝ) (he : (∑ i,e i^2)=β^2) :
    (sourceRetainedJoint μ (axis β e) β).fst.map (normalizedRead β e)=retainedLaw μ β := by
  let J := axis (d:=d) β e
  let r := normalizedRead (d:=d) β e
  let o := fun v : X×X=>β • v.1+Real.sqrt (1-β^2) • v.2
  let f := fun v : (X×X)×Y=>(replaceProjection J (o v.1) v.2,v.1.1)
  have hf : Measurable f := by unfold f o replaceProjection;fun_prop
  have ho : Measurable o := by unfold o;fun_prop
  have hr : Measurable r := r.continuous.measurable
  have hcomp : r ∘ Prod.fst ∘ f = o ∘ Prod.fst := by
    funext x
    change normalizedRead β e (replaceProjection J (o x.1) x.2)=o x.1
    rw [←axis_read β e]
    exact read_replacement J (axis_unit hb e he) _ _
  change ((((μ.prod γ).prod Γ).map f).map Prod.fst).map r=(μ.prod γ).map o
  rw [Measure.map_map measurable_fst hf,Measure.map_map hr (measurable_fst.comp hf),hcomp,
    ←Measure.map_map ho measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

theorem retained_second (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ}
    (h : klDiv μ γ≠⊤) : MemLp (id : X→X) 2 (retainedLaw μ β) := by
  obtain ⟨a,ha,hi⟩ := IsGaussian.exists_integrable_exp_sq γ
  have hμ := ColdStartV13.GibbsTransportAllLaws.numerator_memLp_two_of_entropy_exp_moment
    μ γ h ha (0:X) (by simpa only [sub_zero] using hi)
  have h1 : MemLp (Prod.fst : X×X→X) 2 (μ.prod γ) := hμ.comp_fst γ
  have h2 : MemLp (Prod.snd : X×X→X) 2 (μ.prod γ) := (IsGaussian.memLp_id γ 2 (by norm_num)).comp_snd μ
  let o := fun v : X×X=>β • v.1+Real.sqrt (1-β^2) • v.2
  have ho : Measurable o := (measurable_fst.const_smul β).add (measurable_snd.const_smul (Real.sqrt (1-β^2)))
  change MemLp id 2 ((μ.prod γ).map o)
  apply (memLp_map_measure_iff (g:=id) (μ:=μ.prod γ) (f:=o) measurable_id.aestronglyMeasurable ho.aemeasurable).mpr
  exact (h1.const_smul β).add (h2.const_smul (Real.sqrt (1-β^2)))

set_option maxHeartbeats 350000 in
theorem score_l2 (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ} (hβ : β^2<1)
    (hkl : klDiv μ γ≠⊤) : MemLp (z μ β) 2 (retainedLaw μ β) := by
  obtain ⟨K,hK,hKb⟩ := ell_derivative_growth μ hβ
  let o := fun v : X×X=>β • v.1+Real.sqrt (1-β^2) • v.2
  have ho : Measurable o := (measurable_fst.const_smul β).add (measurable_snd.const_smul (Real.sqrt (1-β^2)))
  let : IsProbabilityMeasure (retainedLaw μ β) := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).mpr inferInstance
  have hread := retained_second (β:=β) μ hkl
  have h1 : MemLp (fun x : X => (1:ℝ)+‖x‖) 2 (retainedLaw μ β) :=
    (memLp_const (μ:=retainedLaw μ β) (p:=2) (1:ℝ)).add hread.norm
  have h2 : MemLp (fun x : X => (|β⁻¹| *K)*(1+‖x‖)) 2 (retainedLaw μ β) :=
    h1.const_smul (|β⁻¹| *K)
  apply h2.mono (f:=z μ β) (z_C1 μ hβ).continuous.aestronglyMeasurable
  apply ae_of_all
  intro x
  simp only [z,norm_smul,Real.norm_eq_abs,LinearIsometryEquiv.norm_map]
  rw [abs_of_nonneg (by positivity : 0≤|β⁻¹| *K*(1+‖x‖))]
  exact (mul_le_mul_of_nonneg_left (hKb x) (abs_nonneg _)).trans_eq (by ring)

theorem velocity_energy (μ : Measure X) [IsProbabilityMeasure μ] {β : ℝ}
    (hb : 0<β) (hβ : β^2<1) (hkl : klDiv μ γ≠⊤)
    (e h : Fin m→ℝ) (he : (∑ i,e i^2)=β^2) :
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    Integrable (fun y=>‖velocity μ β e h y‖^2) law ∧
      (∫ y,‖velocity μ β e h y‖^2 ∂law)=(∑ i,h i^2)*(∫ x,‖z μ β x‖^2 ∂retainedLaw μ β) := by
  intro law
  let r := normalizedRead (d:=d) β e
  have hpush : law.map r = retainedLaw μ β := read_law μ hb e he
  have hz : MemLp (z μ β) 2 (law.map r) := hpush ▸ score_l2 μ hβ hkl
  have hm := hz.comp_of_map r.continuous.aemeasurable
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have heq (y : Y) : ‖velocity μ β e h y‖^2=(∑ i,h i^2)*‖z μ β (r y)‖^2 :=
    lift_sq h _
  simp_rw [heq]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,←hpush]
  congr 1
  exact (integral_map (μ:=law) (f:=fun x=>‖z μ β x‖^2) r.continuous.aemeasurable
    (((z_C1 μ hβ).continuous.norm.pow 2).aestronglyMeasurable)).symm
end
end ColdStartV13.VisitCoefficientVelocityMoment
#print axioms ColdStartV13.VisitCoefficientVelocityMoment.velocity_energy
