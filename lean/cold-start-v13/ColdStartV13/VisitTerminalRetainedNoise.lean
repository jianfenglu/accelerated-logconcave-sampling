import ColdStartV13.GaussianObservationTwo
namespace ColdStartV13.VisitTerminalRetainedNoise
open MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianObservationTwo
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
 [BorelSpace E] [FiniteDimensional ℝ E]
local notation "γ" => (stdGaussian E)
theorem two_gaussians (a b : ℝ) (h : a^2+b^2=1) :
    MeasurePreserving (fun z : E×E => a • z.1+b • z.2) ((stdGaussian E).prod γ) γ := by
  have hr := stdGaussian_prod_rotate (E:=E) a (-b) (by simpa using h)
  let T := rotate (E:=E) a (-b)
  have hT : MeasurePreserving T ((stdGaussian E).prod γ) ((stdGaussian E).prod γ) := ⟨by fun_prop,hr⟩
  have hfst : MeasurePreserving (Prod.fst : E×E→E) ((stdGaussian E).prod γ) γ := measurePreserving_fst
  have H := hfst.comp hT
  convert H using 1
  funext z
  change a • z.1+b • z.2=a • z.1-(-b) • z.2
  simp
variable {A S : Type*} [MeasurableSpace A] [MeasurableSpace S]
/-- Keep an arbitrary statistic of the latent state jointly, including marks and positions.
No Gaussian or independence assumption on the latent measure. -/
theorem retained (μ : Measure A) [SFinite μ] (Y : A→S) (X : A→E)
    (hY : Measurable Y) (hX : Measurable X) {a b c : ℝ} (hc : 0<c) (hab : a^2+b^2=c^2) :
    (μ.prod ((stdGaussian E).prod γ)).map (fun z : A×(E×E) => (Y z.1,X z.1+a • z.2.1+b • z.2.2)) =
    (μ.prod γ).map (fun z : A×E => (Y z.1,X z.1+c • z.2)) := by
  have hsq : (a/c)^2+(b/c)^2=1 := by field_simp; nlinarith
  have ht := two_gaussians (E:=E) (a/c) (b/c) hsq
  let T := fun z : E×E => (a/c) • z.1+(b/c) • z.2
  have hm : MeasurePreserving (Prod.map (id : A→A) T) (μ.prod ((stdGaussian E).prod γ)) (μ.prod γ) :=
    (MeasurePreserving.id μ).prod ht
  rw [←hm.map_eq,Measure.map_map (by fun_prop) hm.measurable]
  congr 1
  funext z
  simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,id_eq,T,smul_add,smul_smul]
  rw [show c*(a/c)=a by field_simp,show c*(b/c)=b by field_simp,add_assoc]
end
end ColdStartV13.VisitTerminalRetainedNoise
#print axioms ColdStartV13.VisitTerminalRetainedNoise.retained
