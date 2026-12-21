import ColdStartV13.OUMarkov
import ColdStartV13.GaussianObservationTwo
import ColdStartV13.HeatTail
import ColdStartV13.HeatEntropyDrop
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Exact joint laws and conditional marks on a two-increment heat path

This module uses an actual product of a prior and two standard Gaussians.
It identifies the early and late conditional mark with the actual
Gaussian posterior, then proves the genuine energy difference identity.
-/
namespace ColdStartV13.HeatMarkCoupling

open MeasureTheory ProbabilityTheory Filter Set InnerProductSpace
open ColdStartV13.GaussianConvolution (posterior)
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservationTwo
open ColdStartV13.HeatTail ColdStartV13.HeatEntropyDrop
open ColdStartV13.OUMarkov ColdStartV13.OUProjection
open scoped ENNReal ProbabilityTheory MeasureTheory Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [CompleteSpace F]

local notation "Γ" => stdGaussian E
local notation "Ω" => (E × E) × E

def coupledLaw (p : Measure E) : Measure Ω := (p.prod Γ).prod Γ
def priorPoint (x : Ω) : E := x.1.1
def early (v : ℝ) (x : Ω) : E := x.1.1 + Real.sqrt v • x.1.2
def late (v s : ℝ) (x : Ω) : E := early v x + Real.sqrt s • x.2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem measurable_priorPoint : Measurable (priorPoint : Ω → E) :=
  measurable_fst.comp measurable_fst

private theorem measurable_early (v : ℝ) : Measurable (early (E:=E) v) :=
  (continuous_fst.comp continuous_fst |>.add (continuous_const.smul
    (continuous_snd.comp continuous_fst))).measurable

private theorem measurable_late (v s : ℝ) : Measurable (late (E:=E) v s) :=
  (measurable_early v).add (continuous_const.smul continuous_snd).measurable

/-- Early latent/observation joint law on the actual enlarged product. -/
theorem coupled_early_joint (p : Measure E) (v : ℝ) :
    (coupledLaw p).map (fun z => (early v z, priorPoint z)) =
      observationJoint p (Real.sqrt v) := by
  unfold coupledLaw observationJoint priorPoint early
  rw [show (fun z : Ω => (z.1.1+Real.sqrt v • z.1.2,z.1.1)) =
      (fun z : E×E => (z.1 + Real.sqrt v • z.2,z.1)) ∘ Prod.fst by rfl,
    ← Measure.map_map (by fun_prop) measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

/-- The later joint law has variance v+s with the same actual latent.
This uses Gaussian rotation, not just an equality of observation
marginals. -/
theorem coupled_late_joint (p : Measure E) [IsProbabilityMeasure p] {v s : ℝ} (hv : 0 ≤ v) (hs : 0 ≤ s) :
    (coupledLaw p).map (fun z => (late v s z, priorPoint z)) =
      observationJoint p (Real.sqrt (v+s)) := by
  let g := Real.sqrt v
  let h := Real.sqrt s
  let c := rowCos g h
  let d := rowSin g h
  let K : E × E →L[ℝ] E × E := rotate c (-d)
  let ϕ : E × E × E → E×E := fun z => (z.1+Real.sqrt (v+s) • z.2.1,z.1)
  have hR : gainNorm g h = Real.sqrt (v+s) := by
    unfold gainNorm
    rw [show g^2=v from Real.sq_sqrt hv,show h^2=s from Real.sq_sqrt hs]
  have hCoe : c*Real.sqrt (v+s)=g ∧ d*Real.sqrt (v+s)=h := by
    rw [← hR]
    exact gain_components g h
  have hU : c^2+(-d)^2=1 := by rw [neg_sq]; exact row_unit g h
  have hmK : Measurable K := K.continuous.measurable
  have hmϕ : Measurable ϕ := by dsimp [ϕ]; fun_prop
  have hAssoc := (measurePreserving_prodAssoc p Γ Γ).map_eq
  have hProdAssoc : (coupledLaw p).map MeasurableEquiv.prodAssoc = p.prod ((Γ).prod Γ) := hAssoc
  have hD : (fun z : Ω => (late v s z, priorPoint z)) =
      (ϕ ∘ Prod.map id K) ∘ MeasurableEquiv.prodAssoc := by
    funext z
    change (z.1.1+g • z.1.2+h •z.2,z.1.1) =
      (z.1.1+Real.sqrt (v+s) • (c • z.1.2-(-d) • z.2),z.1.1)
    rw [neg_smul,sub_neg_eq_add,smul_add,smul_smul,smul_smul,mul_comm _ c,mul_comm _ d,
      hCoe.1,hCoe.2]
    congr 1
    abel
  have hM : Measurable (Prod.map (id : E→E) K : (E×E×E) → E×E×E) :=
    measurable_fst.prodMk (hmK.comp measurable_snd)
  rw [hD,← Measure.map_map (hmϕ.comp hM) MeasurableEquiv.prodAssoc.measurable,
    hProdAssoc,← Measure.map_map hmϕ hM,
    ← Measure.map_prod_map p ((Γ).prod Γ) measurable_id hmK,Measure.map_id,
    stdGaussian_prod_rotate c (-d) hU]
  unfold observationJoint
  have hFst : Measurable (Prod.map (id : E → E) (Prod.fst : E×E → E)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  rw [show ϕ = (fun z : E×E => (z.1 + Real.sqrt (v+s) • z.2,z.1)) ∘ Prod.map id Prod.fst by rfl,
    ← Measure.map_map (by fun_prop) hFst,
    ← Measure.map_prod_map p ((Γ).prod Γ) measurable_id measurable_fst,
    Measure.map_id,Measure.map_fst_prod,measure_univ,one_smul]

section Cond
variable [NormedSpace ℝ F]

/-- A genuine Gaussian observation joint determines the actual conditional
expectation of every integrable mark. The base probability space may
contain additional independent randomness. -/
theorem condExp_eq_posterior_of_joint {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) [IsProbabilityMeasure μ] (p : Measure E) [IsProbabilityMeasure p]
    {X Y : Ω₀ → E} (hX : Measurable X) (hY : Measurable Y) {r : ℝ} (hr : 0 < r)
    (hJoint : μ.map (fun z => (Y z,X z)) = observationJoint p r)
    {f : E → F} (hfM : StronglyMeasurable f) (hf : Integrable f p) :
    μ[fun z => f (X z) | (inferInstance : MeasurableSpace E).comap Y] =ᵐ[μ]
      fun z => ∫ x, f x ∂posterior p r (Y z) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hXm : μ.map X = p := by
    have hS := congrArg (fun ν : Measure (E×E) => ν.map Prod.snd) hJoint
    rw [Measure.map_map measurable_snd (hY.prodMk hX),observationJoint,
      Measure.map_map measurable_snd (by fun_prop)] at hS
    change μ.map X = (p.prod Γ).map Prod.fst at hS
    simpa only [Measure.map_fst_prod,measure_univ,one_smul] using hS
  have hYm : μ.map Y = (observationJoint p r).fst := by
    rw [← hJoint,Measure.fst,Measure.map_map measurable_fst (hY.prodMk hX)]
    rfl
  let K := posteriorKernel p r
  let : IsMarkovKernel K := posteriorKernel_markov p hr
  have hDis : μ.map (fun z => (Y z,X z)) = μ.map Y ⊗ₘ K := by
    rw [hJoint,hYm]
    exact observationJoint_disintegrates_fst p hr
  have hc := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hY hX hDis
  have hc' : (fun z => condDistrib X Y μ (Y z)) =ᵐ[μ] (fun z => K (Y z)) :=
    (hY.quasiMeasurePreserving μ).ae_eq_comp hc
  have hFi : Integrable (fun z => f (X z)) μ := by
    apply (integrable_map_measure hfM.aestronglyMeasurable hX.aemeasurable).1
    rw [hXm]
    exact hf
  refine (condExp_ae_eq_integral_condDistrib hY hX.aemeasurable hfM hFi).trans ?_
  exact hc'.mono fun z hz => by
    change condDistrib X Y μ (Y z) = K (Y z) at hz
    change (∫ x, f x ∂condDistrib X Y μ (Y z)) = ∫ x, f x ∂posterior p r (Y z)
    rw [hz,show K (Y z) = posterior p r (Y z) from posteriorKernel_apply _ _ _]

/-- Actual posterior mark at elapsed heat variance v. -/
def posteriorMark (p : Measure E) (f : E → F) (v : ℝ) (y : E) : F :=
  ∫ x, f x ∂posterior p (Real.sqrt v) y

end Cond

/-- The source squared-increment identity in additive heat coordinates,
with the actual latent, earlier observation, and fresh independent
Gaussian increment. -/
theorem heat_mark_squared_increment [InnerProductSpace ℝ F] (p : Measure E)
    [IsProbabilityMeasure p] {f : E → F} (hfM : StronglyMeasurable f) (hf : MemLp f 2 p)
    {v s : ℝ} (hv : 0 < v) (hs : 0 < s) :
    (∫ z, ‖posteriorMark p f v (early v z)-posteriorMark p f (v+s) (late v s z)‖^2
        ∂(coupledLaw p)) =
      (∫ z, ‖posteriorMark p f v (early v z)‖^2 ∂(coupledLaw p)) -
      (∫ z, ‖posteriorMark p f (v+s) (late v s z)‖^2 ∂(coupledLaw p)) := by
  let μ := coupledLaw p
  let : IsProbabilityMeasure μ := by unfold μ coupledLaw; infer_instance
  have hi := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hm1 := condExp_eq_posterior_of_joint μ p measurable_priorPoint (measurable_early v)
    (Real.sqrt_pos.mpr hv) (coupled_early_joint p v) hfM hi
  have hm2 := condExp_eq_posterior_of_joint μ p measurable_priorPoint (measurable_late v s)
    (Real.sqrt_pos.mpr (by positivity : 0 < v+s)) (coupled_late_joint p hv.le hs.le) hfM hi
  let m : E×E → F := f ∘ Prod.fst
  let Y : E×E → E := fun z => z.1+Real.sqrt v • z.2
  let step : E×E → E := fun z => z.1+Real.sqrt s • z.2
  have hY : Measurable Y := by dsimp [Y]; fun_prop
  have hstep : Measurable step := by dsimp [step]; fun_prop
  have hMark := markov_sufficiency_prod (μ:=p.prod Γ) (ν:=Γ) hY hstep (hi.comp_fst Γ)
  have he := (measurable_early (E := E) v).comap_le
  have hl := (measurable_late (E := E) v s).comap_le
  have hfL : MemLp (fun z : Ω => f (priorPoint z)) 2 μ := (hf.comp_fst Γ).comp_fst Γ
  have hID := markov_squared_increment he hl hfL hMark
  have hun {g k : Ω → F} (h : g =ᵐ[μ] k) :
      (∫ z, ‖g z‖^2 ∂μ) = ∫ z, ‖k z‖^2 ∂μ :=
    integral_congr_ae (h.mono fun z hz => congrArg (fun x : F => ‖x‖^2) hz)
  have hSub : (fun z => μ[fun z => f (priorPoint z) | (inferInstance : MeasurableSpace E).comap (early v)] z -
      μ[fun z => f (priorPoint z) | (inferInstance : MeasurableSpace E).comap (late v s)] z) =ᵐ[μ]
      fun z => posteriorMark p f v (early v z) - posteriorMark p f (v+s) (late v s z) := hm1.sub hm2
  rw [hun hSub,hun hm1,hun hm2] at hID
  exact hID

end
end ColdStartV13.HeatMarkCoupling
