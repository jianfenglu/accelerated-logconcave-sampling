import ColdStartV13.VisitGaussianV0704Step27AuxiliaryPair
import ColdStartV13.VisitGaussianOffTreeReturnRMS

open private ColdStartV13.VisitGaussianOffTreeReturnRMS.rms_of_lintegral
  from ColdStartV13.VisitGaussianOffTreeReturnRMS
namespace ColdStartV13.VisitGaussianV0704Step28AuxiliaryPrice
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeFiniteReplay ColdStartV13.VisitGaussianOffTreeHistoryState
open ColdStartV13.VisitGaussianOffTreeStoredForces ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitGaussianOffTreeReturnRMS ColdStartV13.VisitGaussianV0704Step27AuxiliaryPair
open ColdStartV13.VisitGaussianOffTreeEndG (fitG)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base)
open ColdStartV13.VisitRMS (rms)
open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal
noncomputable section
universe uInput uHistory
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "γ" => stdGaussian E

def usedPair {Ω : Type uInput} {H : Type uHistory} (C : Data d) (B : ClockBank d) (k : ℕ)
    (s : H→State C.p d) (entry : Ω→H) (noise : Ω→Noise C.p d) (w : Ω) : Z :=
  pairedRead C B k (s (entry w)) (noise w)

/-- Pull the verified fresh renderer onto the actual realization.  The
sole interface hSource is a raw private-subtree product to be proved by
native disjoint tags, not a postulated law of W, G or the fitted error. -/
theorem pull {Ω : Type uInput} {H : Type uHistory} [MeasurableSpace Ω] [MeasurableSpace H]
    (ν : Measure Ω) (μ : Measure H) [IsProbabilityMeasure μ]
    (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) {b k : ℕ} {cfg : Config C.p d}
    (s : H→State C.p d) (F : Family C b (k+1) cfg s) (hQ : ∀h,Consistent C (s h))
    (aux : cfg.task=.auxiliary) (entry : Ω→H) (noise : Ω→Noise C.p d)
    (hSource : HasLaw (fun w=>(entry w,project C (k+1) cfg (noise w)))
      (μ.prod (Measure.pi fun _ : Slot C (k+1) cfg=>γ)) ν) :
    HasLaw (fun w=>(entry w,usedPair C B k s entry noise w)) (μ.prod (Measure.prod γ γ)) ν := by
  obtain ⟨K,MP,hSame⟩:=VisitGaussianV0704Step27AuxiliaryPair.retained μ C B bank s F hQ aux
  have e : (fun w=>(entry w,usedPair C B k s entry noise w)) =
      (fun p=>(p.1,K p)) ∘ (fun w=>(entry w,project C (k+1) cfg (noise w))) := by
    funext w
    exact Prod.ext rfl (hSame (entry w) (noise w)).symm
  rw [e]
  exact MP.hasLaw.comp hSource

/-- The actual off-tree signed comparison residual, inserted with the
original δ⁻¹ from the return formula. The same B used by every previous
comparison call supplies both the true clock and the numerical error pay. -/
theorem price {Ω : Type uInput} {H : Type uHistory} [MeasurableSpace Ω] [MeasurableSpace H]
    (ν : Measure Ω) (μ : Measure H) [IsProbabilityMeasure μ]
    (C : Data d) (B : ClockBank d) (bank : GenuineBank C B) (p : ℕ) (P : Priced.{uHistory} C B p)
    {b k : ℕ} {cfg : Config C.p d} (s : H→State C.p d)
    (F : Family C b (k+1) cfg s) (hQ : ∀h,Consistent C (s h)) (aux : cfg.task=.auxiliary)
    (entry : Ω→H) (noise : Ω→Noise C.p d)
    (hSource : HasLaw (fun w=>(entry w,project C (k+1) cfg (noise w)))
      (μ.prod (Measure.pi fun _ : Slot C (k+1) cfg=>γ)) ν) :
    let x:=fun h=>center (s h)
    let z:=usedPair C B k s entry noise
    let r:=cfg.row.radius
    let δ:=cfg.row.speed
    let R:=VisitScales.R C.q (r*δ)
    let hv:=valid C F.ready
    let err:=fun w=>δ⁻¹ • ((B r R δ (x (entry w)) 1 (z w)).2-fitG C hv (x (entry w)) (z w))
    MemLp err 2 ν ∧ rms ν err≤((base C)⁻¹)^p := by
  intro x z r δ R hv err
  let f := fun w:H×Z=>δ⁻¹ • ((B r R δ (x w.1) 1 w.2).2-fitG C hv (x w.1) w.2)
  let V := fun w=>(entry w,z w)
  have hV : HasLaw V (μ.prod (Measure.prod γ γ)) ν := pull ν μ C B bank s F hQ aux entry noise hSource
  have hx : Measurable x := center_measurable F
  obtain ⟨A,φ,hG⟩:=bank hv
  have hδ : 0<δ := (by norm_num : (0:ℝ)<1/2).trans_le hv.speed
  have hM : Measurable f := by
    let e := (hx.comp measurable_fst).prodMk (measurable_snd : Measurable (Prod.snd : H×Z→Z))
    exact (((VisitGaussianOffTreeMeasurableEnd.measurable_end C (radius_pos C hv) hv.radius_hi
      (ratio_pos C hv) hv.ratio_hi hδ A φ _ hG).comp e).sub
      ((VisitGaussianOffTreeRandomResidual.fitted_continuous C hv).measurable.comp e)).const_smul δ⁻¹
  let γ₂ := Measure.prod γ γ
  let g := fun w : H×Z=>ENNReal.ofReal (‖f w‖^2)
  have hg : AEMeasurable g (μ.prod γ₂) :=
    (hM.norm.pow_const 2).ennreal_ofReal.aemeasurable
  have hPull : (∫⁻ w,g (V w) ∂ν)=(∫⁻ w,g w ∂(μ.prod γ₂)) := hV.lintegral_comp hg
  have hB := P hv μ x hx
  have hB' : (∫⁻ w,g w ∂(μ.prod γ₂))≤ENNReal.ofReal ((((base C)⁻¹)^p)^2) := by
    simpa only [g,f,γ₂,norm_smul,norm_sub_rev] using hB
  have hE : (∫⁻ w,ENNReal.ofReal (‖err w‖^2) ∂ν)≤ENNReal.ofReal ((((base C)⁻¹)^p)^2) :=
    hPull.trans_le hB'
  exact ColdStartV13.VisitGaussianOffTreeReturnRMS.rms_of_lintegral ν err (hM.comp_aemeasurable hV.aemeasurable).aestronglyMeasurable
    (by unfold ColdStartV13.VisitCoefficientPhysicalDyadic.base;positivity) hE
end
end ColdStartV13.VisitGaussianV0704Step28AuxiliaryPrice
#print axioms ColdStartV13.VisitGaussianV0704Step28AuxiliaryPrice.pull
#print axioms ColdStartV13.VisitGaussianV0704Step28AuxiliaryPrice.price
