import ColdStartV13.VisitControllerSpareDictionary
import ColdStartV13.VisitControllerTerminalAxes
import ColdStartV13.VisitSourceConditionalScore

/-! Realized controller-row maps push forward to precisely the canonical
Appendix B joint probability models. The seed spaces carry arbitrary
earlier histories and current projection arrays; only the independent
analysis Gaussian is adjoined here. -/
namespace ColdStartV13.VisitControllerObservationLaw
open MeasureTheory ProbabilityTheory WithLp Real
open ColdStartV13.VisitControllerSpareDictionary ColdStartV13.VisitControllerTerminalAxes
open ColdStartV13.VisitSourceConditionalScore ColdStartV13.VisitSourceSpareFibreLaw
open ColdStartV13.VisitPhysicalSourceKernels ColdStartV13.VisitInterpolatedMomentumLaw
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSpareSource
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
open ColdStartV13.VisitTerminalInterpolationGeometry ColdStartV13.VisitTerminalInterpolationRank
noncomputable section
set_option maxHeartbeats 220000
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]

private theorem map_noise_after_seed {E F Z : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace Z] (η : Measure Ω) [IsProbabilityMeasure η] (γ : Measure Z) [SFinite γ]
    {U : Ω → E} (hU : Measurable U) {F₀ : E×Z → F} (hF : Measurable F₀) :
    ((η.map U).prod γ).map F₀ = (η.prod γ).map (fun z => F₀ (U z.1,z.2)) := by
  have he := Measure.map_prod_map η γ hU (measurable_id (α:=Z))
  rw [Measure.map_id] at he
  rw [he,Measure.map_map hF (hU.prodMap measurable_id)]
  rfl

theorem indexedArray_measurable {d : ℕ} (p t m : ℕ) :
    Measurable (indexedArray (d:=d) p t m) := by
  unfold indexedArray source
  change Measurable (fun ω : Realization d => toLp 2 (fun ij : Fin m×Fin d => ω _))
  apply Measurable.comp (by fun_prop)
  exact measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)

theorem seedProjected_measurable {d : ℕ} (p H t : ℕ) (g₁ g₂ : ℝ)
    {P : Ω → Vec d} (hP : Measurable P) {ω : Ω → Realization d} (hω : Measurable ω) :
    Measurable (fun y => conditionedPhysicalArray p H t g₁ g₂ (P y) (ω y)) := by
  have hi := (indexedArray_measurable (d:=d) p t (actualCount p H)).comp hω
  have hP' : Measurable (fun y => toLp 2 (P y) : Ω → Space d) := by fun_prop
  unfold conditionedPhysicalArray replaceProjection
  fun_prop

def keptSpareContraction {p H d : ℕ} (g₁ g₂ : ℝ)
    (q : A×ArraySpace (actualCount p H) d) : Space d :=
  (lift (actualDirection p H g₁ g₂)).adjoint q.2

def controllerSpareSeed {d : ℕ} (p H t : ℕ) (g₁ g₂ : ℝ)
    (side : Ω → A) (P : Ω → Vec d) (ω : Ω → Realization d)
    (y : Ω) : (A×ArraySpace (actualCount p H) d)×Space d :=
  ((side y,retainedRows (spareID p H) (conditionedPhysicalArray p H t g₁ g₂ (P y) (ω y))),toLp 2 (P y))

theorem controllerSpareSeed_measurable {d : ℕ} (p H t : ℕ) (g₁ g₂ : ℝ)
    {side : Ω → A} (hside : Measurable side) {P : Ω → Vec d} (hP : Measurable P)
    {ω : Ω → Realization d} (hω : Measurable ω) :
    Measurable (controllerSpareSeed p H t g₁ g₂ side P ω) := by
  have hZ := seedProjected_measurable p H t g₁ g₂ hP hω
  have hr : Measurable (retainedRows (d:=d) (spareID p H)) := (retainedRows _).continuous.measurable
  have hP' : Measurable (fun y => toLp 2 (P y) : Ω → Space d) := by fun_prop
  exact (hside.prodMk (hr.comp hZ)).prodMk hP'

def controllerSpareObserved {d : ℕ} (p H t : ℕ) (g₁ g₂ v : ℝ)
    (side : Ω → A) (P : Ω → Vec d) (ω : Ω → Realization d)
    (q : Ω×Space d) : (A×ArraySpace (actualCount p H) d)×Space d :=
  let Z := physicalSpareReveal p H t g₁ g₂ v (P q.1) (ω q.1,q.2)
  ((side q.1,retainedRows (spareID p H) Z),sparePart (spareID p H) Z)

omit [MeasurableSpace A] [MeasurableSpace Ω] in
theorem controller_spare_observed_eq {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ) (g₁ g₂ : ℝ) {v : ℝ}
    (hv : 10 ≤ v) (side : Ω → A) (P : Ω → Vec d) (ω : Ω → Realization d) (q : Ω×Space d) :
    controllerSpareObserved p H t g₁ g₂ v side P ω q =
      let y := controllerSpareSeed p H t g₁ g₂ side P ω q.1
      (y.1,sourceSpareRow (spareCurvature p H g₁ g₂) v
        (keptSpareContraction (p:=p) (H:=H) g₁ g₂ y.1) (y.2,q.2)) := by
  dsimp only [controllerSpareObserved,controllerSpareSeed]
  rw [spare_reveal_retains_actual_rows H t g₁ g₂ v (P q.1) (ω q.1) q.2]
  have hrow := actual_controller_spare_source_read hp H t g₁ g₂ hv (P q.1) (ω q.1) q.2
  exact congrArg (fun r => ((side q.1,retainedRows (spareID p H)
    (conditionedPhysicalArray p H t g₁ g₂ (P q.1) (ω q.1))),r)) hrow

theorem controller_spare_observed_law {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ) (g₁ g₂ : ℝ) {v : ℝ}
    (hv : 10 ≤ v) (η : Measure Ω) [IsProbabilityMeasure η] {side : Ω → A} (hside : Measurable side)
    {P : Ω → Vec d} (hP : Measurable P) {ω : Ω → Realization d} (hω : Measurable ω) :
    (η.prod (stdGaussian (Space d))).map (controllerSpareObserved p H t g₁ g₂ v side P ω) =
      sourceSpareUpper (A:=A×ArraySpace (actualCount p H) d) (I:=Fin d)
        (η.map (controllerSpareSeed p H t g₁ g₂ side P ω))
        (fun _ => spareCurvature p H g₁ g₂) (keptSpareContraction (p:=p) (H:=H) g₁ g₂) v := by
  let U := controllerSpareSeed p H t g₁ g₂ side P ω
  let c := fun _ : A×ArraySpace (actualCount p H) d => spareCurvature p H g₁ g₂
  let m := keptSpareContraction (p:=p) (H:=H) (d:=d) (A:=A) g₁ g₂
  let D : ((A×ArraySpace (actualCount p H) d)×Space d)×Space d →
        (A×ArraySpace (actualCount p H) d)×(Space d×Space d) :=
    fun z => (z.1.1,(z.1.2,z.2))
  let Sp := fun z : (A×ArraySpace (actualCount p H) d)×(Space d×Space d) =>
    sourceSpareRow (c z.1) v (m z.1) z.2
  let F₀ := fun z : ((A×ArraySpace (actualCount p H) d)×Space d)×Space d =>
    (z.1.1,(Sp ∘ D) z)
  have hU : Measurable U := controllerSpareSeed_measurable p H t g₁ g₂ hside hP hω
  have hm : Measurable m := (lift (actualDirection p H g₁ g₂)).adjoint.continuous.measurable.comp measurable_snd
  have hD : Measurable D := by unfold D; fun_prop
  have hS : Measurable Sp := sourceSpareRow_measurable
    (A:=A×ArraySpace (actualCount p H) d) (I:=Fin d) (c:=c) (m:=m) measurable_const hm v
  have hF : Measurable F₀ := measurable_fst.fst.prodMk (hS.comp hD)
  have hl := map_noise_after_seed η (stdGaussian (Space d)) hU hF
  have hr : controllerSpareObserved p H t g₁ g₂ v side P ω = fun q => F₀ (U q.1,q.2) :=
    funext (controller_spare_observed_eq hp H t g₁ g₂ hv side P ω)
  unfold sourceSpareUpper
  exact (congrArg (fun f => (η.prod (stdGaussian (Space d))).map f) hr).trans hl.symm

private theorem terminalRowsCoord_measurable {p H d : ℕ} (t : ℕ)
    {B : Ω → ArraySpace (actualCount p H) d} (hB : Measurable B)
    {ω : Ω → Realization d} (hω : Measurable ω) (i : TerminalSlot p H) (j : Fin d) :
    Measurable (fun y => terminalRows p H d t (B y) (ω y) i j) := by
  cases i with
  | none =>
    change Measurable (fun y => ω y (.inr (⟨p,.position t⟩,j)))
    exact (measurable_pi_apply _).comp hω
  | some k =>
    change Measurable (fun y => B y (k,j))
    have hAt : Continuous (fun x : ArraySpace (actualCount p H) d => x (k,j)) := by fun_prop
    exact hAt.measurable.comp hB

theorem seedReadRows_measurable {p H d : ℕ} (t : ℕ) (e : Coeff p H)
    {B : Ω → ArraySpace (actualCount p H) d} (hB : Measurable B)
    {ω : Ω → Realization d} (hω : Measurable ω) :
    Measurable (fun y => readRows t (B y) (ω y) e) := by
  change Measurable (fun y => toLp 2 (fun i : Fin d => ∑ k, e k*terminalRows p H d t (B y) (ω y) k i))
  apply Measurable.comp (by fun_prop)
  refine measurable_pi_iff.mpr fun i => ?_
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (terminalRowsCoord_measurable t hB hω k i)

def controllerTerminalSeed {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ) (g₁ g₂ h : ℝ)
    (Y : Ω → A) (B : Ω → ArraySpace (actualCount p H) d) (ω : Ω → Realization d)
    (y : Ω) : (A×Space d)×Space d :=
  let g := actualTerminalGeometry hp H g₁ g₂
  let T := readRows t (B y) (ω y)
  ((Y y,T (n g)),T (g.e+h • d0 g))

theorem controllerTerminalSeed_measurable {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ) (g₁ g₂ h : ℝ)
    {Y : Ω → A} (hY : Measurable Y) {B : Ω → ArraySpace (actualCount p H) d} (hB : Measurable B)
    {ω : Ω → Realization d} (hω : Measurable ω) :
    Measurable (controllerTerminalSeed hp H t g₁ g₂ h Y B ω) := by
  let g := actualTerminalGeometry hp H g₁ g₂
  exact (hY.prodMk (seedReadRows_measurable t (n g) hB hω)).prodMk
    (seedReadRows_measurable t (g.e+h • d0 g) hB hω)

def controllerTerminalObserved {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ) (g₁ g₂ h v : ℝ)
    (Y : Ω → A) (B : Ω → ArraySpace (actualCount p H) d) (ω : Ω → Realization d)
    (q : Ω×Space d) : (A×Space d)×Space d :=
  let g := actualTerminalGeometry hp H g₁ g₂
  let T := readRows t (B q.1) (ω q.1)
  ((Y q.1,T (n g)),terminalRead g T v h q.2)

theorem controller_terminal_observed_law {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ) (g₁ g₂ h v : ℝ)
    (η : Measure Ω) [IsProbabilityMeasure η] {Y : Ω → A} (hY : Measurable Y)
    {B : Ω → ArraySpace (actualCount p H) d} (hB : Measurable B)
    {ω : Ω → Realization d} (hω : Measurable ω) :
    (η.prod (stdGaussian (Space d))).map (controllerTerminalObserved hp H t g₁ g₂ h v Y B ω) =
      sourceInterpolatedUpper (η.map (controllerTerminalSeed hp H t g₁ g₂ h Y B ω))
        (fun _ => chi (actualTerminalGeometry hp H g₁ g₂)) (fun _ => h) v := by
  let U := controllerTerminalSeed hp H t g₁ g₂ h Y B ω
  let k := chi (actualTerminalGeometry hp H g₁ g₂)
  let F₀ := fun z : ((A×Space d)×Space d)×Space d =>
    (z.1.1,interpolatedRow k h v (z.1.2,z.2))
  have hU : Measurable U := controllerTerminalSeed_measurable hp H t g₁ g₂ h hY hB hω
  have hF : Measurable F₀ := measurable_fst.fst.prodMk
    ((sourceInterpolateRow_measurable (A:=A×Space d) (I:=Fin d) (k:=fun _ => k)
      (h:=fun _ => h) measurable_const measurable_const v).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))
  exact (map_noise_after_seed _ _ hU hF).symm

end
end ColdStartV13.VisitControllerObservationLaw
open ColdStartV13.VisitControllerObservationLaw
#print axioms controller_spare_observed_law
#print axioms controller_terminal_observed_law
