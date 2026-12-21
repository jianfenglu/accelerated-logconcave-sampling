import ColdStartV13.VisitGaussianNativeComparisonStep
import ColdStartV13.VisitGaussianNativeShiftRestore
import ColdStartV13.VisitGaussianOffTreeStoredForces
import ColdStartV13.VisitGaussianOffTreeHistoryOutput
import ColdStartV13.VisitGaussianOffTreeOutputIH

open private ColdStartV13.VisitGaussianOffTreeOutputIH.force_transport
  from ColdStartV13.VisitGaussianOffTreeOutputIH
namespace ColdStartV13.VisitGaussianV0704Step02PhysicalHistory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareRoot
open ColdStartV13.VisitGaussianOffTreeHistoryState ColdStartV13.VisitGaussianOffTreeLive
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeStoredForces
open ColdStartV13.VisitGaussianPhysicalReplayW ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonImpulseGrowth
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def nominal (C : Data d) (i : Clock C.p) : List (Clock C.p)→Config C.p d
  | [] => initialCfg .physical 0 0 i
  | j::l => let cfg:=nominal C i l
    outputCfg cfg (gridRows C.q C.L cfg 0 0) j

theorem nominal_task (C : Data d) (i : Clock C.p) (l : List (Clock C.p)) :
    (nominal C i l).task=.physical := by
  induction l with
  | nil => rfl
  | cons j l ih => exact ih

private theorem root_continuous (C : Data d) (X : E) :
    Continuous (fun Z : E=>C.frame.rootSolve X Z) := by
  have hR : Continuous (fun Z : E=>rootRight C.p X Z) :=
    continuous_pi fun i=>(continuous_const.add
      (continuous_id.const_smul (Quadrature.node ((2^C.p)^2) i/2)))
  exact (solve_lipschitz (rootMatrix C.p) (fun i=>C.frame.force (rootRadius C.p i))
    C.frame.root_force_lip C.frame.root_row C.frame.root_contract).continuous.comp hR

theorem root {H : Type*} [MeasurableSpace H] (C : Data d) (X : E) (Z : H→E)
    (hZ : Measurable Z) (i : Clock C.p) :
    Family C 0 (C.k/2-1) (nominal C i []) (fun h=>initial C .physical X (Z h) i) := by
  refine ⟨VisitGaussianOffTreeLive.root C .physical 0 0 i,
    fun h=>VisitGaussianOffTreeLive.root C .physical _ _ i,?_ ,
    ?_,?_,?_⟩
  · intro h
    let u : Vec d := ofLp X
    let v : Vec d := ofLp (Z h)
    have hl : label (initialStored u v i)=label (initialStored (0:Vec d) 0 i) := rfl
    have hs : scopeLabels (initialScope (p:=C.p) u v)=
        scopeLabels (initialScope (p:=C.p) (0:Vec d) 0) := by
      simp only [scopeLabels,initialScope,List.map_cons,List.map_nil]
      apply congrArg (fun f : Key C.p→Option (Label C.p)=>[f])
      funext a
      cases a <;> rfl
    exact congrArg₂ (fun row scope=>(⟨row,scope,[.root i.val],.physical⟩ : Layout C.p)) hl hs
  · let c : ℝ := Quadrature.node ((2^C.p)^2) i/2
    change Measurable (fun h=>X+c • Z h)
    have hm : Measurable (fun h=>c • Z h) := hZ.const_smul c
    exact (measurable_const : Measurable (fun _ : H=>X)).add hm
  · rintro ⟨n,key⟩
    cases n with
    | zero =>
      cases key with
      | inl j =>
        let c : ℝ := Quadrature.node ((2^C.p)^2) j/2
        change Measurable (fun h=>X+c • Z h)
        have hm : Measurable (fun h=>c • Z h) := hZ.const_smul c
        exact (measurable_const : Measurable (fun _ : H=>X)).add hm
      | inr j => exact measurable_const
    | succ n => exact measurable_const
  · rintro ⟨n,key⟩
    cases n with
    | zero =>
      cases key with
      | inl j =>
        change Measurable (fun h=>C.frame.force (rootRadius C.p j) (C.frame.rootSolve X (Z h) j))
        exact ((C.frame.root_force_lip j).continuous.comp
          ((continuous_apply j).comp (root_continuous C X))).measurable.comp hZ
      | inr j => exact measurable_const
    | succ n => exact measurable_const

/-- The physical entering family is defined for any values of its
already observed marks, not just on a set of full source measure.
Its new table has the original exact fit, and every addressed force
remains the numerical force of its own creator table. -/
theorem output {H : Type*} [MeasurableSpace H] (C : Data d)
    {b k : ℕ} {cfg : Config C.p d} {s : H→State C.p d}
    (F : Family C b (k+1) cfg s) (hStored : ∀h,Consistent C (s h))
    (W G : H→E) (hW : Measurable W) (hG : Measurable G) (i : Clock C.p) :
    let S := fun h=>restore C (s h) (W h)
    let next := fun h=>advance C (s h) (VisitGaussianOffTreeLive.valid C (F.live h))
      ⟨S h,W h,G h⟩ i
    Family C (b+1) k (outputCfg cfg (gridRows C.q C.L cfg 0 0) i) next ∧
      ∀h,Consistent C (next h) := by
  intro S next
  have hr h : (s h).cfg.row.radius=cfg.row.radius :=
    congrArg (Label.r ∘ Layout.row) (F.layout h)
  have hd h : (s h).cfg.row.speed=cfg.row.speed :=
    congrArg (Label.δ ∘ Layout.row) (F.layout h)
  have hR h : radiusRatio C (s h)=VisitScales.R C.q (cfg.row.radius*cfg.row.speed) := by
    simp only [radiusRatio,hr h,hd h]
  have hS : Measurable S := by
    have e : S=fun h=>readCorrection (s h) +
        (cfg.row.radius*VisitShift.endpoint (VisitScales.R C.q (cfg.row.radius*cfg.row.speed))) • W h := by
      funext h
      simp only [S,restore,hr h,hR h]
    rw [e]
    let c : ℝ := cfg.row.radius*VisitShift.endpoint
      (VisitScales.R C.q (cfg.row.radius*cfg.row.speed))
    have hm : Measurable (fun h=>c • W h) := hW.const_smul c
    exact (correction_measurable F).add hm
  have hN := VisitGaussianOffTreeHistoryOutput.output F S G hS hG i
  have hP h := ColdStartV13.VisitGaussianOffTreeOutputIH.force_transport C
    (VisitGaussianOffTreeLive.valid C (F.live h)) (VisitGaussianOffTreeLive.valid C F.ready)
    (hr h) (hR h) (hd h) (center (s h)) (normalizedW C (s h) (S h),G h)
  have hEq : (fun h=>VisitGaussianOffTreeHistoryOutput.update C
      (VisitGaussianOffTreeLive.valid C F.ready) (s h) (S h) (G h) i)=next := by
    funext h
    let T := gridRows C.q C.L (s h).cfg (fun j=>(S h) j) (fun j=>(G h) j)
    exact congrArg (fun Q : Cube C.p→E=>VisitGaussianOffTreeCompareVisit.output (s h) T Q i)
      (hP h).symm
  rw [hEq] at hN
  refine ⟨hN,?_⟩
  intro h
  exact VisitGaussianOffTreeStoredForces.output C (s h) (shapes C (F.live h).1).1
    (hStored h) (VisitGaussianOffTreeLive.valid C (F.live h)) (S h) (G h) i

end
end ColdStartV13.VisitGaussianV0704Step02PhysicalHistory
#print axioms ColdStartV13.VisitGaussianV0704Step02PhysicalHistory.root
#print axioms ColdStartV13.VisitGaussianV0704Step02PhysicalHistory.output
