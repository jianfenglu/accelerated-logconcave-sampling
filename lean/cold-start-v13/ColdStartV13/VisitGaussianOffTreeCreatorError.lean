import ColdStartV13.VisitGaussianOffTreeLayout
import ColdStartV13.VisitStorageBridge

namespace ColdStartV13.VisitGaussianOffTreeCreatorError
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitStorageBridge
open ColdStartV13.VisitGaussianOffTreeLayout
noncomputable section

private theorem entry_labels {p d : ℕ} (s : Scope p d) (a : Addr p×ℝ) :
    entrySq s a =
      match ((scopeLabels s)[a.1.1]?).bind (fun tb=>tb a.1.2) with
      | some col => (a.2/col.δ)^2
      | none => 0 := by
  simp only [entrySq,Scope.getRow,scopeLabels,List.getElem?_map]
  cases hh:s[a.1.1]? with
  | none => rfl
  | some tb =>
    cases h:tb a.1.2 <;> simp [h,label]

/-- The normal calibration is exactly shared by the coupled visits:
it depends only on stored reference coefficients and referenced speeds. -/
theorem shiftNorm_eq {p d : ℕ} {cfg cfg' : Config p d} (h : layout cfg=layout cfg') :
    shiftNorm cfg.scope cfg.row=shiftNorm cfg'.scope cfg'.row := by
  have hr : cfg.row.refs=cfg'.row.refs := congrArg (Label.refs ∘ Layout.row) h
  have hδ : cfg.row.radius=cfg'.row.radius := congrArg (Label.r ∘ Layout.row) h
  have hScope : scopeLabels cfg.scope=scopeLabels cfg'.scope := congrArg Layout.scope h
  have hE : entrySq cfg.scope=entrySq cfg'.scope := by
    funext a
    rw [entry_labels cfg.scope a,entry_labels cfg'.scope a,hScope]
  rw [shiftNorm_sq_sum,shiftNorm_sq_sum,hr,hδ,hE]

/-- Return weights by list positions, not by equating coincident
numerical rows. The same ancillary Gaussian shift cancels exactly. -/
theorem raw_shift_sub {p d : ℕ} (q : ℝ) (k : ℕ) {cfg cfg' : Config p d}
    (h : layout cfg=layout cfg') (F F' : Addr p→Vec d) (N : Vec d) :
    let ξ (cfg : Config p d) := cfg.row.radius * Real.sqrt
      ((VisitShift.endpoint (VisitScales.R q (cfg.row.radius*cfg.row.speed)))^2 -
        ForceTree.noiseVariance (outputWeight p) k * shiftNorm cfg.scope cfg.row^2)
    let S (cfg : Config p d) (f : Addr p→Vec d) :=
      ((activeRefs cfg.row).map (fun a=>a.2 • f a.1)).sum+ξ cfg • N
    S cfg F-S cfg' F' =
      ((activeRefs cfg.row).map (fun a=>a.2 • (F a.1-F' a.1))).sum := by
  intro ξ S
  have hR : cfg.row.radius=cfg'.row.radius := congrArg (Label.r ∘ Layout.row) h
  have hδ : cfg.row.speed=cfg'.row.speed := congrArg (Label.δ ∘ Layout.row) h
  have hξ : ξ cfg=ξ cfg' := by simp only [ξ,hR,hδ,shiftNorm_eq h]
  have ha := VisitGaussianOffTreeLayout.active h
  simp only [S,hξ,←ha,add_sub_add_right_eq_sub]
  induction activeRefs cfg.row with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons]
    calc
      _ = j.2 • (F j.1-F' j.1)+
        ((js.map (fun a=>a.2 • F a.1)).sum-(js.map (fun a=>a.2 • F' a.1)).sum) := by
          rw [smul_sub]
          abel
      _ = _ := by rw [ih]

/-- This is the signed creator-edge center increment of the original
controller. Its old/new reference terms belong to the same actual
rows, not to the reference call's own ancestry. -/
theorem grid_center_sub {p d : ℕ} (q L : ℝ) {cfg cfg' : Config p d}
    (h : layout cfg=layout cfg') (S S' G : Vec d) (j : Cube p) :
    let ρ := VisitScales.R q (cfg.row.radius*cfg.row.speed)
    let f := tAt p ρ j/VisitShift.endpoint ρ
    (gridRows q L cfg S G j).center - (gridRows q L cfg' S' G j).center =
      (cfg.row.center-cfg'.row.center)+f • (S-S') := by
  intro ρ f
  have hR : cfg'.row.radius=cfg.row.radius := (congrArg (Label.r ∘ Layout.row) h).symm
  have hδ : cfg'.row.speed=cfg.row.speed := (congrArg (Label.δ ∘ Layout.row) h).symm
  simp only [gridRows,hR,hδ,ρ,f,smul_sub]
  abel
end
end ColdStartV13.VisitGaussianOffTreeCreatorError
#print axioms ColdStartV13.VisitGaussianOffTreeCreatorError.raw_shift_sub
#print axioms ColdStartV13.VisitGaussianOffTreeCreatorError.grid_center_sub
