import ColdStartV13.VisitStackAmbientExtension
import ColdStartV13.VisitStackPureGlobalFirst

namespace ColdStartV13.VisitStackDiscreteAmbientMatch
open Set Finset MeasureTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackPureGlobalFirst ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackAmbientCurvature ColdStartV13.VisitStackAmbientExtension
open ColdStartV13.VisitInitialFejerSupport ColdStartV13.VisitStackPureInitialRowPrice
open ColdStartV13.VisitStackPureLocalRowPrice ColdStartV13.VisitStackLocalBankMatch
open ColdStartV13.VisitLocalAugmentedReadoutJets ColdStartV13.VisitLocalAugmentedClockRows
open ColdStartV13.VisitFreshLocalRows
noncomputable section
variable {d p n : ℕ} {q L : ℝ}
local notation "E" => V (Fin d)

/-- Finite-table reindexing, preserving each actual raw readout
at its own physical radius; valid simultaneously for all tested z. -/
theorem native_rows {U : E→ℝ} {a : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (hL : 2≤L) (F : Frame p q L E)
    {R : Radii n} {H : Reads E n→E→ℝ}
    (hD : DiscreteH F (gibbs (scaledPotential U a)) R H) (x : Reads E n) :
    ∃ (root : Clock p→Point d) (localRows : Fin n→Cube p→Point d),∀ z,
      H x z=(∑ j ∈ activeRoots p,energy U a (root j) z)+
        ∑ i,∑ j,energy U a (localRows i j) z := by
  induction hD with
  | root =>
    let xx : E×E := x
    let root : Clock p→Point d := fun j=>
      ⟨rootRadius p j,F.rootSolve xx.1 xx.2 j,(rootRadius_bounds p j).1,(rootRadius_bounds p j).2⟩
    refine ⟨root,fun i=>Fin.elim0 i,?_⟩
    intro z
    change initialGram F (gibbs (scaledPotential U a)) xx z z=_
    rw [initialGram_read]
    simp only [Fin.sum_univ_zero,add_zero]
    rfl
  | @append n R H hD r hr hr1 u ih =>
    obtain ⟨root,rows,hRoot⟩ := ih x.1
    let nxt : Cube p→Point d := fun j=>
      let rr := physicalClockRadius p q L r (.inl j)
      let Y := physicalReadRows F hr hr1 0 (pairWeights p r q L u)
      let hq₂ : q^2≤1/2 := by nlinarith [sq_nonneg q]
      let hb := scale_bounds (p:=p) (sq_pos_of_pos hq) hq₂ hL j
      ⟨rr,Y (physicalPack r x.2) (.inl j),mul_pos hr hb.1,
        (mul_le_of_le_one_right hr.le hb.2).trans hr1⟩
    refine ⟨root,Fin.lastCases nxt rows,?_⟩
    intro z
    change H x.1 z+localGram F hr hr1 (gibbs (scaledPotential U a)) u x.2 z z=_
    rw [hRoot,localGram_read,Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_castSucc,Fin.lastCases_last]
    rw [add_assoc]
    rfl

/-- Boundary and continuous-flow data are kept separately from
the discrete solve. Filling the discrete slots in the final tape
cannot change any of these same-path fields. -/
structure Completion (d n : ℕ) where
  endpoint : Point d
  initialAt : Point d
  t : ℝ
  tWeight : t^2≤1
  localInput : Fin n→Point d
  localOutput : Fin n→Point d
  flow : Fin n→ℝ→Point d
  duration : Fin n→ℝ
  duration_nonneg : ∀ i,0≤duration i
  duration_le_one : ∀ i,duration i≤1

def complete (C : Completion d n) (root : Clock p→Point d) (rows : Fin n→Cube p→Point d) :
    Tape d p n where
  rootRow := root
  endpoint := C.endpoint
  initialAt := C.initialAt
  t := C.t
  tWeight := C.tWeight
  localRow := rows
  localInput := C.localInput
  localOutput := C.localOutput
  flow := C.flow
  duration := C.duration
  duration_nonneg := C.duration_nonneg
  duration_le_one := C.duration_le_one

theorem native_completion {U : E→ℝ} {κ a : ℝ} (hq : 0<q) (hq' : q≤1/2)
    (hL : 2≤L) (F : Frame p q L E) (hk : 1≤κ) (ha : 0<a)
    (hsc : StrongConvexOn univ κ⁻¹ U) (hd : Differentiable ℝ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    {R : Radii n} {H : Reads E n→E→ℝ}
    (hD : DiscreteH F (gibbs (scaledPotential U a)) R H) (x : Reads E n) :
    ∃ (root : Clock p→Point d) (rows : Fin n→Cube p→Point d),∀ (C : Completion d n) (z : E),
      H x z=discreteEnergy U a (complete C root rows) (activeRoots p) z ∧
      H x z≤tableEnergy U a (complete C root rows) z := by
  obtain ⟨root,rows,h⟩ := native_rows hq hq' hL F hD x
  refine ⟨root,rows,?_⟩
  intro C z
  have hh : H x z=discreteEnergy U a (complete C root rows) (activeRoots p) z := h z
  exact ⟨hh,hh.le.trans (discrete_le_table hk ha hsc hd hLip x₀ hmode _ _ _)⟩

#print axioms native_completion
#print axioms native_rows
end
end ColdStartV13.VisitStackDiscreteAmbientMatch
