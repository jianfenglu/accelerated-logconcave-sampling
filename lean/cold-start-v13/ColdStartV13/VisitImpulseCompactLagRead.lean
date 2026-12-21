import ColdStartV13.VisitImpulseCompactClockReads
import ColdStartV13.VisitImpulseNativeLagBill
import ColdStartV13.VisitImpulseCompactConditionalSource

namespace ColdStartV13.VisitImpulseCompactLagRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalRealizeInput ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitImpulseKeepLaw
open ColdStartV13.VisitImpulseTreeRestriction ColdStartV13.VisitImpulseCompactClockReads
open ColdStartV13.VisitImpulseNativeNonzeroAdjoint ColdStartV13.VisitImpulseNativeLagBill
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitController ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitFiniteRayEnvelope
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {p h d : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "Y" => ArraySpace (Total p (h+1)+1) d
local notation "Cpt" => ArraySpace (M p h) d
local notation "Pair" => X×X
local notation "Node" => N p h

/-- The literal compact relative momentum covector on the two
original physical slot directions. In particular this is not a
Gaussian-zero replacement of the native retained score. -/
def compactPA (μ : Measure X) (β : ℝ) (e : Fin (M p h)→ℝ) (w : Node) (y : Cpt) :
    Pair→L[ℝ]ℝ :=
  let zβ := z μ β (normalizedRead β e y)
  (e (slot (some (.inl w)))) • (innerSL ℝ zβ).comp (ContinuousLinearMap.fst ℝ X X)+
    (e (slot (some (.inr w)))) • (innerSL ℝ zβ).comp (ContinuousLinearMap.snd ℝ X X)

theorem pair_port {m : ℕ} (e : Fin m→ℝ) (v a : X) (i : Fin m) :
    inner ℝ (lift e v) (port i a)=e i*inner ℝ v a := by
  have hh : readBlock i (lift e v)=e i • v := by ext k; rfl
  rw [←(port (d:=d) i).adjoint_inner_left,port_adj,hh,real_inner_smul_left]

theorem exact_pA (μ : Measure X) (β : ℝ) (e : Fin (Total p (h+1)+1)→ℝ)
    (he : ∀ j,j∉Finset.univ.map (select (p:=p) (h:=h))→e j=0)
    (w : Node) (y : Y) :
    pA μ β e (tag w) y=
      compactPA μ β (e ∘ select) w (keep select y) := by
  let K := select (p:=p) (h:=h)
  have hread : normalizedRead β e y=normalizedRead β (e ∘ K) (keep K y) := by
    change β⁻¹ • (lift e).adjoint y=β⁻¹ • (lift (e ∘ K)).adjoint (keep K y)
    rw [read_keep K e he,comp_apply]
  apply ContinuousLinearMap.ext
  intro v
  change inner ℝ (lift e (z μ β (normalizedRead β e y))) (putPair (tag w) v)=_
  unfold putPair compactPA
  simp only [add_apply,comp_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,
    inner_add_right,pair_port,hread,Function.comp_apply,K,select_actualW,select_actualG]

def compactPair (w : Node) (b : Cpt) : Pair :=
  (readBlock (slot (some (.inl w))) b,readBlock (slot (some (.inr w))) b)

def compactTheta (F : Frame p q L X) (g₁ g₂ : ℝ) (u : Icc (0:ℝ) 1) (x : X)
    (w : Node) (b : Cpt) (v : Pair) : Pair :=
  let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
  let v₀ := draw g₁ g₂ (pack p h d (x,b))
  phi0 F hr.1 hr.2 u (centerRay F g₁ g₂ w.val v₀,v)

/-- The compact Θ is exactly the original fitted local readout on
its true compact input, not a replacement smooth map. -/
theorem theta_native (F : Frame p q L X) (g₁ g₂ : ℝ) (u : Icc (0:ℝ) 1)
    (x : X) (w : Node) (b : Cpt) :
    compactTheta F g₁ g₂ u x w b (compactPair w b)=
      actualLocalReadout F g₁ g₂ w.val (zeroTime u) (draw g₁ g₂ (pack p h d (x,b))) := by
  let v := draw g₁ g₂ (pack p h d (x,b))
  have hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
  have hReal := congrArg (fun B : VisitTerminalAllNodeTape.B p h d=>B.2 w)
    (realized g₁ g₂ (pack p h d (x,b)))
  change (actualW w.val v,actualG g₁ g₂ w.val v)=compactPair w b at hReal
  calc
    _ = phi0 F hr.1 hr.2 u (centerRay F g₁ g₂ w.val v,compactPair w b) := rfl
    _ = phi0 F hr.1 hr.2 u (centerRay F g₁ g₂ w.val v,(actualW w.val v,actualG g₁ g₂ w.val v)) :=
      congrArg (fun A=>phi0 F hr.1 hr.2 u (centerRay F g₁ g₂ w.val v,A)) hReal.symm
    _ = _ := (clock_literal F g₁ g₂ u w v).symm

def compactMark (F : Frame p q L X) (g₁ g₂ : ℝ) (u : Icc (0:ℝ) 1) (x : X)
    (μ : Measure X) (β : ℝ) (e : Fin (M p h)→ℝ) (w : Node) (b : Cpt) : Pair→L[ℝ]ℝ :=
  hhatCLM (compactTheta F g₁ g₂ u x w b) (compactPA μ β e w b) (compactPair w b)

/-- The full true lag covector is identical in the physical W/G
coordinates after selecting the compact raw law, at every clock
time. No path derivative, radius, or score moment has been changed. -/
theorem mark_native (F : Frame p q L X) (g₁ g₂ : ℝ) (u : Icc (0:ℝ) 1) (x : X) (y : Y)
    (μ : Measure X) (β : ℝ) (ζ : Reduction p (h+1)) (s : ℝ) (w : Node) :
    let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
    let α := VisitCoefficientFreshPhysicalCenter.center F x w.val.2.1 (rayPath w.val) y
    let v := (readBlock (noise (tag w)).castSucc y,readBlock (active (tag w)).castSucc y)
    let e := full β (retained p (h+1) ζ s)
    let K := select (p:=p) (h:=h)
    let h₀ := hhatCLM (fun v=>phi0 F hr.1 hr.2 u (α,v)) (pA μ β e (tag w) y) v
    h₀=compactMark F g₁ g₂ u x μ β (e ∘ K) w (keep K y) := by
  intro hr α v e K h₀
  have hC := centre_read F g₁ g₂ x y w
  have hΘ : compactTheta F g₁ g₂ u x w (keep K y)=fun v=>phi0 F hr.1 hr.2 u (α,v) := by
    funext v
    change phi0 F hr.1 hr.2 u (centerRay F g₁ g₂ w.val (compactDraw g₁ g₂ x y),v)=_
    rw [hC]
  have hP : compactPair w (keep K y)=v :=
    Prod.ext (read_keep_W w y) (read_keep_G w y)
  have hA := exact_pA μ β e (coeff_support ζ s β) w y
  change hhatCLM _ _ _=hhatCLM _ _ _
  rw [hΘ,←hA,hP]

/-- Keep the exact manuscript Euclidean row norm and r scaling,
not the ambient product sup norm. -/
theorem mark_radius_sq (F : Frame p q L X) (g₁ g₂ : ℝ) (u : Icc (0:ℝ) 1) (x : X) (y : Y)
    (μ : Measure X) (β : ℝ) (ζ : Reduction p (h+1)) (s : ℝ) (w : Node) :
    let r := radius q w.val.2.1 (rayPath w.val)
    let hr := radius_bounds F.q_pos F.q_ceil w.val.2.1 (rayPath w.val)
    let α := VisitCoefficientFreshPhysicalCenter.center F x w.val.2.1 (rayPath w.val) y
    let v := (readBlock (noise (tag w)).castSucc y,readBlock (active (tag w)).castSucc y)
    let e := full β (retained p (h+1) ζ s)
    let K := select (p:=p) (h:=h)
    let E := prodContinuousLinearEquiv 2 ℝ X X
    let h₀ := hhatCLM (fun v=>phi0 F hr.1 hr.2 u (α,v)) (pA μ β e (tag w) y) v
    let h₁ := compactMark F g₁ g₂ u x μ β (e ∘ K) w (keep K y)
    ENNReal.ofReal (‖r⁻¹ • h₀.comp E.toContinuousLinearMap‖^2)=
      ENNReal.ofReal (‖r⁻¹ • h₁.comp E.toContinuousLinearMap‖^2) := by
  intro r hr α v e K E h₀ h₁
  have hh : h₀=h₁ := mark_native F g₁ g₂ u x y μ β ζ s w
  rw [hh]

end
end ColdStartV13.VisitImpulseCompactLagRead
#print axioms ColdStartV13.VisitImpulseCompactLagRead.exact_pA
#print axioms ColdStartV13.VisitImpulseCompactLagRead.theta_native
#print axioms ColdStartV13.VisitImpulseCompactLagRead.mark_native
#print axioms ColdStartV13.VisitImpulseCompactLagRead.mark_radius_sq

