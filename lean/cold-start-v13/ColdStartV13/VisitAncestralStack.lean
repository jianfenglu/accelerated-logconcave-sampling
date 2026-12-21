import ColdStartV13.VisitRootMomentumThirdJet
import ColdStartV13.VisitLocalRankTwoThirdJet
import ColdStartV13.VisitTriangularTrace
import ColdStartV13.VisitLocalActualRayEnvelope
namespace ColdStartV13.VisitAncestralStack
open Set MeasureTheory
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitLocalRankTwoInverse
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.QuadratureError ColdStartV13.GainActualForwardClock ColdStartV13.Precision
open ColdStartV13.GibbsCurvature ColdStartV13.VisitShift ColdStartV13.Quadrature
open scoped NNReal BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {p d depth : ℕ} {q L : ℝ}

def rayAt (i : Clock p) (l : List (Clock p)) (h : l.length ≤ depth) : Ray p depth :=
  ⟨⟨l.length,by omega⟩,i,l.get⟩
theorem rayPath_rayAt (i : Clock p) (l : List (Clock p)) (h : l.length ≤ depth) :
    rayPath (rayAt i l h) = l := List.ofFn_get l

def rawTrace (g₁ g₂ : ℝ) (i : Clock p) (z : Input p (depth+1) d) :
    (l : List (Clock p)) → Tape (Space d) l.length
  | [] => (z.1.1,comparisonZ g₁ g₂ z)
  | _::l => (rawTrace g₁ g₂ i z l,comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z)

def obsTrace (F : Frame p q L (Space d)) (hp : 1 ≤ p) (g₁ g₂ : ℝ) (i : Clock p)
    (z : Input p (depth+1) d) : (l : List (Clock p)) → (h : l.length ≤ depth) → Tape (Space d) l.length
  | [],_ =>
    let v := node ((2^p)^2) i
    let Z := comparisonZ g₁ g₂ z
    (z.1.1,Z-∑ j, primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve z.1.1 Z j))
  | j::l,h =>
    let h' : l.length ≤ depth := by simp only [List.length_cons] at h; omega
    (obsTrace F hp g₁ g₂ i z l h',actualLocalReadout F g₁ g₂ (rayAt i l h') (boxNode (outIndex j)) z)

def rawCenter (F : Frame p q L (Space d)) (g₁ g₂ : ℝ) (i : Clock p) (l : List (Clock p)) (z : Input p (depth+1) d) :=
  F.physicalCenter z.1.1 (comparisonZ g₁ g₂ z)
    (fun j => comparisonW j z) (fun j => comparisonG g₁ g₂ j z) i l

theorem centerRay_eq_raw (F : Frame p q L (Space d)) (g₁ g₂ : ℝ) (i : Clock p) (l : List (Clock p))
    (h : l.length ≤ depth) (z : Input p (depth+1) d) :
    centerRay F g₁ g₂ (rayAt i l h) z = rawCenter F g₁ g₂ i l z := by
  change F.physicalCenter _ _ _ _ i (rayPath (rayAt i l h)) = _
  rw [rayPath_rayAt]; rfl

/-- All ancestor tables, in their actual order, form one triangular
C³ diffeomorphism with an inverse C³ in the whole entering stack,
and their recombined observed center is precisely physicalCenter. -/
theorem actual_ancestral_stack {A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth : ℕ)
    (i : Clock (s*A)) (l : List (Clock (s*A))) (hl : l.length ≤ depth) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ (E : Tape (Space d) l.length ≃ Tape (Space d) l.length) (C : Tape (Space d) l.length → Space d),
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧ ContDiff ℝ 3 C ∧
      ∀ (g₁ g₂ : ℝ) (z : Input (s*A) (depth+1) d),
        E (rawTrace g₁ g₂ i z l) = obsTrace F hp g₁ g₂ i z l hl ∧
        C (obsTrace F hp g₁ g₂ i z l hl) = rawCenter F g₁ g₂ i l z := by
  intro F hp
  let p := s*A
  induction l with
  | nil =>
    let v := node ((2^p)^2) i
    obtain ⟨e,he₀,he₁,he₂,he₃⟩ := actual_initial_momentum_diffeomorphism_three (depth:=depth) hA hK hdy hCut hk hSC hU hLip x₀ hmode v (node_mem_unitInterval _ _)
    let E := extend (Equiv.refl (Space d)) (id : Space d→Space d) e
    let C := fun z : Space d×Space d => z.1 + (v/2) • z.2
    have hE := extend_jets (Equiv.refl (Space d)) id e contDiff_id contDiff_id contDiff_id he₂ he₃
    refine ⟨E,C,hE.1,hE.2,contDiff_fst.add (contDiff_snd.const_smul _),?_⟩
    intro g₁ g₂ z
    have hr := rootReadout_node F g₁ g₂ i z
    have he : E (rawTrace g₁ g₂ i z []) = obsTrace F hp g₁ g₂ i z [] hl := by
      change (z.1.1,e z.1.1 (comparisonZ g₁ g₂ z)) = _
      exact congrArg (fun b => (z.1.1,b)) (he₀ _ _)
    refine ⟨he,?_⟩
    rw [← he]
    change z.1.1 + (v/2) • e z.1.1 (comparisonZ g₁ g₂ z) = _
    exact (he₁ g₁ g₂ z).symm.trans hr
  | cons j l ih =>
    have h' : l.length ≤ depth := by simp only [List.length_cons] at hl; omega
    obtain ⟨E,C,hE,hI,hC,hObs⟩ := ih h'
    let w := rayAt i l h'
    let u := boxNode (outIndex j)
    let r := radius (Precision.q A K) i l
    let a₁ := r*tAt p ((Precision.q A K)^2) (outIndex j)
    let a₂ := r*θAt p ((Precision.q A K)^2) (bits A K s) (outIndex j)
    obtain ⟨e,he₀,_,he₂,he₃⟩ := actual_local_block_diffeomorphism_three hA hK hdy hCut hk hSC hU hLip x₀ hmode w u
    have hT := tape_extend_jets E C e hE hI hC he₂ he₃
    refine ⟨extend E C e,nextCenter C a₁ a₂,hT.1,hT.2,nextCenter_jets C a₁ a₂ hC,?_⟩
    intro g₁ g₂ z
    obtain ⟨ho,hc⟩ := hObs g₁ g₂ z
    have hy := (centerRay_eq_raw F g₁ g₂ i l h' z)
    have hpath : rayPath w = l := rayPath_rayAt _ _ _
    have hpair : (comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z) =
        (actualW w z,actualG g₁ g₂ w z) := by
      unfold actualW actualG
      rw [hpath]
      rfl
    let O := obsTrace F hp g₁ g₂ i z l h'
    let b := actualLocalReadout F g₁ g₂ w u z
    have hJoined : extend E C e (rawTrace g₁ g₂ i z (j::l)) = obsTrace F hp g₁ g₂ i z (j::l) hl := by
      change (E (rawTrace g₁ g₂ i z l),e (C (E (rawTrace g₁ g₂ i z l))) (comparisonW (nodePath i l) z,comparisonG g₁ g₂ (nodePath i l) z)) = (O,b)
      rw [ho,hc,← hy,hpair]
      exact congrArg (fun bb => (O,bb)) (he₀ g₁ g₂ z).symm
    refine ⟨hJoined,?_⟩
    have hnode := actualLocalReadout_node F g₁ g₂ w (outIndex j) z
    change C O + a₁ • b.1 + a₂ • b.2 = _
    rw [show C O = centerRay F g₁ g₂ w z from hc.trans hy.symm]
    change centerRay F g₁ g₂ w z + a₁ • b.1 + a₂ • b.2 =
      F.localSolve r (radius_bounds F.q_pos F.q_ceil i l).1 (radius_bounds F.q_pos F.q_ceil i l).2 (rawCenter F g₁ g₂ i l z) (comparisonW (nodePath i l) z) (comparisonG g₁ g₂ (nodePath i l) z) (outIndex j)
    simp only [hpath] at hnode
    rw [hy] at hnode ⊢
    simpa only [a₁,a₂,p,r,b,u,actualW,actualG,hpath,show w.2.1 = i from rfl] using hnode.symm
end
end ColdStartV13.VisitAncestralStack
#print axioms ColdStartV13.VisitAncestralStack.actual_ancestral_stack
namespace ColdStartV13.VisitAncestralStack
open Set MeasureTheory
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitLocalRankTwoInverse
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitFiniteRayEnvelope
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonTableBounds ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.QuadratureError ColdStartV13.GainActualForwardClock ColdStartV13.Precision
open ColdStartV13.GibbsCurvature ColdStartV13.VisitShift ColdStartV13.Quadrature
open scoped NNReal BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {p d depth : ℕ} {q L : ℝ}


/-- The final row can be a genuinely continuous local clock, with every
proper ancestor preceding it. This is not confined to the collocation
nodes at the tested endpoint. -/
theorem actual_endpoint_stack {A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s) (hCut : A^2 ≤ K)
    {U : Space d → ℝ} (hk : 1 ≤ κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀ ≤ U x) (depth : ℕ)
    (i : Clock (s*A)) (l : List (Clock (s*A))) (hl : l.length ≤ depth) (u : UBox) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let w := rayAt i l hl
    ∃ E : Tape (Space d) (l.length+1) ≃ Tape (Space d) (l.length+1),
      ContDiff ℝ 3 E ∧ ContDiff ℝ 3 E.symm ∧
      ∀ (g₁ g₂ : ℝ) (z : Input (s*A) (depth+1) d),
        E (rawTrace g₁ g₂ i z l,actualW w z,actualG g₁ g₂ w z) =
         (obsTrace F hp g₁ g₂ i z l hl, actualLocalReadout F g₁ g₂ w u z) := by
  intro F hp w
  obtain ⟨E,C,hE,hI,hC,hObs⟩ := actual_ancestral_stack hA hK hdy hCut hk hSC hU hLip x₀ hmode depth i l hl
  obtain ⟨e,he,_,he₂,he₃⟩ := actual_local_block_diffeomorphism_three hA hK hdy hCut hk hSC hU hLip x₀ hmode w u
  have hT := tape_extend_jets E C e hE hI hC he₂ he₃
  refine ⟨extend E C e,hT.1,hT.2,?_⟩
  intro g₁ g₂ z
  obtain ⟨ho,hc⟩ := hObs g₁ g₂ z
  change (E (rawTrace g₁ g₂ i z l),e (C (E (rawTrace g₁ g₂ i z l))) (actualW w z,actualG g₁ g₂ w z)) = _
  rw [ho,hc,← centerRay_eq_raw F g₁ g₂ i l hl z]
  exact congrArg (fun b => (obsTrace F hp g₁ g₂ i z l hl,b)) (he g₁ g₂ z).symm
end
end ColdStartV13.VisitAncestralStack
#print axioms ColdStartV13.VisitAncestralStack.actual_endpoint_stack