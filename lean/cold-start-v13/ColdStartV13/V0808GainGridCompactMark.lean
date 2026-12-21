import ColdStartV13.V0808GainGridBsrcAlign

namespace ColdStartV13.V0808GainGridCompactMark
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientMaterialAdjoint
open ColdStartV13.VisitCoefficientNativeTwoFields (Nrow)
open ColdStartV13.VisitCoefficientQuietDirections (chart)
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.GibbsCurvature
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (rayPath actualW actualG)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch wide_ports)
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitScheduledPhysicalScore (physicalN)
open ColdStartV13.VisitStackAuxiliaryWeightedN (fittedRows)
open ColdStartV13.V0808GainGridBsrcAlign (Bsrc)
open ColdStartV13.V0808GainGridPairLog (pairMark)
open ColdStartV13.VisitStackPaidRiesz (pairPaid)
open scoped RealInnerProductSpace
open ColdStartV13.VisitCoefficientBlockExtraction (localP)
open scoped BigOperators ENNReal
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def rowVec (C : Data d) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB)
    (a : X×B) (Q : B→L[ℝ]ℝ) : V (Option Bool×Fin d) :=
  WithLp.toLp 2 (fun k=>pairPaid r
    (pairMark (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ a Q) k.1 k.2)

def insertPair {p h : ℕ} (w : N p h) : B→L[ℝ]ArraySpace (M p h) d :=
  (port (slot (some (.inl w)))).comp (ContinuousLinearMap.fst ℝ X X)+
  (port (slot (some (.inr w)))).comp (ContinuousLinearMap.snd ℝ X X)

/-- Same-chart compact local mark on the original bank at every point
where its actual raw rank-one derivative is known. All center and
momentum pullbacks are discharged from strict labelled Mark/Center
receipts; the remaining scalar equality is that used in the native
one-window q-bill, on the unreplaced actual full coefficient tape. -/
theorem actual (C : Data d) (H : C.H=h+1) (w : N C.p h) (tm : Times) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (ζ : Reduction C.p C.H) (s : ℝ) {p : ℝ} (hp : 10≤p)
    (g₀ h₀ g₁ g₂ : ℝ) (hg : g₁^2+g₂^2<1) (y : ArraySpace (Total C.p C.H+1) d) (θ : X→B≃ᵐB)
    (K : ArraySpace (M C.p h) d→L[ℝ]ℝ) :
    let hA : Total C.p C.H+1=Total C.p (h+1)+1 := congrArg (fun j=>Total C.p j+1) H
    let y' : ArraySpace (Total C.p (h+1)+1) d := hA ▸ y
    let i := root C w
    let a := branch C H w
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let e' : Fin (Total C.p (h+1)+1)→ℝ := hA ▸ e
    let I := select (p:=C.p) (h:=h)
    let z₀ := draw g₀ h₀ (pack C.p h d (x,keep I y'))
    let t := (centerRay C.frame g₀ h₀ w.val z₀,actualW w.val z₀,actualG g₀ h₀ w.val z₀)
    (∀ α z,θ α z=z+correction C.frame hr.1 hr.2 tm α z) →
    (∀ b,K b=inner ℝ (lift (e' ∘ I) (z μ β (normalizedRead β e' y'))) b) →
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L tm))
    ‖rowVec C r g₁ g₂ θ t (K.comp (insertPair w))‖^2=
      ∑ k : Option Bool×Fin d,(residual μ β e (Bsrc C x r g₁ g₂ i.val l j θ k)
        (Nrow T (localP j) F k) y)^2 := by
  intro hA y' i a l r hr β e e' I z₀ t hθ hK j T F
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro k _
  change (pairPaid r
    (pairMark (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ t
      (K.comp (insertPair w))) k.1 k.2)^2=_
  exact congrArg (fun b : ℝ=>b^2)
    (V0808GainGridBsrcAlign.coordinate C H w tm μ x ζ s hp hg g₀ h₀ y k θ K hθ hK).symm

end
end ColdStartV13.V0808GainGridCompactMark
