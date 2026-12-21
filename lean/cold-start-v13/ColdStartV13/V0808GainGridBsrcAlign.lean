import ColdStartV13.V0808GainGridPairLog
import ColdStartV13.V0808GainGridBareDirectional
import ColdStartV13.VisitStackPaidRiesz

/-! Literal Bsrc alignment with the original compact chronological
mark, the true two-gain conditional log and retained nonzero pA.
Per direction only the W/G components pay the radius. -/
namespace ColdStartV13.V0808GainGridBsrcAlign
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientRetainedRows (nodeSlot)
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.GaussianObservationTwo
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitStackPaidRiesz
open ColdStartV13.V0808GainGridBareDirectional.Core (preadjoint gainRead along)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitFiniteRayEnvelope (centerRay)
open ColdStartV13.VisitLocalActualRayEnvelope (actualW actualG)
open ColdStartV13.VisitStackAuxiliaryCoefficientNodeAddress (root branch)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientQuietDirections (chart)
open ColdStartV13.VisitStackAuxiliaryWeightedN (fittedRows)
open ColdStartV13.VisitScheduledPhysicalScore (physicalN)
open ColdStartV13.VisitCoefficientNativeTwoFields (Nrow)
open ColdStartV13.VisitCoefficientBlockExtraction (localP)
open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open scoped RealInnerProductSpace ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B

def pick (k : Option Bool×Fin d) (w : X×B) : ℝ :=
  match k.1 with
  | none => w.1 k.2
  | some false => w.2.1 k.2
  | some true => w.2.2 k.2

def Vsrc (C : Data d) (x : X) (r g₁ g₂ : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (θ : X→B≃ᵐB) (y : ArraySpace (Total C.p C.H+1) d) : X×B :=
  let α := VisitCoefficientFreshPhysicalCenter.center C.frame x i l y
  let z := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let U₀ := scaledPotential C.U C.a
  let μ₀ := gibbs U₀
  let Q := meanForce μ₀ U₀ (r*noiseScale g₁ g₂)
  let Q₀ := meanForce μ₀ U₀ r α
  preadjoint r g₁ g₂ (θ α) Q α Q₀ z

def Bsrc (C : Data d) (x : X) (r g₁ g₂ : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (θ : X→B≃ᵐB) (k : Option Bool×Fin d)
    (y : ArraySpace (Total C.p C.H+1) d) : ℝ :=
  pick k (Vsrc C x r g₁ g₂ i l j θ y)

def testDirection (r : ℝ) (k : Option Bool×Fin d) : Y :=
  match k.1 with
  | none => (basisDir k.2,0)
  | some false => (0,(r⁻¹ • basisDir k.2,0))
  | some true => (0,(0,r⁻¹ • basisDir k.2))

theorem paid_coordinate {r : ℝ} (hr : r≠0) (g : Y→L[ℝ]ℝ) (k : Option Bool×Fin d) :
    g (testDirection r k)=pairPaid r g k.1 k.2 := by
  rcases k with ⟨_|b,k⟩
  · simpa [testDirection,pairCoord,basisDir,EuclideanSpace.inner_single_right] using
      (pair_test hr g (testDirection r ((none : Option Bool),k))).symm
  · have h (e : X) : r • (r⁻¹ • e)=e := by rw [smul_smul,mul_inv_cancel₀ hr,one_smul]
    cases b
    · simpa [testDirection,pairCoord,basisDir,EuclideanSpace.inner_single_right,h] using
        (pair_test hr g (testDirection r ((some false : Option Bool),k))).symm
    · simpa [testDirection,pairCoord,basisDir,EuclideanSpace.inner_single_right,h] using
        (pair_test hr g (testDirection r ((some true : Option Bool),k))).symm

/-- Typed coordinate read of the original radius-paid direction. -/
theorem direction_eq (r : ℝ) (k : Option Bool×Fin d) :
    V0808GainGridNativePiola.direction r (basisDir k)=testDirection r k := by
  rcases k with ⟨_|b,k⟩
  · simp [V0808GainGridNativePiola.direction,V0808GainGridNonzeroAdjoint.R,testDirection,
      projectBlock_basis]
  · cases b <;> simp [V0808GainGridNativePiola.direction,V0808GainGridNonzeroAdjoint.R,
      testDirection,projectBlock_basis]

/-- The original three components of the compensated pre-adjoint are
tested with the physical inverse-radius factors, never with 1/r on
the center. -/
theorem paid_components {r : ℝ} (hr : r≠0) (a q : X) (b c : X)
    (g₁ g₂ : ℝ) (k : Option Bool×Fin d) :
    let v := V0808GainGridNativePiola.direction r (basisDir k)
    pick k (a,r⁻¹ • (b,c)+along g₁ g₂ q)=
      inner ℝ a v.1+inner ℝ (b+(r*g₁) • q) v.2.1+
        inner ℝ (c+(r*g₂) • q) v.2.2 := by
  intro v
  have hv : v=testDirection r k := direction_eq r k
  rw [hv]
  have inner_basis (w : X) (j : Fin d) : inner ℝ w (basisDir j)=w j := by
    simp [basisDir,EuclideanSpace.inner_single_right]
  have paid (w : X) (g : ℝ) (j : Fin d) :
      inner ℝ (w+(r*g) • q) (r⁻¹ • basisDir j)=r⁻¹*w j+g*q j := by
    rw [real_inner_smul_right,inner_basis]
    change r⁻¹*(w j+(r*g)*q j)=r⁻¹*w j+g*q j
    rw [mul_add,←mul_assoc r⁻¹ (r*g) (q j),←mul_assoc r⁻¹ r g,inv_mul_cancel₀ hr,one_mul]
  rcases k with ⟨_|tag,j⟩
  · simp [pick,testDirection,inner_basis]
  · cases tag
    · simpa [pick,testDirection,along,PiLp.smul_apply,smul_eq_mul] using (paid b g₁ j).symm
    · simpa [pick,testDirection,along,PiLp.smul_apply,smul_eq_mul] using (paid c g₂ j).symm


/-- Coordinate on the original tape, not a comparison in law: the
literal monitored column and local physical gain residual equal the
paid coordinate of the original nonzero compact mark. -/
theorem coordinate (C : Data d) (H : C.H=h+1) (w : N C.p h) (tm : Times)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    (s : ℝ) {p g₁ g₂ : ℝ} (hp : 10≤p) (hg : g₁^2+g₂^2<1) (g₀ h₀ : ℝ)
    (y : ArraySpace (Total C.p C.H+1) d) (k : Option Bool×Fin d)
    (θ : X→B≃ᵐB) (K : ArraySpace (M C.p h) d→L[ℝ]ℝ) :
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
    (∀ α b,θ α b=b+correction C.frame hr.1 hr.2 tm α b) →
    (∀ b,K b=inner ℝ (lift (e' ∘ I) (z μ β (normalizedRead β e' y'))) b) →
    let j := nodeSlot C i a
    let T := chart C.frame r x i.val l j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L tm))
    let U := scaledPotential C.U C.a
    let B₀ := Bsrc C x r g₁ g₂ i.val l j θ k
    let M₀ := V0808GainGridPairLog.pairMark (gibbs U) r g₁ g₂ θ t
      (K.comp (V0808GainGridNativeRead.compactPair w))
    residual μ β e B₀ (Nrow T (localP j) F k) y=pairPaid r M₀ k.1 k.2 := by
  intro hA y' i a l r hr β e e' I z₀ t hθ hK j T F U B₀ M₀
  let q := fun a : Y=>meanForce (gibbs U) U (r*noiseScale g₁ g₂)
    (a.1+r • (g₁ • (θ a.1 a.2).1+g₂ • (θ a.1 a.2).2))
  let Q₀ := fun a : Y=>meanForce (gibbs U) U r a.1
  let Z := fun a : Y=>preadjoint r g₁ g₂ (θ a.1)
    (meanForce (gibbs U) U (r*noiseScale g₁ g₂)) a.1 (Q₀ a) a.2
  let v := V0808GainGridNativePiola.direction r (basisDir k)
  have hQ : t=(center C.frame x i.val l y,readBlock (noise j).castSucc y,readBlock (active j).castSucc y) :=
    V0808GainGridNativeRead.triple C H w g₀ h₀ x y
  have hZ : B₀ y=pick k (Z t) := (congrArg (fun a=>pick k (Z a)) hQ).symm
  have hB : B₀ y=
      inner ℝ (q t-Q₀ t) v.1 + inner ℝ ((θ t.1 t.2).1-t.2.1+(r*g₁) • q t) v.2.1+
        inner ℝ ((θ t.1 t.2).2-t.2.2+(r*g₂) • q t) v.2.2 :=
    hZ.trans (paid_components hr.1.ne' (q t-Q₀ t) (q t)
      ((θ t.1 t.2).1-t.2.1) ((θ t.1 t.2).2-t.2.2) g₁ g₂ k)
  have hrow := V0808GainGridPairGaussian.actual C H w tm μ x ζ s hp g₀ h₀ y k B₀ K hK
  have hlog := V0808GainGridPairLog.actual C hr.1 hr.2 hg tm θ hθ t k
    (K.comp (V0808GainGridNativeRead.compactPair w))
  have hpaid : M₀ v=pairPaid r M₀ k.1 k.2 := by
    change M₀ (V0808GainGridNativePiola.direction r (basisDir k))=_
    rw [direction_eq]
    exact paid_coordinate hr.1.ne' M₀ k
  change residual μ β e B₀ (Nrow T (localP j) F k) y = _ at hrow
  rw [hB] at hrow
  exact hrow.trans (hlog.symm.trans hpaid)

end
end ColdStartV13.V0808GainGridBsrcAlign
