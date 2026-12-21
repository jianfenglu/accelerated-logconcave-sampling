import ColdStartV13.VisitGainTimeInitialNativeSpare
import ColdStartV13.VisitGainTimeInitialPhysicalReadback
import ColdStartV13.VisitGainTimeInitialDirectRead
import ColdStartV13.VisitGainTimeInitialDirectBorel
import ColdStartV13.VisitGainTimeRootCovectorRead
import ColdStartV13.VisitGainTimeInitialReadLaw

/-! Literal direct part of the original reduced time pair-column,
after subtracting its genuine s K_*. This theorem uses the original
static score k, old padded tape and actual chart; the mixed term is
kept entirely separate. -/
namespace ColdStartV13.VisitGainTimeInitialNativeDirectRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.VisitNativePairAdjoints (dir)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitNativeTraceRead (atom)
open ColdStartV13.VisitInitialPureCancellation (I Hvec)
open ColdStartV13.VisitFiniteSparePair (Sdir coeff)
open ColdStartV13.VisitTranslatedReferenceHessian (center hess)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitReducedInitialRow ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitInitialRawMarkDerivative (rawZ)
open ColdStartV13.VisitTerminalAllLabels
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitComplementCoordinates
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitOuterArithmetic
open ColdStartV13.FisherHeatPointwise
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitGainTimeInitialReadLaw (onlyRoot)
open ColdStartV13.VisitGainTimeInitialDirectBorel
open scoped RealInnerProductSpace
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

theorem actual (C : Data d) (g₁ g₂ : ℝ) {p t : ℝ} (hp : 10≤p)
    (ht : t∈Ioo (0:ℝ) (1/2))
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀q,0<k q) :
    let n := (paddedRows C.p (h+1) (Wn C.p h) g₁ g₂).length
    let R := lift (d:=d) (basis (0:Fin (n+1)))
    let c := paddedCoeff C.p (h+1) (Wn C.p h) g₁ g₂
    let b := observedColumn (spareCompletion (reduced c onlyRoot)) (Fin.last n) (precisionGain p)
    let α := coeff c onlyRoot p
    let s := sampleLength (1/16) g₁ g₂
    ∀ e : State d (n+1)≃State d (n+1),
    (∀y,e y=chartT C.frame C.p1 R (t,y)) → ∀ y : State d (n+1),
      let L := fun a=>Real.log (obs e (raw k b) a/rdens (prior C) R t a)
      let x' := center (t • R.adjoint) (e y)
      let δ := -fitted C.frame C.p1 t y.1 (R.adjoint y.2)-gradient (logDensity (prior C) (1-t^2)) x'
      let z := rawZ k p b y
      let q : TestParam d := (t,((s,y.1),(readBlock (0:Fin (n+1)) y.2,z)))
      let H := VisitGainTimeInitialHessian.matrix C t x'
      (∑ i : Fin d,dir L (α • Sdir n i) (e y)*
        (t*hess (prior C) (1-t^2) x' (basisDir i) δ+
          dir L (I R (Hvec (prior C) (1-t^2) x' (basisDir i))) (e y)))-
        s*inner ℝ z (H z)=inner ℝ (H z) (perturbation C q) := by
  intro n R c b α s e he y L x' δ z q H
  have htc : t∈Icc (0:ℝ) (1/2) := ⟨ht.1.le,ht.2.le⟩
  have hn : 0<n := by simp [n,paddedRows]
  have hc : ∑i,(c i)^2≤1/128 := paddedCoeff_mass C.p (h+1) (Wn C.p h) C.p1 g₁ g₂
  have hζ (i : Fin n) : 0≤onlyRoot i ∧ onlyRoot i≤1 := by unfold onlyRoot; split_ifs <;> norm_num
  have hRootZero : onlyRoot (⟨0,by simp [n,paddedRows]⟩:Fin n)=1 := rfl
  let z₀ := readBlock (0:Fin (n+1)) y.2
  have hz₀ : R.adjoint y.2=z₀ := by
    ext j
    change (lift (basis (0:Fin (n+1)))).adjoint y.2 j=(readBlock (0:Fin (n+1)) y.2) j
    rw [basis_adjoint]
    rfl
  have hSp (i : Fin d) : dir L (α • Sdir n i) (e y)=inner ℝ z (basisDir i) :=
    VisitGainTimeInitialNativeSpare.actual C hn ht hp c onlyRoot hc hζ k hk hkP e he y (basisDir i)
  obtain ⟨θ,hθ,hScore⟩ := VisitGainTimeOriginalRootScore.actual (h:=h) C g₁ g₂ hp ht
    onlyRoot hRootZero k hk hkP
  have hRoot (v : X) : dir L (I R v) (e y)=s*inner ℝ z v+
      inner ℝ (VisitGainTimeInitialRootFields.lag C t y.1 s z₀ z) v := by
    have hh := hScore e he y v
    change dir L (I R v) (e y)=s*inner ℝ z v+
      VisitGainTimeNativeRootCovector.retainedCovector C t θ y.1 (R.adjoint y.2) z s v at hh
    rwa [hz₀,VisitGainTimeRootCovectorRead.actual C htc θ hθ] at hh
  have hΔ : δ=Δ C q := (VisitGainTimeInitialPhysicalReadback.actual C htc e he y).2
  have h := VisitGainTimeInitialDirectRead.direct C htc R L (e y) α s x' z δ
    (VisitGainTimeInitialRootFields.lag C t y.1 s z₀ z) hSp hRoot
  change _=inner ℝ (H z) (t • δ+VisitGainTimeInitialRootFields.lag C t y.1 s z₀ z) at h
  rw [hΔ] at h ⊢
  exact h

#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialNativeDirectRead
