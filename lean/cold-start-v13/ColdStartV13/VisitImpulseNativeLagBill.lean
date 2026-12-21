import ColdStartV13.VisitImpulseNativeLagFixture
import ColdStartV13.LocalZeroGainCoordinates
import ColdStartV13.VisitTerminalNativeTail

namespace ColdStartV13.VisitImpulseNativeLagBill
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientInitialEndpoint ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientLocalBarePoint
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitImpulseNativeLagFixture ColdStartV13.VisitImpulseNativeLagEnergy
open ColdStartV13.VisitImpulseNativeClockEnvelope ColdStartV13.VisitImpulseScheduledFibrePrice
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag ColdStartV13.LocalZeroGainCoordinates
open ColdStartV13.ClockLagDifferential
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- The genuine raw directional adjoint, packaged as a covector on
the output pair. Flipping the second derivative is purely a change
of which argument is held fixed, with no norm factor. -/
def hhatCLM (Θ : B→B) (pA : B→L[ℝ]ℝ) (z : B) : B→L[ℝ]ℝ :=
  let N := fun w=>Ring.inverse (fderiv ℝ Θ w)-1
  referenceCovector (Θ z)-referenceCovector z-(referenceCovector z-pA).comp (N z)+
    (traceCLM (E:=B)).comp (fderiv ℝ N z).flip

theorem covector (Θ : B→B) (pA : B→L[ℝ]ℝ) (z δ : B) (hΘ : ContDiffAt ℝ 2 Θ z)
    (A : B≃L[ℝ]B) (hA : A.toContinuousLinearMap=fderiv ℝ Θ z) :
    hhatCLM Θ pA z δ=hhat Θ pA z δ := by
  let N := fun w=>Ring.inverse (fderiv ℝ Θ w)-1
  have ha : A.toContinuousLinearMap*A.symm.toContinuousLinearMap=1 := by
    apply ContinuousLinearMap.ext
    intro w
    exact A.apply_symm_apply w
  have hb : A.symm.toContinuousLinearMap*A.toContinuousLinearMap=1 := by
    apply ContinuousLinearMap.ext
    intro w
    exact A.symm_apply_apply w
  let U : (B→L[ℝ]B)ˣ := ⟨A,A.symm,ha,hb⟩
  have hInv := hasFDerivAt_ringInverse (𝕜:=ℝ) U
  rw [show (U : B→L[ℝ]B)=fderiv ℝ Θ z from hA] at hInv
  have hD : DifferentiableAt ℝ (fderiv ℝ Θ) z :=
    (hΘ.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiableAt one_ne_zero
  have hN : DifferentiableAt ℝ N z := (hInv.differentiableAt.comp z hD).sub
    (differentiableAt_const (1:B→L[ℝ]B))
  have he : fderiv ℝ (fun w=>N w δ) z=(fderiv ℝ N z).flip δ :=
    (((ContinuousLinearMap.apply ℝ B δ).hasFDerivAt.comp z hN.hasFDerivAt).fderiv).trans (by
      apply ContinuousLinearMap.ext
      intro w
      rfl)
  unfold hhatCLM hhat weightedAdjointPair rowDivergence
  change referenceCovector (Θ z) δ-referenceCovector z δ-
      ((referenceCovector z-pA) (N z δ))+
      LinearMap.trace ℝ B ((fderiv ℝ N z).flip δ).toLinearMap=_
  change _=referenceCovector (Θ z) δ-referenceCovector z δ-
      (referenceCovector z (N z δ)-pA (N z δ)-
        LinearMap.trace ℝ B (fderiv ℝ (fun w=>N w δ) z).toLinearMap)
  rw [he,sub_apply]
  ring

/-- Eq.(array-est) can charge the entropy clock's exact original
array hhat on the same physical θ=1 endpoint law. No separate
array coordinate is added to the bill, and ε scaling stays put. -/
theorem native_energy (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (x : X) (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hp : 10≤p) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := VisitCoefficientJointHessianPrice.gain p
    let e := full β (localRetained ζ j s 1)
    let μ := Λ.condKernel x
    let L := (sourceRetainedJoint μ (axis β e) β).fst
    let R := fun y=>
      let α := center C.frame x i.val l y
      let z := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
      let Θ := fun w=>phi0 C.frame hr.1 hr.2 (u i a) (α,w)
      let h := hhatCLM Θ (VisitImpulseNativeNonzeroAdjoint.pA μ β e j y) z
      ENNReal.ofReal (‖r⁻¹ • h.comp (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap‖^2)
    (∫⁻ y,R y ∂L)≤VisitCoefficientLocalEndpoint.energy C u i a false .lag Λ ζ 1 s x p := by
  intro l r hr j β e μ L R
  have hAA : 90≤C.A := by have := C.hA;omega
  have hh := scheduled hAA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip C.x₀ C.hmode
  have hs := hh.2.2 (u i a) (u i a).property
  let θ := fun x' => (fibreHomeomorph C.frame hr.1 hr.2 (u i a) hs hh.1 x').toMeasurableEquiv
  have hθ (x' : X) (z : B) : θ x' z=phi0 C.frame hr.1 hr.2 (u i a) (x',z) :=
    fibreHomeomorph_apply C.frame hr.1 hr.2 (u i a) hs hh.1 x' z
  have hfr : C.frame.force=fun t=>meanForce (gibbs (scaledPotential C.U C.a))
      (scaledPotential C.U C.a) t := by
    unfold Data.frame ScheduledComparisonLaw.posteriorFrame scheduledFrame
    generalize scheduled_row_inputs hAA C.k16 rfl C.cut=hD
    rcases hD with ⟨_,_,_,_,_,_,_⟩
    rfl
  have hapos : 0<C.a := by unfold Data.a; exact Precision.a_pos (by have := C.k16;omega)
  have hF (t : ℝ) (ht : 0<t) (_ : t≤1) : ContDiff ℝ 2 (C.frame.force t) := by
    rw [hfr]
    exact ClockTableHessian.actual_physical_force_smooth C.hk hapos
      C.hU C.hsc C.hlip C.x₀ C.hmode t ht 2
  change _≤∫⁻ y,ENNReal.ofReal (∑ k,(residual μ β e (nativeBare C u i a false .lag x k)
    (localN C u x i a false .lag k) y)^2) ∂L
  apply lintegral_mono
  intro y
  apply ENNReal.ofReal_le_ofReal
  let α := center C.frame x i.val l y
  let z := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let Θ := fun w=>phi0 C.frame hr.1 hr.2 (u i a) (α,w)
  let pA := VisitImpulseNativeNonzeroAdjoint.pA μ β e j y
  let K := fun k=>residual μ β e (nativeBare C u i a false .lag x k) (localN C u x i a false .lag k) y
  obtain ⟨hΘ,A,hA,_hN,_hP⟩ := VisitImpulseFibreInverse.native_local C.frame hr.1 hr.2 (u i a) hs hh.1 hF α z
  change ‖r⁻¹ • (hhatCLM Θ pA z).comp (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap‖^2≤∑ k,K k^2
  apply bound (hhatCLM Θ pA z) r K
  intro b k
  have h := array_coordinate C u μ x i a ζ (s:=s) hp y b k θ hθ
  rw [covector Θ pA z _ hΘ.contDiffAt A hA]
  exact h

end
end ColdStartV13.VisitImpulseNativeLagBill
#print axioms ColdStartV13.VisitImpulseNativeLagBill.covector
#print axioms ColdStartV13.VisitImpulseNativeLagBill.native_energy

namespace ColdStartV13.VisitImpulseNativeLagBank
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap WithLp InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientLocalEndpoint ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitImpulseNativeLagBill
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalZeroGainLag
open ColdStartV13.VisitTerminalNativeTail
open scoped ENNReal
noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "X" => Space d
local notation "B" => X×X

/-- The physical entropy covector on one original unconditioned
array at fixed X. The original full retained coefficient is shared
by every vertex, not a row-specific rotated array law. -/
def lagEnergy (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (s p : ℝ) : ℝ≥0∞ :=
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  let j := nodeSlot C i a
  let β := VisitCoefficientJointHessianPrice.gain p
  let e := full β (retained C.p C.H ζ s)
  ∫⁻ x,∫⁻ y,
    (let α := center C.frame x i.val l y
    let z := (readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let Θ := fun w=>phi0 C.frame hr.1 hr.2 (u i a) (α,w)
    let h := hhatCLM Θ (VisitImpulseNativeNonzeroAdjoint.pA (Λ.condKernel x) β e j y) z
    ENNReal.ofReal (‖r⁻¹ • h.comp (prodContinuousLinearEquiv 2 ℝ X X).toContinuousLinearMap‖^2))
    ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst

theorem lag_to_phase_row (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) {s p : ℝ} (hp : 10≤p) :
    lagEnergy C u Λ i a ζ s p ≤ actualLocal C u Λ ⟨i,a,false⟩ ζ s p .lag := by
  unfold lagEnergy actualLocal
  apply lintegral_mono
  intro x
  have h := native_energy C u Λ x i a ζ (s:=s) hp
  have he : localRetained ζ (nodeSlot C i a) s 1=retained C.p C.H ζ s := by
    funext k
    simp [localRetained]
  simpa only [he] using h

def bank (C : Data d) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (i : ι→Root C.p) (a : ι→Prefix C.p C.H) (s p : ℝ) : ℝ≥0∞ :=
  ∑ j,lagEnergy C u Λ (i j) (a j) ζ s p

/-- The local entropy marks are a sub-bill of the manuscript's
actual native square budget, at every physical (s,p). -/
theorem bank_to_phase (C : Data d) (t : ℝ) (u : C.ClockChoice) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (i : ι→Root C.p) (a : ι→Prefix C.p C.H) {s p : ℝ} (hp : 10≤p) :
    bank C u Λ ζ i a s p≤phaseEnergy C t u Λ ζ (fun j=>⟨i j,a j,false⟩) s p := by
  unfold bank phaseEnergy
  calc
    _ ≤ ∑ j, (actualLocal C u Λ ⟨i j,a j,false⟩ ζ s p .lag+
               actualLocal C u Λ ⟨i j,a j,false⟩ ζ s p .vel+
               actualLocal C u Λ ⟨i j,a j,false⟩ ζ s p .residual) := by
      apply Finset.sum_le_sum
      intro j _
      exact ((lag_to_phase_row C u Λ (i j) (a j) ζ hp).trans
        (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right (by positivity))
    _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- Attach the already proved original finite-precision endpoint
estimate, with its actual Gaussian origin and joint KL excess.
No ambient norm, independent law or per-fibre bound is inserted. -/
theorem terminal_price (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (i : ι→Root C.p) (a : ι→Prefix C.p C.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hmax : p≤VisitPrecisionAverage.endPoint C.L+6) :
    bank C u Λ ζ i a s p≤
      2*gaussianAll C t u Λ ζ (fun j=>⟨i j,a j,false⟩) s p+
      (4*phaseCap C (Fintype.card ι))*Kex Λ ν :=
  (bank_to_phase C t u Λ ζ i a hp).trans
    (native C ht u Λ ν hKL ζ (fun j=>⟨i j,a j,false⟩) hs hp hmax)

end
end ColdStartV13.VisitImpulseNativeLagBank
#print axioms ColdStartV13.VisitImpulseNativeLagBank.lag_to_phase_row
#print axioms ColdStartV13.VisitImpulseNativeLagBank.bank_to_phase
#print axioms ColdStartV13.VisitImpulseNativeLagBank.terminal_price

