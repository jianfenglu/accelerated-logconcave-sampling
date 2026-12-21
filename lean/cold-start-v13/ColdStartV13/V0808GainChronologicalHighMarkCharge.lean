import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalSideFrames
import ColdStartV13.V0808GainStarFirstHighMark
import ColdStartV13.V0808GainPhysicalDiagonalJoin

/-! The two actual upper marks are paid together by the displacement
and the radius-scaled terminal lag, pointwise before averaging. This
is common to the original length tangent and uniform-angular tangent;
no first-mark high bound is a premise. -/
namespace ColdStartV13.V0808GainChronologicalHighMarkCharge
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open ColdStartV13.VisitCoefficientPhysicalPath (mass retained retained_mass)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualAngularMixed (correction)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.V0808GainNormalizedAngularMarks (physical hMatrix wMatrix)
open ColdStartV13.V0808GainChronologicalMixedMarks (firstMark secondMark hRead direction)
open ColdStartV13.V0808GainChronologicalSideFrames (radial testedVector)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open private adjoint_smul_real from ColdStartV13.VisitSpareAttenuation
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => (physicalCount (Data.p C) h+size (Data.p C) h)

set_option maxHeartbeats 700000 in
/-- Pointwise native angular marks, on the exact observed state. The
factor nine comes only from the original squared mass at most four in
the physical tangent and the usual two-term square inequality. -/
theorem point (C : Data d) (ζ : Reduction C.p (h+1))
    (u : Fin (Total C.p (h+1))→ℝ) (hu : ∑i,(testedVector C u i)^2≤4)
    {s p r : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) (hr : 0<r)
    (P : Measure X) [IsProbabilityMeasure P] (D : A C→L[ℝ]X)
    (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm) (hX : ∀y,(E y).1=y.1)
    (hD : ∀z,D (atom (Fin.last (N C)) z).2=0)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z) (y : S C) :
    let L := radial (h:=h) C
    let b := column ζ s p
    let t := direction ζ u s p
    let F₁ := firstMark P r D E k b t p y
    let F₂ := secondMark P r D E L.symm.toContinuousLinearMap k b y
    let W := correction k b t E y
    ‖F₁‖^2+‖F₂‖^2≤9*(‖W‖^2+‖F₂‖^2) := by
  intro L b t F₁ F₂ W
  let j := Fin.last (N C)
  let ξ := Fin.snoc (α:=fun _ : Fin (N C+1)=>ℝ) (physicalCoeffs ζ s) 0
  let v := testedVector C u
  let H := hRead P r D E k b y
  let z := observedMark k p b E y
  let B := VisitNativeArrayAffineScore.offset P r D E y
  let β := precisionGain p
  have hβ : β≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  obtain ⟨hH,hW,hF,_⟩ := V0808GainNormalizedAngularMarks.actual P hr D
    L.symm.toContinuousLinearMap E hE hI hX j hD hSp hShift k hk hkP b t p hβ y
  have hb : physical j β b=ξ := V0808GainFixedPhysicalColumns.compact ζ s hp
  have ht : physical j β t=v := V0808GainFixedPhysicalColumns.actual (retained C.p (h+1) ζ s) u hp
  rw [hb] at hH
  rw [ht] at hW
  rw [hb,ht] at hF
  change H=hMatrix E ξ y z+B at hH
  change W=wMatrix E v y z at hW
  have he : F₁=(lift ξ).adjoint W+(lift v).adjoint H := by
    change F₁=((lift ξ).adjoint.comp (wMatrix E v y)+(lift v).adjoint.comp (hMatrix E ξ y)) z+
      (lift v).adjoint B at hF
    rw [hF,hH,hW,map_add]
    simp only [add_apply,comp_apply,add_assoc]
  have hξ : ∑i,(ξ i)^2≤1 := by
    unfold ξ
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_pow (by decide : (2:ℕ)≠0),add_zero]
    change mass (physicalCoeffs ζ s)≤1
    rw [physical_mass]
    exact (retained_mass C.p1 ζ s).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) (by norm_num : 0≤(2:ℝ))).trans (by norm_num))
  let v₀ := fun i=>v i/2
  have hv₀ : ∑i,(v₀ i)^2≤1 := by
    have hv : (∑i,(v i)^2)≤4 := hu
    calc
      (∑i,(v₀ i)^2) = (∑i,(v i)^2)/(2:ℝ)^2 := by
        simp only [v₀,div_pow,Finset.sum_div]
      _ ≤ 1 := (div_le_iff₀ (by norm_num : 0<(2:ℝ)^2)).2 (by
        rwa [one_mul,show (2:ℝ)^2=4 by norm_num])
  have hSame : v=(2:ℝ) • v₀ := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,v₀]
    ring
  have hRead₀ : (lift v).adjoint H=(lift v₀).adjoint ((2:ℝ) • H) := by
    rw [hSame]
    have heq : lift (d:=d) ((2:ℝ) • v₀)=(2:ℝ) • lift v₀ := by
      ext x i
      simp only [lift_apply,Pi.smul_apply,smul_eq_mul,smul_apply,PiLp.smul_apply]
      ring
    rw [heq,adjoint_smul_real,smul_apply,map_smul]
  have hNorm := V0808GainStarFirstHighMark.square ξ v₀ (physicalRadius C.q)
    (fun i=>(bounds C.frame i).1.ne')
    (fun i=>by rw [abs_of_pos (bounds C.frame i).1]; exact (bounds C.frame i).2)
    hξ hv₀ W ((2:ℝ) • H)
  change ‖(lift ξ).adjoint W+(lift v₀).adjoint ((2:ℝ) • H)‖^2≤
    2*(‖W‖^2+‖L.symm ((2:ℝ) • H)‖^2) at hNorm
  rw [←hRead₀,←he,L.symm.map_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)] at hNorm
  change ‖F₁‖^2≤2*(‖W‖^2+(2*‖F₂‖)^2) at hNorm
  nlinarith only [hNorm,sq_nonneg ‖W‖,sq_nonneg ‖F₂‖]

end
end ColdStartV13.V0808GainChronologicalHighMarkCharge
#assert_standard_axioms ColdStartV13.V0808GainChronologicalHighMarkCharge.point
