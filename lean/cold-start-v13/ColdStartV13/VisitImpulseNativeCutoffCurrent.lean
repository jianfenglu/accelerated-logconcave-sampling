import ColdStartV13.VisitImpulseJointMatrix
import ColdStartV13.VisitImpulseLocalRawFieldBaseL2
import ColdStartV13.VisitImpulseLocalLeadingClock
import ColdStartV13.VisitImpulseNativeDeltaColumn

/-! Thin extraction of the already checked physical current test.
The same canonical orbit and raw pair are retained; only the unrelated
clock-origin and covariance import chain has been removed. -/
namespace ColdStartV13.VisitImpulseNativeCutoffCurrent
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitImpulseFullArrayPair ColdStartV13.VisitImpulseLocalSkewTest
open ColdStartV13.VisitImpulseLocalRawFieldBaseL2 ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitImpulseJointMatrix ColdStartV13.VisitImpulseNativeDeltaColumn
open ColdStartV13.VisitCoefficientConcreteMatrices ColdStartV13.ClockActualAxisReadout
open ColdStartV13.ClockAxisInverseSmooth ColdStartV13.GainSkewScalar
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E

theorem drift_cont (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Continuous (fun x : E×E=>(1/2:ℝ) • driftV C x.1 hr hr₁ x.2) := by
  let b := endpoint (C.q^2)
  let S := fun x : E×E=>flow C hr hr₁ x b
  let P := fun x : E×E=>(x.1,S x)
  let O := fun x : E×E=>out C r x.1 x.2
  let Q := fun x : E×E=>q0 C r x.1
  obtain ⟨hb,hb₁,hsmall⟩ := VisitImpulseJointMatrix.small C hr hr₁
  have hF : ODE C r b (flow C hr hr₁) := genuine C hr hr₁
  have hAnalytic : ContDiff ℝ ω S := actual_axis_solution_endpoint_smooth C.hk C.pars.1 hr hr₁
    C.hU C.hsc C.hlip C.x₀ C.hmode hb hb₁ hsmall (flow C hr hr₁) hF
  have hP : Continuous P := continuous_fst.prodMk hAnalytic.continuous
  have hb' : 0<b := hb
  have hb₁' : b<1 := hb₁
  have hProd : 0<(1-b)*(1+b) :=
    mul_pos (sub_pos.mpr hb₁') (by linarith)
  have hρ : 0<Real.sqrt (1-b^2) :=
    Real.sqrt_pos.mpr (by nlinarith only [hProd])
  let Y := fun x : E×E=>x.1+(r*b) • x.2
  have hY : Continuous Y := continuous_fst.add (continuous_snd.const_smul (r*b))
  have hO : Continuous O := by
    have hEq : O=C.frame.force (r*Real.sqrt (1-b^2)) ∘ Y := by
      funext x
      change meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
        (r*Real.sqrt (1-b^2)) (Y x)=C.frame.force (r*Real.sqrt (1-b^2)) (Y x)
      exact (congrFun (congrFun (force_eq C) _) _).symm
    rw [hEq]
    exact (force_c1 C _ (mul_pos hr hρ)).continuous.comp hY
  have hQ₀ : Continuous (q0 C r) := by
    unfold q0
    rw [←force_eq C]
    exact (force_c1 C r hr).continuous
  have hQ : Continuous Q := hQ₀.comp continuous_fst
  have H : Continuous (fun x=>(1/2:ℝ) • (Q x-(O ∘ P) x)) :=
    (hQ.sub (hO.comp hP)).const_smul (1/2:ℝ)
  exact H.congr (fun _=>rfl)

theorem canonical_cont (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1) :
    Continuous (fun p : E×Z=>velocity C p.1 hr hr₁ p.2) := by
  let G := fun p : E×Z=>(p.1,p.2.1)
  let M := fun p : E×Z=>(1/2:ℝ) • matV C (G p).1 hr hr₁ (G p).2
  let U := fun p : E×E=>(1/2:ℝ) • driftV C p.1 hr hr₁ p.2
  have hG : Continuous G := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hM₀ : Continuous (fun p : E×Z=>matV C (G p).1 hr hr₁ (G p).2) :=
    (VisitImpulseJointMatrix.smooth C hr hr₁).continuous.comp hG
  have hM : Continuous M := hM₀.const_smul (1/2:ℝ)
  have h₁ : Continuous (fun p : E×Z=>M p p.2.2) := hM.clm_apply (continuous_snd.comp continuous_snd)
  have h₂ : Continuous (U ∘ G) := (drift_cont C hr hr₁).comp hG
  exact h₁.prodMk h₂

private theorem gaussian_read {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    {ρ : Measure A} [IsFiniteMeasure ρ] (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (Y : A→E×Z) (hY : Continuous Y) (hW : MemLp (fun y=>(Y y).2) 2 ρ) :
    MemLp (fun y=>velocity C (Y y).1 hr hr₁ (Y y).2) 2 ρ := by
  let b := endpoint (C.q^2)
  let P := VisitFreshPhysicalSkewCaps.fieldPrice d C.a r b (1/2)
  have hP : 0≤P := by
    have H := VisitImpulseJointMatrix.growth C hr hr₁ (0:E) (0:Z)
    simpa only [norm_zero,add_zero,mul_one] using (norm_nonneg _).trans H
  exact linear_growth_memLp ((canonical_cont C hr hr₁).comp hY).aestronglyMeasurable
    hW hP (fun y=>VisitImpulseJointMatrix.growth C hr hr₁ (Y y).1 (Y y).2)

private theorem bounded_apply {A B F : Type*} [MeasurableSpace A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : Measure A}
    {D : A→B→L[ℝ]F} {W : A→B} (hW : MemLp W 2 ρ)
    {K : ℝ} (hK : 0≤K) (hD : ∀ y,‖D y‖≤K)
    (hM : AEStronglyMeasurable (fun y=>D y (W y)) ρ) :
    MemLp (fun y=>D y (W y)) 2 ρ := by
  refine (hW.norm.const_smul K).mono hM (ae_of_all _ fun y=>?_ )
  change ‖D y (W y)‖≤‖K*‖W y‖‖
  rw [Real.norm_of_nonneg (mul_nonneg hK (norm_nonneg _))]
  exact ((D y).le_opNorm (W y)).trans (mul_le_mul_of_nonneg_right (hD y) (norm_nonneg _))

private theorem skew_read {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    {ρ : Measure A} [IsFiniteMeasure ρ] (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (Y : A→E×Z) (hY : Continuous Y) (S : A→E) (hS : MemLp S 2 ρ) (hCont : Continuous S) :
    MemLp (fun y=>skewScore C hr hr₁ (Y y).1 (Y y).2 (S y)) 2 ρ := by
  let b := endpoint (C.q^2)
  let read : E×Z→E×E := fun p=>(p.1,p.2.1)
  let M₀ : E×E→(E→L[ℝ]E) := fun p=>matV C p.1 hr hr₁ p.2
  let M : A→(E→L[ℝ]E) := M₀ ∘ (read ∘ Y)
  let K := Real.exp (C.a*r^2*b)*(r*C.a*b)
  have hK : 0≤K := (norm_nonneg _).trans (VisitImpulseJointMatrix.bounded C hr hr₁ (0:E) 0)
  have hread : Continuous read := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hM₀ : Continuous M₀ := (VisitImpulseJointMatrix.smooth C hr hr₁).continuous
  have hMc : Continuous M := hM₀.comp (hread.comp hY)
  have hMnorm (y : A) : ‖M y‖≤K := by
    change ‖matV C (Y y).1 hr hr₁ (Y y).2.1‖≤K
    exact VisitImpulseJointMatrix.bounded C hr hr₁ (Y y).1 (Y y).2.1
  have hMapp : AEStronglyMeasurable (fun y=>M y (S y)) ρ :=
    (hMc.clm_apply hCont).aestronglyMeasurable
  have hMV : MemLp (fun y=>M y (S y)) 2 ρ :=
    bounded_apply (D:=M) hS hK hMnorm hMapp
  let zeroIn := ContinuousLinearMap.inl ℝ E E
  change MemLp (fun y=>zeroIn ((1/2:ℝ) • M y (S y))) 2 ρ
  exact zeroIn.comp_memLp' (hMV.const_smul (1/2:ℝ))

/-- The exact Mark current on the original physical W/G pair, with
the score loading on the same tape. Only its L² finiteness is used. -/
theorem corrected_current (C : Data d) {r : ℝ} (hr : 0<r) (hr₁ : r≤1)
    (x : E) (i : Clock C.p) (l : List (Clock C.p)) (j : Fin (size C.p C.H))
    (ρ : Measure (Tape C)) [IsFiniteMeasure ρ] (hρ : MemLp (id : Tape C→Tape C) 2 ρ)
    (S : Tape C→E) (hS : MemLp S 2 ρ) (hCont : Continuous S) :
    let xc := center (H:=C.H) C.frame x i l
    let w := VisitImpulseFullArrayPair.pair (d:=d) j
    MemLp (fun y=>velocity C (xc y) hr hr₁ (w y)-skewScore C hr hr₁ (xc y) (w y) (S y)) 2 ρ := by
  intro xc w
  let J : Tape C→L[ℝ]Z := pairLin j
  let Y := fun y : Tape C=>(xc y,J y)
  have hY : Continuous Y := (center_cont C.frame x i l).prodMk J.continuous
  exact (gaussian_read C hr hr₁ Y hY (J.comp_memLp' hρ)).sub
    (skew_read C hr hr₁ Y hY S hS hCont)

end
end ColdStartV13.VisitImpulseNativeCutoffCurrent
#print axioms ColdStartV13.VisitImpulseNativeCutoffCurrent.drift_cont
#print axioms ColdStartV13.VisitImpulseNativeCutoffCurrent.corrected_current
